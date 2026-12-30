//! Area-average (box) reduction of decoded samples to straight RGBA8.
//!
//! 16-bit samples are first narrowed to 8-bit as the image crate does. The
//! average premultiplies alpha over either encoded sRGB channels
//! (`Light::Encoded`) or exact 16-bit linear light (`Light::Linear`). Weights
//! are exact integer overlap areas and averaging rounds once per channel, so
//! output is identical on every platform and commutes with flips and quarter
//! turns.

use crate::{Extent, Light, NaturalSize, Refusal};

/// Convex, strictly increasing 16-bit integer sRGB-to-linear table matching
/// IEC 61966-2-1 to within 0.9 LSB across `0..=255` (`0 -> 0`, `255 -> 65535`).
/// Entries `1..=4` sit 1 LSB below nearest-rounding so first differences are
/// nondecreasing everywhere (`2 * T[i + 1] <= T[i] + T[i + 2]`).
const SRGB_TO_LINEAR: [u16; 256] = [
    0, 19, 39, 59, 79, 99, 119, 139, 159, 179, 199, 219, 241, 264, 288, 313, 340, 367, 396, 427,
    458, 491, 526, 562, 599, 637, 677, 718, 761, 805, 851, 898, 947, 997, 1048, 1101, 1156, 1212,
    1270, 1330, 1391, 1453, 1517, 1583, 1651, 1720, 1790, 1863, 1937, 2013, 2090, 2170, 2250, 2333,
    2418, 2504, 2592, 2681, 2773, 2866, 2961, 3058, 3157, 3258, 3360, 3464, 3570, 3678, 3788, 3900,
    4014, 4129, 4247, 4366, 4488, 4611, 4736, 4864, 4993, 5124, 5257, 5392, 5530, 5669, 5810, 5953,
    6099, 6246, 6395, 6547, 6700, 6856, 7014, 7174, 7335, 7500, 7666, 7834, 8004, 8177, 8352, 8528,
    8708, 8889, 9072, 9258, 9445, 9635, 9828, 10022, 10219, 10417, 10619, 10822, 11028, 11235,
    11446, 11658, 11873, 12090, 12309, 12530, 12754, 12980, 13209, 13440, 13673, 13909, 14146,
    14387, 14629, 14874, 15122, 15371, 15623, 15878, 16135, 16394, 16656, 16920, 17187, 17456,
    17727, 18001, 18277, 18556, 18837, 19121, 19407, 19696, 19987, 20281, 20577, 20876, 21177,
    21481, 21787, 22096, 22407, 22721, 23038, 23357, 23678, 24002, 24329, 24658, 24990, 25325,
    25662, 26001, 26344, 26688, 27036, 27386, 27739, 28094, 28452, 28813, 29176, 29542, 29911,
    30282, 30656, 31033, 31412, 31794, 32179, 32567, 32957, 33350, 33745, 34143, 34544, 34948,
    35355, 35764, 36176, 36591, 37008, 37429, 37852, 38278, 38706, 39138, 39572, 40009, 40449,
    40891, 41337, 41785, 42236, 42690, 43147, 43606, 44069, 44534, 45002, 45473, 45947, 46423,
    46903, 47385, 47871, 48359, 48850, 49344, 49841, 50341, 50844, 51349, 51858, 52369, 52884,
    53401, 53921, 54445, 54971, 55500, 56032, 56567, 57105, 57646, 58190, 58737, 59287, 59840,
    60396, 60955, 61517, 62082, 62650, 63221, 63795, 64372, 64952, 65535,
];

/// Precomputed pairwise sums `SRGB_TO_LINEAR[k] + SRGB_TO_LINEAR[k + 1]` for
/// branchless midpoint binary search in [`linear_ratio_to_srgb`]. Entry 255 is
/// an unreachable sentinel so `& 255` indexing eliminates bounds checks.
const SRGB_MIDPOINT_SUM: [u32; 256] = {
    let mut sums = [0_u32; 256];
    let mut i = 0;
    while i < 255 {
        sums[i] = SRGB_TO_LINEAR[i] as u32 + SRGB_TO_LINEAR[i + 1] as u32;
        i += 1;
    }
    sums
};

/// Nearest sRGB level to the exact rational linear light `color / coverage`
/// (`coverage > 0`), rounding ties upward in a single exact integer comparison
/// with no intermediate rounding and no division.
///
/// Since `SRGB_TO_LINEAR` has 256 strictly increasing entries, an 8-step
/// branchless binary search finds the exact level `lo` where
/// `coverage * (T[k] + T[k + 1]) <= 2 * color` holds for `k < lo` and fails
/// for `k >= lo`. Both sides stay below 2^49 in `u64` up to
/// `NaturalSize::MAX_PIXELS`.
#[inline]
fn linear_ratio_to_srgb(color: u64, coverage: u64) -> u8 {
    let doubled = 2 * color;
    let mut lo = 0_usize;
    for step in [128_usize, 64, 32, 16, 8, 4, 2, 1] {
        let sum = u64::from(SRGB_MIDPOINT_SUM[(lo + step - 1) & 255]);
        if coverage * sum <= doubled {
            lo += step;
        }
    }
    u8::try_from(lo).unwrap_or(u8::MAX)
}

/// Lower-bound sRGB hint for each 64-wide linear bucket `b in 0..1024`,
/// clamped to `248` so a 3-step branchless refinement (`step = 4, 2, 1`) always
/// stays in `0..=255` and spans every level in `[64 * b, 64 * (b + 2))`.
const LINEAR_BUCKET_LO: [u8; 1024] = {
    let mut table = [0_u8; 1024];
    let mut b = 0_usize;
    while b < 1024 {
        let target = 2 * (b * 64);
        let mut lo = 0_u8;
        while lo < 248 && (SRGB_MIDPOINT_SUM[lo as usize] as usize) <= target {
            lo += 1;
        }
        table[b] = lo;
        b += 1;
    }
    table
};

/// Fast exact [`linear_ratio_to_srgb`] when `recip_64 = floor(2^64 / (64 * coverage))`
/// is precomputed for a row-constant `coverage` (`coverage <= 255 * 2^24`).
///
/// Since `recip_64 <= 2^64 / (64 * coverage)` with error `< 1`, `bucket` lies
/// in `[floor(real / 64) - 1, floor(real / 64)]`, so `real` lies in
/// `[64 * bucket, 64 * (bucket + 2))`. Every such 128-wide span contains at
/// most 7 sRGB steps, so 3 branchless midpoint checks (`4, 2, 1`) are exact.
#[inline]
fn linear_ratio_to_srgb_hinted(color: u64, coverage: u64, recip_64: u64) -> u8 {
    let shifted = (u128::from(color) * u128::from(recip_64)) >> 64;
    let bucket = usize::try_from(shifted).unwrap_or(1023).min(1023);
    let doubled = 2 * color;
    let mut lo = usize::from(LINEAR_BUCKET_LO[bucket]);
    for step in [4_usize, 2, 1] {
        let sum = u64::from(SRGB_MIDPOINT_SUM[(lo + step - 1) & 255]);
        if coverage * sum <= doubled {
            lo += step;
        }
    }
    u8::try_from(lo).unwrap_or(u8::MAX)
}

/// Floor reciprocal `floor(2^64 / (64 * coverage))` for [`linear_ratio_to_srgb_hinted`].
/// For `coverage >= 1`, the quotient is at most `2^58` and fits in `u64`.
#[inline]
const fn floor_recip_64(coverage: u64) -> u64 {
    let b = ((1_u128 << 64) / (64_u128 * coverage as u128)).to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

/// Exact `ceil(2^64 / d)` reciprocal for dividing `n <= 255 * d + d / 2` by
/// `2 <= d <= 2^25` via `((u128::from(n) * u128::from(recip)) >> 64)` with
/// zero rounding error (`256 * d * (d - 1) <= 2^58 < 2^64`). Since `d >= 2`,
/// the reciprocal is at most `2^63` and fits in `u64` (a single `UMULH`).
#[inline]
const fn exact_recip(d: u64) -> u64 {
    let b = (1_u128 << 64).div_ceil(d as u128).to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

#[inline]
fn div_exact_recip_u8(n: u64, recip: u64) -> u8 {
    u8::try_from((u128::from(n) * u128::from(recip)) >> 64).unwrap_or(u8::MAX)
}

const fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let rem = a % b;
        a = b;
        b = rem;
    }
    a
}

/// Reusable scratch buffers for [`reduce_into`].
pub struct Buffers<'a> {
    pub sums: &'a mut Vec<[u64; 4]>,
    pub rgba: &'a mut Vec<u8>,
}

/// Interleaved L, LA, RGB, or RGBA samples: 8-bit, or native-endian 16-bit.
#[derive(Clone, Copy)]
pub struct Layout {
    pub channels: usize,
    pub wide: bool,
}

impl Layout {
    const fn stride(self) -> usize {
        if self.wide {
            2 * self.channels
        } else {
            self.channels
        }
    }

    /// Straight RGBA8; 16-bit samples narrow exactly as the image crate does.
    fn rgba(self, pixel: &[u8]) -> [u8; 4] {
        let sample = |index: usize| -> u8 {
            if self.wide {
                let wide = u16::from_ne_bytes([pixel[2 * index], pixel[2 * index + 1]]);
                ((u32::from(wide) + 128) / 257).to_le_bytes()[0]
            } else {
                pixel[index]
            }
        };
        match self.channels {
            1 => [sample(0), sample(0), sample(0), 255],
            2 => [sample(0), sample(0), sample(0), sample(1)],
            3 => [sample(0), sample(1), sample(2), 255],
            _ => [sample(0), sample(1), sample(2), sample(3)],
        }
    }
}

/// Reduces `samples` of `source` dimensions to `target`, read in place. Working
/// memory beyond the output is one row of four `u64` sums per output column.
/// `proceed` is polled before each source row is read, so between polls the
/// work is one row; a row read for two output rows is polled twice.
#[cfg_attr(not(feature = "decode"), allow(dead_code))]
pub fn reduce(
    samples: &[u8],
    layout: Layout,
    source: NaturalSize,
    target: Extent,
    light: Light,
    proceed: impl FnMut() -> Result<(), Refusal>,
) -> Result<Vec<u8>, Refusal> {
    let mut sums = Vec::new();
    let mut rgba = Vec::new();
    reduce_into(
        samples,
        layout,
        source,
        target,
        light,
        Buffers {
            sums: &mut sums,
            rgba: &mut rgba,
        },
        proceed,
    )?;
    Ok(rgba)
}

/// Reduces `samples` of `source` dimensions to `target`, reusing `buffers.sums`
/// and `buffers.rgba` scratch allocations. On any error, `buffers.rgba` is
/// cleared while keeping at least its prior capacity for reuse.
pub fn reduce_into(
    samples: &[u8],
    layout: Layout,
    source: NaturalSize,
    target: Extent,
    light: Light,
    buffers: Buffers<'_>,
    proceed: impl FnMut() -> Result<(), Refusal>,
) -> Result<(), Refusal> {
    let Buffers { sums, rgba } = buffers;
    rgba.clear();
    let row_bytes = source.width() as usize * layout.stride();
    if samples.len() != row_bytes * source.height() as usize
        || target.width() > source.width()
        || target.height() > source.height()
    {
        return Err(Refusal::Backend);
    }
    // Reduce overlap scales on each axis by their gcd; every weight and the
    // total area shrink by the same exact positive factor, preserving every
    // integer ratio while keeping sums smaller.
    let gx = gcd_u32(source.width(), target.width());
    let gy = gcd_u32(source.height(), target.height());
    let col_src = u64::from(target.width() / gx);
    let col_dst = u64::from(source.width() / gx);
    let row_src = u64::from(target.height() / gy);
    let row_dst = u64::from(source.height() / gy);
    let area = col_dst * row_dst;

    let width = target.width() as usize;
    sums.clear();
    if sums.capacity() < width {
        sums.reserve_exact(width);
    }
    sums.resize(width, [0_u64; 4]);
    let out_bytes = target.byte_len();
    if rgba.capacity() < out_bytes {
        rgba.reserve_exact(out_bytes);
    }

    let plan = Plan {
        row_bytes,
        source_height: source.height(),
        col_src,
        col_dst,
        row_src,
        row_dst,
        area,
    };

    dispatch_reduce(samples, layout, light, plan, sums, rgba, proceed)
}

fn dispatch_reduce(
    samples: &[u8],
    layout: Layout,
    light: Light,
    plan: Plan,
    sums: &mut [[u64; 4]],
    rgba: &mut Vec<u8>,
    proceed: impl FnMut() -> Result<(), Refusal>,
) -> Result<(), Refusal> {
    match (layout.wide, layout.channels, light) {
        (false, 4, Light::Encoded) => {
            reduce_with::<false, false, false>(samples, plan, sums, rgba, proceed, |line, x| {
                let off = x * 4;
                [
                    u64::from(line[off]),
                    u64::from(line[off + 1]),
                    u64::from(line[off + 2]),
                    u64::from(line[off + 3]),
                ]
            })
        }
        (false, 4, Light::Linear) => {
            reduce_with::<false, false, true>(samples, plan, sums, rgba, proceed, |line, x| {
                let off = x * 4;
                let a = line[off + 3];
                if a == 0 {
                    return [0; 4];
                }
                [
                    u64::from(SRGB_TO_LINEAR[usize::from(line[off])]),
                    u64::from(SRGB_TO_LINEAR[usize::from(line[off + 1])]),
                    u64::from(SRGB_TO_LINEAR[usize::from(line[off + 2])]),
                    u64::from(a),
                ]
            })
        }
        (false, 3, Light::Encoded) => {
            reduce_with::<true, false, false>(samples, plan, sums, rgba, proceed, |line, x| {
                let off = x * 3;
                [
                    u64::from(line[off]),
                    u64::from(line[off + 1]),
                    u64::from(line[off + 2]),
                    1,
                ]
            })
        }
        (false, 3, Light::Linear) => {
            reduce_with::<true, false, true>(samples, plan, sums, rgba, proceed, |line, x| {
                let off = x * 3;
                [
                    u64::from(SRGB_TO_LINEAR[usize::from(line[off])]),
                    u64::from(SRGB_TO_LINEAR[usize::from(line[off + 1])]),
                    u64::from(SRGB_TO_LINEAR[usize::from(line[off + 2])]),
                    1,
                ]
            })
        }
        (false, 1, Light::Encoded) => {
            reduce_with::<true, true, false>(samples, plan, sums, rgba, proceed, |line, x| {
                [u64::from(line[x]), 0, 0, 1]
            })
        }
        (false, 1, Light::Linear) => {
            reduce_with::<true, true, true>(samples, plan, sums, rgba, proceed, |line, x| {
                [u64::from(SRGB_TO_LINEAR[usize::from(line[x])]), 0, 0, 1]
            })
        }
        (_, _, Light::Encoded) => {
            reduce_with::<false, false, false>(samples, plan, sums, rgba, proceed, |line, x| {
                let [r, g, b, a] = layout.rgba(&line[x * layout.stride()..]);
                [u64::from(r), u64::from(g), u64::from(b), u64::from(a)]
            })
        }
        (_, _, Light::Linear) => {
            reduce_with::<false, false, true>(samples, plan, sums, rgba, proceed, |line, x| {
                let [r, g, b, a] = layout.rgba(&line[x * layout.stride()..]);
                if a == 0 {
                    return [0; 4];
                }
                [
                    u64::from(SRGB_TO_LINEAR[usize::from(r)]),
                    u64::from(SRGB_TO_LINEAR[usize::from(g)]),
                    u64::from(SRGB_TO_LINEAR[usize::from(b)]),
                    u64::from(a),
                ]
            })
        }
    }
}

#[derive(Clone, Copy)]
struct Plan {
    row_bytes: usize,
    source_height: u32,
    col_src: u64,
    col_dst: u64,
    row_src: u64,
    row_dst: u64,
    area: u64,
}

/// Column-major box reduction specialized over opacity, grayscale, and light
/// space. Each output column accumulates its horizontal overlap in registers
/// and multiplies by the row's vertical overlap once.
fn reduce_with<const OPAQUE: bool, const GRAY: bool, const LINEAR: bool>(
    samples: &[u8],
    plan: Plan,
    sums: &mut [[u64; 4]],
    rgba: &mut Vec<u8>,
    mut proceed: impl FnMut() -> Result<(), Refusal>,
    load: impl Fn(&[u8], usize) -> [u64; 4],
) -> Result<(), Refusal> {
    let mut current = 0;
    let y_overlaps = Overlaps::scaled(plan.source_height, plan.row_src, plan.row_dst);
    for (y, row, height) in y_overlaps {
        if let Err(refusal) = proceed() {
            rgba.clear();
            return Err(refusal);
        }
        if row != current {
            finish::<OPAQUE, GRAY, LINEAR>(sums, plan.area, rgba);
            current = row;
        }
        let line = &samples[y as usize * plan.row_bytes..][..plan.row_bytes];
        let mut src_x = 0_usize;
        let mut cursor = 0_u64;
        let mut src_end = plan.col_src;
        let mut dst_end = plan.col_dst;

        for sum in sums.iter_mut() {
            let (mut r_col, mut g_col, mut b_col, mut a_col) = (0_u64, 0_u64, 0_u64, 0_u64);
            // Left partial pixel if `src_x` already started in the previous column.
            if cursor < src_end && src_end < dst_end {
                let weight = src_end - cursor;
                let [red, green, blue, alpha] = load(line, src_x);
                if OPAQUE {
                    r_col += weight * red;
                    if !GRAY {
                        g_col += weight * green;
                        b_col += weight * blue;
                    }
                } else if alpha != 0 {
                    let wa = weight * alpha;
                    r_col += wa * red;
                    g_col += wa * green;
                    b_col += wa * blue;
                    a_col += wa;
                }
                src_x += 1;
                cursor = src_end;
                src_end += plan.col_src;
            }
            // Full interior pixels all share the constant horizontal weight `col_src`.
            if src_end < dst_end {
                let (mut fr, mut fg, mut fb, mut fa) = (0_u64, 0_u64, 0_u64, 0_u64);
                while src_end < dst_end {
                    let [red, green, blue, alpha] = load(line, src_x);
                    if OPAQUE {
                        fr += red;
                        if !GRAY {
                            fg += green;
                            fb += blue;
                        }
                    } else if alpha != 0 {
                        fr += alpha * red;
                        fg += alpha * green;
                        fb += alpha * blue;
                        fa += alpha;
                    }
                    src_x += 1;
                    cursor = src_end;
                    src_end += plan.col_src;
                }
                r_col += plan.col_src * fr;
                if !GRAY {
                    g_col += plan.col_src * fg;
                    b_col += plan.col_src * fb;
                }
                if !OPAQUE {
                    a_col += plan.col_src * fa;
                }
            }
            // Right pixel closing this output column (weight `dst_end - cursor > 0`).
            let weight = dst_end - cursor;
            let [red, green, blue, alpha] = load(line, src_x);
            if OPAQUE {
                r_col += weight * red;
                if !GRAY {
                    g_col += weight * green;
                    b_col += weight * blue;
                }
            } else if alpha != 0 {
                let wa = weight * alpha;
                r_col += wa * red;
                g_col += wa * green;
                b_col += wa * blue;
                a_col += wa;
            }
            cursor = dst_end;
            dst_end += plan.col_dst;
            if cursor == src_end {
                src_x += 1;
                src_end += plan.col_src;
            }

            sum[0] += height * r_col;
            if !GRAY {
                sum[1] += height * g_col;
                sum[2] += height * b_col;
            }
            if !OPAQUE {
                sum[3] += height * a_col;
            }
        }
    }
    finish::<OPAQUE, GRAY, LINEAR>(sums, plan.area, rgba);
    Ok(())
}

/// Appends one output row and clears its sums. Fully transparent output has
/// zero color.
fn finish<const OPAQUE: bool, const GRAY: bool, const LINEAR: bool>(
    sums: &mut [[u64; 4]],
    area: u64,
    rgba: &mut Vec<u8>,
) {
    let double_area = 2 * area;
    let recip = exact_recip(double_area);
    let recip_64 = floor_recip_64(area);
    let opaque_cov = 255 * area;
    let opaque_recip_64 = floor_recip_64(opaque_cov);
    for sum in sums {
        let [r, g, b, coverage] = *sum;
        if OPAQUE {
            // Every source pixel has alpha 255; factoring 255 out of both
            // numerator and denominator yields alpha = 255 and coverage = area.
            if GRAY {
                let v = if LINEAR {
                    linear_ratio_to_srgb_hinted(r, area, recip_64)
                } else {
                    div_exact_recip_u8(2 * r + area, recip)
                };
                rgba.extend_from_slice(&[v, v, v, 255]);
            } else if LINEAR {
                rgba.extend_from_slice(&[
                    linear_ratio_to_srgb_hinted(r, area, recip_64),
                    linear_ratio_to_srgb_hinted(g, area, recip_64),
                    linear_ratio_to_srgb_hinted(b, area, recip_64),
                    255,
                ]);
            } else {
                let ro = div_exact_recip_u8(2 * r + area, recip);
                let go = div_exact_recip_u8(2 * g + area, recip);
                let bo = div_exact_recip_u8(2 * b + area, recip);
                rgba.extend_from_slice(&[ro, go, bo, 255]);
            }
        } else {
            let alpha = div_exact_recip_u8(2 * coverage + area, recip);
            if alpha == 0 {
                rgba.extend_from_slice(&[0; 4]);
            } else if LINEAR {
                if coverage == opaque_cov {
                    rgba.extend_from_slice(&[
                        linear_ratio_to_srgb_hinted(r, opaque_cov, opaque_recip_64),
                        linear_ratio_to_srgb_hinted(g, opaque_cov, opaque_recip_64),
                        linear_ratio_to_srgb_hinted(b, opaque_cov, opaque_recip_64),
                        255,
                    ]);
                } else {
                    rgba.extend_from_slice(&[
                        linear_ratio_to_srgb(r, coverage),
                        linear_ratio_to_srgb(g, coverage),
                        linear_ratio_to_srgb(b, coverage),
                        alpha,
                    ]);
                }
            } else {
                let double_cov = 2 * coverage;
                let ro = narrow((2 * r + coverage) / double_cov);
                let go = narrow((2 * g + coverage) / double_cov);
                let bo = narrow((2 * b + coverage) / double_cov);
                rgba.extend_from_slice(&[ro, go, bo, alpha]);
            }
        }
        *sum = [0; 4];
    }
}

fn narrow(value: u64) -> u8 {
    u8::try_from(value).unwrap_or(u8::MAX)
}

/// Exact overlaps between `cells` source cells and output cells on one axis, in
/// order, as `(source, output, area)`. Each source cell has width `step_src`
/// and each output cell has width `step_dst`, so every output cell's areas sum
/// to `step_dst`.
struct Overlaps {
    cells: u32,
    step_src: u64,
    step_dst: u64,
    source: u32,
    output: u32,
    cursor: u64,
    source_end: u64,
    output_end: u64,
}

impl Overlaps {
    const fn scaled(cells: u32, step_src: u64, step_dst: u64) -> Self {
        Self {
            cells,
            step_src,
            step_dst,
            source: 0,
            output: 0,
            cursor: 0,
            source_end: step_src,
            output_end: step_dst,
        }
    }
}

impl Iterator for Overlaps {
    type Item = (u32, u32, u64);

    fn next(&mut self) -> Option<Self::Item> {
        if self.source == self.cells {
            return None;
        }
        let end = self.source_end.min(self.output_end);
        let item = (self.source, self.output, end - self.cursor);
        self.cursor = end;
        if end == self.source_end {
            self.source += 1;
            self.source_end += self.step_src;
        }
        if end == self.output_end {
            self.output += 1;
            self.output_end += self.step_dst;
        }
        Some(item)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn every_source_row_is_polled_for_a_single_output_row() {
        let (source, target) = (NaturalSize::new(3, 64).unwrap(), Extent::new(1, 1).unwrap());
        let (samples, layout) = (
            vec![255; 3 * 64 * 4],
            Layout {
                channels: 4,
                wide: false,
            },
        );
        let mut polls = 0;
        let reduced = reduce(&samples, layout, source, target, Light::Encoded, || {
            polls += 1;
            Ok(())
        });
        assert_eq!((reduced.unwrap(), polls), (vec![255; 4], 64));
        for refused_at in 1..=64 {
            let mut polls = 0;
            let reduced = reduce(&samples, layout, source, target, Light::Encoded, || {
                polls += 1;
                if polls == refused_at {
                    Err(Refusal::Cancelled)
                } else {
                    Ok(())
                }
            });
            assert_eq!(
                (reduced.unwrap_err(), polls),
                (Refusal::Cancelled, refused_at)
            );
        }
    }

    #[test]
    fn reduce_into_reuses_buffers_and_clears_on_cancellation() {
        let (source, target) = (NaturalSize::new(8, 12).unwrap(), Extent::new(3, 5).unwrap());
        let samples: Vec<u8> = (0..8 * 12 * 4)
            .map(|i| u8::try_from((i * 37) % 256).unwrap())
            .collect();
        let layout = Layout {
            channels: 4,
            wide: false,
        };
        let expected = reduce(&samples, layout, source, target, Light::Encoded, || Ok(())).unwrap();

        // Pre-populate both buffers with non-zero stale data to prove reset + reuse.
        let mut sums = vec![[99_u64; 4]; target.width() as usize];
        let mut rgba = vec![77_u8; target.byte_len()];
        let (sums_ptr, rgba_ptr) = (sums.as_ptr(), rgba.as_ptr());

        let mut total_polls = 0;
        reduce_into(
            &samples,
            layout,
            source,
            target,
            Light::Encoded,
            Buffers {
                sums: &mut sums,
                rgba: &mut rgba,
            },
            || {
                total_polls += 1;
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(total_polls, 16);
        assert_eq!(rgba, expected);
        assert_eq!(sums.as_ptr(), sums_ptr);
        assert_eq!(rgba.as_ptr(), rgba_ptr);

        // Cancel at every overlap poll: `rgba` is cleared while keeping its
        // buffer, and a subsequent call re-zeroes `sums` and matches `expected`.
        for fail_at in 1..=total_polls {
            let mut polls = 0;
            let res = reduce_into(
                &samples,
                layout,
                source,
                target,
                Light::Encoded,
                Buffers {
                    sums: &mut sums,
                    rgba: &mut rgba,
                },
                || {
                    polls += 1;
                    if polls == fail_at {
                        Err(Refusal::Cancelled)
                    } else {
                        Ok(())
                    }
                },
            );
            assert_eq!(res.unwrap_err(), Refusal::Cancelled);
            assert_eq!(rgba.len(), 0);
            assert_eq!(rgba.as_ptr(), rgba_ptr);
            assert!(rgba.capacity() >= target.byte_len());

            reduce_into(
                &samples,
                layout,
                source,
                target,
                Light::Encoded,
                Buffers {
                    sums: &mut sums,
                    rgba: &mut rgba,
                },
                || Ok(()),
            )
            .unwrap();
            assert_eq!(rgba, expected);
            assert_eq!(sums.as_ptr(), sums_ptr);
            assert_eq!(rgba.as_ptr(), rgba_ptr);
        }
    }

    #[test]
    fn srgb_table_is_convex_strictly_increasing_and_roundtrips_all_u16() {
        assert_eq!(SRGB_TO_LINEAR[0], 0);
        assert_eq!(SRGB_TO_LINEAR[255], u16::MAX);
        // IEC 61966-2-1 accuracy (< 1 LSB), strict monotonicity, and discrete convexity.
        for (c, &entry) in SRGB_TO_LINEAR.iter().enumerate() {
            let u = f64::from(u8::try_from(c).unwrap()) / 255.0;
            let exact = if u <= 0.04045 {
                u / 12.92
            } else {
                ((u + 0.055) / 1.055).powf(2.4)
            } * 65_535.0;
            assert!((f64::from(entry) - exact).abs() < 1.0, "c={c}");
            assert_eq!(
                linear_ratio_to_srgb(u64::from(entry), 1),
                u8::try_from(c).unwrap()
            );
        }
        for i in 0..255 {
            assert!(SRGB_TO_LINEAR[i] < SRGB_TO_LINEAR[i + 1], "i={i}");
        }
        for i in 0..254 {
            assert!(
                2 * u32::from(SRGB_TO_LINEAR[i + 1])
                    <= u32::from(SRGB_TO_LINEAR[i]) + u32::from(SRGB_TO_LINEAR[i + 2]),
                "non-convex at {i}"
            );
        }
        // Exhaustive check over all 65,536 u16 linear values: monotone and exact nearest (ties up).
        let mut prev = 0_u8;
        for linear in 0..=u16::MAX {
            let enc = linear_ratio_to_srgb(u64::from(linear), 1);
            assert!(enc >= prev, "non-monotone at {linear}");
            prev = enc;
            let best_dist = SRGB_TO_LINEAR[usize::from(enc)].abs_diff(linear);
            for (c, &entry) in SRGB_TO_LINEAR.iter().enumerate() {
                let d = entry.abs_diff(linear);
                assert!(best_dist <= d, "suboptimal at {linear}: {enc} vs {c}");
                if best_dist == d {
                    assert!(
                        usize::from(enc) >= c,
                        "tie must round up at {linear}: {enc} vs {c}"
                    );
                }
            }
        }
        // Exhaustive check over all 256 x 256 opaque pairs: exact single-rounding
        // against rational mean (T[a] + T[b]) / 2, including the (1, 92) -> 65 boundary.
        for a in 0..=u8::MAX {
            for b in a..=u8::MAX {
                let sum = u64::from(SRGB_TO_LINEAR[usize::from(a)])
                    + u64::from(SRGB_TO_LINEAR[usize::from(b)]);
                let got = linear_ratio_to_srgb(sum, 2);
                let chosen = 2 * u64::from(SRGB_TO_LINEAR[usize::from(got)]);
                let best_dist = chosen.abs_diff(sum);
                for c in [got.saturating_sub(1), got.saturating_add(1)] {
                    let cand = 2 * u64::from(SRGB_TO_LINEAR[usize::from(c)]);
                    let d = cand.abs_diff(sum);
                    assert!(best_dist <= d, "({a}, {b}): {got} vs {c}");
                    if best_dist == d {
                        assert!(got >= c, "tie must round up for ({a}, {b})");
                    }
                }
            }
        }
    }

    #[test]
    fn linear_light_avoids_checkerboard_darkening_and_preserves_constant_color() {
        let layout = Layout {
            channels: 4,
            wide: false,
        };
        let (two, one) = (NaturalSize::new(2, 2).unwrap(), Extent::new(1, 1).unwrap());
        let checker = [
            0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 255,
        ];
        let enc = reduce(&checker, layout, two, one, Light::Encoded, || Ok(())).unwrap();
        let lin = reduce(&checker, layout, two, one, Light::Linear, || Ok(())).unwrap();
        assert_eq!(enc, [128, 128, 128, 255]);
        assert_eq!(lin, [188, 188, 188, 255]);

        // Single-rounding rational boundary: (1, 92) has linear mean 3516.5,
        // strictly closer to T[65] = 3464 than T[66] = 3570 (double rounding gives 66).
        let (pair, single) = (NaturalSize::new(2, 1).unwrap(), Extent::new(1, 1).unwrap());
        let edge_pair = [1, 1, 1, 255, 92, 92, 92, 255];
        let out_pair = reduce(&edge_pair, layout, pair, single, Light::Linear, || Ok(())).unwrap();
        assert_eq!(out_pair, [65, 65, 65, 255]);

        // Weighted-alpha fractional boundary: alpha 1 at level 1 (19) + alpha 2 at
        // level 92 (7014) -> (19 + 14028) / 3 = 4682.333..., strictly closer to
        // T[76] = 4736 (dist 53.67) than T[75] = 4611 (dist 71.33); and alpha 2 at
        // level 1 + alpha 1 at level 92 -> (38 + 7014) / 3 = 2350.667..., closer to
        // T[53] = 2333 (dist 17.67) than T[54] = 2418 (dist 67.33).
        let weighted_a = [1, 1, 1, 1, 92, 92, 92, 2];
        assert_eq!(
            reduce(&weighted_a, layout, pair, single, Light::Linear, || Ok(())).unwrap(),
            [76, 76, 76, 2]
        );
        let weighted_b = [1, 1, 1, 2, 92, 92, 92, 1];
        assert_eq!(
            reduce(&weighted_b, layout, pair, single, Light::Linear, || Ok(())).unwrap(),
            [53, 53, 53, 2]
        );

        // Exact rational half-way tie rounds upward: alpha 1 at level 65 (3464) +
        // alpha 1 at level 66 (3570) -> exact midpoint 3517 -> level 66.
        let tie_pair = [65, 65, 65, 1, 66, 66, 66, 1];
        assert_eq!(
            reduce(&tie_pair, layout, pair, single, Light::Linear, || Ok(())).unwrap(),
            [66, 66, 66, 1]
        );

        // Constant color with transparent neighbors preserves exact color across all 256 levels.
        for c in 0..=u8::MAX {
            let pixels = [c, c, c, 255, 0, 255, 123, 0, c, c, c, 128, 42, 99, 17, 0];
            let out = reduce(&pixels, layout, two, one, Light::Linear, || Ok(())).unwrap();
            assert_eq!(out[..3], [c, c, c], "color {c}");
            assert_eq!(out[3], 96);
        }
    }

    proptest! {
        /// Encoded averaging never brightens relative to linear-light averaging
        /// on opaque grids (discrete Jensen inequality).
        #[test]
        fn linear_never_darkens_relative_to_encoded_on_opaque_pixels(
            values in prop::collection::vec(any::<u8>(), 16),
        ) {
            let layout = Layout { channels: 1, wide: false };
            let (src, dst) = (NaturalSize::new(4, 4).unwrap(), Extent::new(1, 1).unwrap());
            let enc = reduce(&values, layout, src, dst, Light::Encoded, || Ok(())).unwrap()[0];
            let lin = reduce(&values, layout, src, dst, Light::Linear, || Ok(())).unwrap()[0];
            // Encoded mean rounds half up (at most +1/2 level above true mean),
            // so `lin` is never more than 0 below `enc` (actually `lin >= enc` always).
            prop_assert!(lin >= enc, "lin={lin} < enc={enc} for {values:?}");
        }
    }

    /// Textbook unspecialized box reduction for differential testing against
    /// [`reduce_into`].
    fn reference_reduce(
        samples: &[u8],
        layout: Layout,
        source: NaturalSize,
        target: Extent,
        light: Light,
    ) -> Vec<u8> {
        let row_bytes = source.width() as usize * layout.stride();
        let area = u64::from(source.width()) * u64::from(source.height());
        let mut sums = vec![[0_u64; 4]; target.width() as usize];
        let mut out = Vec::with_capacity(target.byte_len());
        let mut current = 0;
        let flush = |sums: &mut [[u64; 4]], out: &mut Vec<u8>| {
            for sum in sums {
                let [r, g, b, cov] = *sum;
                let alpha = (2 * cov + area) / (2 * area);
                if alpha == 0 {
                    out.extend_from_slice(&[0; 4]);
                } else {
                    let encode = |c: u64| match light {
                        Light::Encoded => narrow((2 * c + cov) / (2 * cov)),
                        Light::Linear => linear_ratio_to_srgb(c, cov),
                    };
                    out.extend_from_slice(&[encode(r), encode(g), encode(b), narrow(alpha)]);
                }
                *sum = [0; 4];
            }
        };
        let y_it = Overlaps::scaled(
            source.height(),
            u64::from(target.height()),
            u64::from(source.height()),
        );
        for (y, row, height) in y_it {
            if row != current {
                flush(&mut sums, &mut out);
                current = row;
            }
            let line = &samples[y as usize * row_bytes..][..row_bytes];
            let x_it = Overlaps::scaled(
                source.width(),
                u64::from(target.width()),
                u64::from(source.width()),
            );
            for (x, col, width) in x_it {
                let [r, g, b, a] = layout.rgba(&line[x as usize * layout.stride()..]);
                let cov = width * height * u64::from(a);
                let [r, g, b] = match light {
                    Light::Encoded => [u64::from(r), u64::from(g), u64::from(b)],
                    Light::Linear => [
                        u64::from(SRGB_TO_LINEAR[usize::from(r)]),
                        u64::from(SRGB_TO_LINEAR[usize::from(g)]),
                        u64::from(SRGB_TO_LINEAR[usize::from(b)]),
                    ],
                };
                let sum = &mut sums[col as usize];
                sum[0] += cov * r;
                sum[1] += cov * g;
                sum[2] += cov * b;
                sum[3] += cov;
            }
        }
        flush(&mut sums, &mut out);
        out
    }

    #[test]
    fn hinted_linear_matches_exact_across_all_buckets_u16_and_extreme_coverages() {
        // Every 128-wide span `[64 * b, 64 * (b + 2))` fits within 7 sRGB steps.
        for b in 0..1024_u64 {
            let lo = usize::from(LINEAR_BUCKET_LO[usize::try_from(b).unwrap()]);
            let hi = usize::from(linear_ratio_to_srgb((64 * (b + 2)).min(65535), 1));
            assert!(lo <= hi && hi - lo <= 7, "bucket {b}: lo={lo}, hi={hi}");
        }
        // Exhaustive over all 65,536 u16 values at coverage = 1.
        let r1 = floor_recip_64(1);
        for v in 0..=u16::MAX {
            let color = u64::from(v);
            assert_eq!(
                linear_ratio_to_srgb_hinted(color, 1, r1),
                linear_ratio_to_srgb(color, 1),
                "u16 value {v}"
            );
        }
        // Boundary and extreme coverages up to `255 * NaturalSize::MAX_PIXELS`.
        let max_px = u64::from(NaturalSize::MAX_PIXELS);
        let coverages = [1_u64, 2, 3, 7, 63, 3969, 65535, max_px, 255 * max_px];
        for cov in coverages {
            let r64 = floor_recip_64(cov);
            for (k, &raw_sum) in SRGB_MIDPOINT_SUM.iter().enumerate().take(255) {
                let sum = u64::from(raw_sum);
                let mid = (cov * sum) / 2;
                for color in [mid.saturating_sub(1), mid, mid.saturating_add(1)] {
                    let capped = color.min(65535 * cov);
                    assert_eq!(
                        linear_ratio_to_srgb_hinted(capped, cov, r64),
                        linear_ratio_to_srgb(capped, cov),
                        "cov={cov}, k={k}, color={capped}"
                    );
                }
            }
            for color in [0_u64, 1, 65535 * cov - 1, 65535 * cov] {
                assert_eq!(
                    linear_ratio_to_srgb_hinted(color, cov, r64),
                    linear_ratio_to_srgb(color, cov),
                    "cov={cov}, edge color={color}"
                );
            }
        }
    }

    #[test]
    fn exact_recip_matches_division_at_all_rounding_boundaries() {
        let max_px = u64::from(NaturalSize::MAX_PIXELS);
        let areas = [
            1_u64,
            2,
            3,
            5,
            7,
            15,
            255,
            256,
            3969,
            65535,
            65536,
            max_px - 1,
            max_px,
        ];
        for area in areas {
            let d = 2 * area;
            let recip = exact_recip(d);
            for q in 0..=255_u64 {
                let base = q * d;
                for rem in [0, 1, area.saturating_sub(1), area, d - 1] {
                    let n = base + rem;
                    if n > 255 * d + area {
                        continue;
                    }
                    assert_eq!(
                        div_exact_recip_u8(n, recip),
                        narrow(n / d),
                        "area={area}, q={q}, rem={rem}"
                    );
                }
            }
        }
    }

    proptest! {
        /// Optimized column-major kernels match the textbook reference
        /// byte-for-byte across every layout, light space, and reduction ratio.
        #[test]
        fn reduce_into_matches_textbook_reference(
            sw in 1_u32..=19,
            sh in 1_u32..=19,
            tw_frac in 0_u32..=19,
            th_frac in 0_u32..=19,
            channels in 1_usize..=4,
            wide in any::<bool>(),
            linear in any::<bool>(),
            seed in any::<u64>(),
        ) {
            let tw = (tw_frac % sw) + 1;
            let th = (th_frac % sh) + 1;
            let source = NaturalSize::new(sw, sh).unwrap();
            let target = Extent::new(tw, th).unwrap();
            let layout = Layout { channels, wide };
            let light = if linear { Light::Linear } else { Light::Encoded };
            let total = sw as usize * sh as usize * layout.stride();
            let mut state = seed;
            let samples: Vec<u8> = (0..total)
                .map(|_| {
                    state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                    let b = (state >> 56) as u8;
                    // Bias toward 0 and 255 to exercise transparent/opaque fast paths.
                    match b % 8 {
                        0 => 0,
                        1 => 255,
                        _ => b,
                    }
                })
                .collect();
            let got = reduce(&samples, layout, source, target, light, || Ok(())).unwrap();
            let expected = reference_reduce(&samples, layout, source, target, light);
            prop_assert_eq!(got, expected);
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// For all `u16` linear values (`coverage = 1`), `linear_ratio_to_srgb`
    /// never panics and returns the exact nearest sRGB level (ties rounded up).
    #[kani::proof]
    #[kani::unwind(10)]
    fn linear_ratio_to_srgb_unit_exact() {
        let linear: u16 = kani::any();
        let got = linear_ratio_to_srgb(u64::from(linear), 1);
        let doubled = 2 * u64::from(linear);
        if got > 0 {
            let lo = usize::from(got - 1);
            let sum = u64::from(SRGB_TO_LINEAR[lo]) + u64::from(SRGB_TO_LINEAR[lo + 1]);
            assert!(sum <= doubled);
        }
        if got < u8::MAX {
            let hi = usize::from(got);
            let sum = u64::from(SRGB_TO_LINEAR[hi]) + u64::from(SRGB_TO_LINEAR[hi + 1]);
            assert!(doubled < sum);
        }
    }

    /// For all `256` sRGB levels, `linear_ratio_to_srgb(SRGB_TO_LINEAR[c], 1) == c`.
    #[kani::proof]
    #[kani::unwind(10)]
    fn linear_ratio_to_srgb_unit_roundtrip() {
        let c: u8 = kani::any();
        let linear = u64::from(SRGB_TO_LINEAR[usize::from(c)]);
        assert_eq!(linear_ratio_to_srgb(linear, 1), c);
    }

    /// For all `65,536` `u16` linear values (`coverage = 1`), the bucketed
    /// 3-step `linear_ratio_to_srgb_hinted` agrees bit-for-bit with the
    /// full 8-step `linear_ratio_to_srgb`.
    #[kani::proof]
    #[kani::unwind(10)]
    fn linear_ratio_to_srgb_hinted_unit_matches_exact() {
        let linear: u16 = kani::any();
        let color = u64::from(linear);
        assert_eq!(
            linear_ratio_to_srgb_hinted(color, 1, floor_recip_64(1)),
            linear_ratio_to_srgb(color, 1)
        );
    }

    /// For `1 <= parts <= cells <= 8`, `Overlaps::scaled` yields only positive
    /// in-range overlaps in monotone order whose per-source areas sum to
    /// `step_src` and per-target areas sum to `step_dst`.
    #[kani::proof]
    #[kani::unwind(18)]
    fn overlaps_exact_partition_invariants() {
        let cells: u32 = kani::any();
        let parts: u32 = kani::any();
        kani::assume((1..=8).contains(&cells) && (1..=cells).contains(&parts));

        let g = gcd_u32(cells, parts);
        let step_src = u64::from(parts / g);
        let step_dst = u64::from(cells / g);
        let mut src_sums = [0_u64; 8];
        let mut dst_sums = [0_u64; 8];
        let mut prev: Option<(u32, u32)> = None;
        for (src, dst, weight) in Overlaps::scaled(cells, step_src, step_dst) {
            assert!(src < cells && dst < parts && weight > 0);
            if let Some((ps, pd)) = prev {
                assert!(src >= ps && dst >= pd && (src > ps || dst > pd));
            }
            prev = Some((src, dst));
            src_sums[src as usize] += weight;
            dst_sums[dst as usize] += weight;
        }
        for s in 0..cells {
            assert_eq!(src_sums[s as usize], step_src);
        }
        for d in 0..parts {
            assert_eq!(dst_sums[d as usize], step_dst);
        }
    }
}
