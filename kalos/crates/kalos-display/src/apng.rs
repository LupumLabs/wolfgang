//! Animated PNG (`acTL`/`fcTL`/`fdAT`): chunk walk, exact timing, and row compositing.
//!
//! Structure is indexed in one pass without decompressing pixels. A plain PNG
//! without `acTL` before `IDAT` refuses as `Unsupported` before allocating.
//! Individual frames decode in a single pass through `png::StreamingDecoder`
//! with verified CRCs and Adler-32, in-place scanline unfiltering, and direct
//! RGBA8 compositing so random seeks never inflate earlier frames and scratch
//! stays bounded to one 128 KiB inflate window plus two scanlines.

use std::{
    mem,
    num::NonZeroU32,
    ops::Range,
    panic::{AssertUnwindSafe, catch_unwind},
};

use png::{DecodeOptions, Decoded, DecodingError, StreamingDecoder, UnfilterRegion};

use crate::{
    Cancel, NaturalSize, Refusal, Repeat, TimeBase, Timeline,
    animation::{Dirty, Disposal, Rect},
};

const SIGNATURE: [u8; 8] = [0x89, b'P', b'N', b'G', b'\r', b'\n', 0x1A, b'\n'];
const IEND_CHUNK: [u8; 12] = [0, 0, 0, 0, b'I', b'E', b'N', b'D', 0xAE, 0x42, 0x60, 0x82];

/// Per-axis cap matching still PNG decoding; keeps per-row decode buffers
/// under 1 MiB even for 16-bit RGBA frames.
const MAX_AXIS: u32 = 1 << 14;

/// Maximum bytes yielded per `FrameStream::next_slice` call before re-polling
/// cancellation.
const CHUNK_POLL_STRIDE: usize = 16 * 1024;

/// PNG specification maximum chunk length and APNG `acTL` field bound.
const MAX_PNG_U31: u32 = 0x7FFF_FFFF;

/// Fallback decimal time bases when reduced frame denominators' LCM exceeds
/// `TimeBase::MAX_PER_SECOND` or overflows `u32` ticks for a long frame.
/// `10^4` ticks/s still fits the maximum APNG delay (65,535 s) with >6x
/// headroom and keeps every >10 ms frame above 100 ticks.
const FALLBACK_BASES: [u32; 6] = [
    1_000_000_000,
    100_000_000,
    10_000_000,
    1_000_000,
    100_000,
    10_000,
];

/// PNG Adam7 passes as `(pass, x_step, x_offset, y_step, y_offset)`.
const ADAM7_PASSES: [(u8, u32, u32, u32, u32); 7] = [
    (1, 8, 0, 8, 0),
    (2, 8, 4, 8, 0),
    (3, 4, 0, 8, 4),
    (4, 4, 2, 4, 0),
    (5, 2, 0, 4, 2),
    (6, 2, 1, 2, 0),
    (7, 1, 0, 2, 1),
];

/// IEEE 802.3 CRC-32 slice-by-4 lookup tables used by PNG chunk checksums.
/// `CRC_TABLES[k][b]` holds byte `b`'s CRC contribution followed by `k` zero
/// bytes.
const CRC_TABLES: [[u32; 256]; 4] = {
    let mut tables = [[0_u32; 256]; 4];
    let mut i = 0_u32;
    while i < 256 {
        let mut c = i;
        let mut bit = 0;
        while bit < 8 {
            c = if c & 1 != 0 {
                0xEDB8_8320 ^ (c >> 1)
            } else {
                c >> 1
            };
            bit += 1;
        }
        tables[0][i as usize] = c;
        i += 1;
    }
    let mut slice = 1_usize;
    while slice < 4 {
        let mut idx = 0_usize;
        while idx < 256 {
            let prev = tables[slice - 1][idx];
            tables[slice][idx] = tables[0][(prev & 0xFF) as usize] ^ (prev >> 8);
            idx += 1;
        }
        slice += 1;
    }
    tables
};

fn crc32_update(mut crc: u32, data: &[u8]) -> u32 {
    let chunks = data.len() / 4;
    let body = &data[..chunks * 4];
    for idx in 0..chunks {
        let off = 4 * idx;
        let word =
            crc ^ u32::from_le_bytes([body[off], body[off + 1], body[off + 2], body[off + 3]]);
        let [w0, w1, w2, w3] = word.to_le_bytes();
        crc = CRC_TABLES[3][usize::from(w0)]
            ^ CRC_TABLES[2][usize::from(w1)]
            ^ CRC_TABLES[1][usize::from(w2)]
            ^ CRC_TABLES[0][usize::from(w3)];
    }
    for &byte in &data[chunks * 4..] {
        let index = usize::from((crc ^ u32::from(byte)).to_le_bytes()[0]);
        crc = CRC_TABLES[0][index] ^ (crc >> 8);
    }
    crc
}

pub fn crc32_chunk(kind: [u8; 4], data: &[u8]) -> u32 {
    !crc32_update(crc32_update(0xFFFF_FFFF_u32, &kind), data)
}

/// How an APNG frame combines with the canvas inside its rectangle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blend {
    /// Overwrites every pixel in the rectangle, alpha included.
    Source,
    /// Straight-alpha Porter-Duff source-over onto the canvas.
    Over,
}

/// One animation frame's control metadata and contiguous source byte span
/// covering its `IDAT` or `fdAT` chunks.
#[derive(Clone, Debug)]
pub struct Frame {
    pub rect: Rect,
    pub disposal: Disposal,
    pub blend: Blend,
    pub delay_num: u16,
    pub delay_den: u16,
    /// Byte span in the source containing this frame's `IDAT` or `fdAT` chunks
    /// (plus any ancillary chunks permitted between `fdAT` chunks).
    span: Range<usize>,
    /// True when the frame's data comes from the PNG `IDAT` chunks.
    is_idat: bool,
}

/// An APNG's validated structure, as ranges into its source bytes.
#[derive(Debug)]
pub struct Index {
    pub screen: NaturalSize,
    pub frames: Vec<Frame>,
    /// Total plays from `acTL`: `0` plays forever, `n` plays `n` times.
    pub plays: u32,
    /// Whether decoded pixels may have alpha below 255.
    pub has_alpha: bool,
    /// `[bit_depth, color_type, compression, filter, interlace]` from `IHDR`.
    ihdr_tail: [u8; 5],
    /// Raw `PLTE` chunk data bytes (only stored for indexed images).
    plte: Option<Range<usize>>,
    /// Raw `tRNS` chunk data bytes.
    trns: Option<Range<usize>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    BeforeIdat,
    InIdat,
    AfterIdat,
    InFdat,
}

#[derive(Clone, Copy)]
struct RawFctl {
    rect: Rect,
    delay_num: u16,
    delay_den: u16,
    disposal: Disposal,
    blend: Blend,
}

/// Walks an APNG's chunk structure without decompressing pixels.
///
/// # Errors
/// Refuses a still PNG (no `acTL` before `IDAT`) as `Unsupported` without
/// allocating; malformed PNG/APNG framing, CRCs, headers, sequence numbers, or
/// frame counts as `Invalid`; axes beyond 16384 or pixels beyond
/// `NaturalSize::MAX_PIXELS` as `Dimensions`; and more than `max_frames`
/// frames as `Exhausted`.
pub fn index(bytes: &[u8], max_frames: usize) -> Result<Index, Refusal> {
    if !bytes.starts_with(&SIGNATURE) {
        return Err(Refusal::Invalid);
    }
    let mut walk = Walk { bytes, at: 8 };
    let ihdr = walk.next()?.ok_or(Refusal::Invalid)?;
    if ihdr.kind != *b"IHDR" || ihdr.data.len() != 13 || !ihdr.crc_ok(bytes) {
        return Err(Refusal::Invalid);
    }
    let ihdr_bytes = &bytes[ihdr.data];
    let width = u32::from_be_bytes([ihdr_bytes[0], ihdr_bytes[1], ihdr_bytes[2], ihdr_bytes[3]]);
    let height = u32::from_be_bytes([ihdr_bytes[4], ihdr_bytes[5], ihdr_bytes[6], ihdr_bytes[7]]);
    let ihdr_tail = [
        ihdr_bytes[8],
        ihdr_bytes[9],
        ihdr_bytes[10],
        ihdr_bytes[11],
        ihdr_bytes[12],
    ];
    let [bit_depth, color_type, compression, filter, interlace] = ihdr_tail;
    if width == 0
        || height == 0
        || width > MAX_PNG_U31
        || height > MAX_PNG_U31
        || compression != 0
        || filter != 0
        || interlace > 1
        || !valid_color_depth(color_type, bit_depth)
    {
        return Err(Refusal::Invalid);
    }

    let mut state = Indexer {
        bytes,
        max_frames,
        width,
        height,
        ihdr_tail,
        stage: Stage::BeforeIdat,
        actl: None,
        screen: None,
        plte_entries: None,
        plte: None,
        trns: None,
        next_seq: 0,
        pending: None,
        frame_span: None,
        frames: Vec::new(),
    };
    while let Some(chunk) = walk.next()? {
        if state.step(chunk)? {
            return state.finish();
        }
    }
    Err(Refusal::Invalid)
}

struct Indexer<'a> {
    bytes: &'a [u8],
    max_frames: usize,
    width: u32,
    height: u32,
    ihdr_tail: [u8; 5],
    stage: Stage,
    actl: Option<(u32, u32)>,
    screen: Option<NaturalSize>,
    plte_entries: Option<usize>,
    plte: Option<Range<usize>>,
    trns: Option<Range<usize>>,
    next_seq: u32,
    pending: Option<RawFctl>,
    frame_span: Option<Range<usize>>,
    frames: Vec<Frame>,
}

impl Indexer<'_> {
    fn step(&mut self, chunk: RawChunk) -> Result<bool, Refusal> {
        match &chunk.kind {
            b"IHDR" => return Err(Refusal::Invalid),
            b"PLTE" => self.plte(chunk)?,
            b"tRNS" => self.trns(chunk)?,
            b"acTL" => self.actl(chunk)?,
            b"fcTL" => self.fctl(chunk)?,
            b"IDAT" => self.idat(chunk)?,
            b"fdAT" => self.fdat(chunk)?,
            b"IEND" => {
                if !chunk.data.is_empty()
                    || !chunk.crc_ok(self.bytes)
                    || self.stage == Stage::BeforeIdat
                {
                    return Err(Refusal::Invalid);
                }
                self.close_run()?;
                if self.pending.is_some() {
                    return Err(Refusal::Invalid);
                }
                return Ok(true);
            }
            other => {
                // Unknown critical chunks (uppercase first byte) are rejected.
                if other[0] & 0x20 == 0 {
                    return Err(Refusal::Invalid);
                }
                // PNG requires consecutive `IDAT` chunks, whereas APNG permits
                // ancillary chunks between `fdAT` chunks of the same frame.
                if self.stage == Stage::InIdat {
                    self.close_run()?;
                }
            }
        }
        Ok(false)
    }

    fn plte(&mut self, chunk: RawChunk) -> Result<(), Refusal> {
        let [bit_depth, color_type, ..] = self.ihdr_tail;
        if self.stage != Stage::BeforeIdat
            || self.plte_entries.is_some()
            || self.trns.is_some()
            || matches!(color_type, 0 | 4)
            || !chunk.crc_ok(self.bytes)
        {
            return Err(Refusal::Invalid);
        }
        let len = chunk.data.len();
        if len == 0 || len > 768 || !len.is_multiple_of(3) {
            return Err(Refusal::Invalid);
        }
        let entries = len / 3;
        if color_type == 3 && entries > (1_usize << bit_depth) {
            return Err(Refusal::Invalid);
        }
        self.plte_entries = Some(entries);
        if color_type == 3 {
            self.plte = Some(chunk.data);
        }
        Ok(())
    }

    fn trns(&mut self, chunk: RawChunk) -> Result<(), Refusal> {
        let color_type = self.ihdr_tail[1];
        if self.stage != Stage::BeforeIdat || self.trns.is_some() || !chunk.crc_ok(self.bytes) {
            return Err(Refusal::Invalid);
        }
        let len = chunk.data.len();
        let valid = match color_type {
            0 => len == 2,
            2 => len == 6,
            3 => self.plte_entries.is_some_and(|entries| len <= entries),
            _ => false,
        };
        if !valid {
            return Err(Refusal::Invalid);
        }
        self.trns = Some(chunk.data);
        Ok(())
    }

    fn actl(&mut self, chunk: RawChunk) -> Result<(), Refusal> {
        if self.stage != Stage::BeforeIdat
            || self.actl.is_some()
            || chunk.data.len() != 8
            || !chunk.crc_ok(self.bytes)
        {
            return Err(Refusal::Invalid);
        }
        let data = &self.bytes[chunk.data];
        let num_frames = u32::from_be_bytes([data[0], data[1], data[2], data[3]]);
        let num_plays = u32::from_be_bytes([data[4], data[5], data[6], data[7]]);
        if num_frames == 0 || num_frames > MAX_PNG_U31 || num_plays > MAX_PNG_U31 {
            return Err(Refusal::Invalid);
        }
        self.actl = Some((num_frames, num_plays));
        Ok(())
    }

    fn fctl(&mut self, chunk: RawChunk) -> Result<(), Refusal> {
        if chunk.data.len() != 26 || !chunk.crc_ok(self.bytes) {
            return Err(Refusal::Invalid);
        }
        self.close_run()?;
        if self.pending.is_some() {
            return Err(Refusal::Invalid);
        }
        let data = &self.bytes[chunk.data];
        let seq = u32::from_be_bytes([data[0], data[1], data[2], data[3]]);
        if seq != self.next_seq {
            return Err(Refusal::Invalid);
        }
        self.next_seq = self.next_seq.checked_add(1).ok_or(Refusal::Invalid)?;
        self.pending = Some(parse_fctl(
            data,
            self.width,
            self.height,
            self.stage == Stage::BeforeIdat,
        )?);
        Ok(())
    }

    fn idat(&mut self, chunk: RawChunk) -> Result<(), Refusal> {
        match self.stage {
            Stage::BeforeIdat => {
                let Some((num_frames, _)) = self.actl else {
                    return Err(Refusal::Unsupported);
                };
                if self.ihdr_tail[1] == 3 && self.plte.is_none() {
                    return Err(Refusal::Invalid);
                }
                if self.width > MAX_AXIS || self.height > MAX_AXIS {
                    return Err(Refusal::Dimensions);
                }
                self.screen = Some(NaturalSize::new(self.width, self.height)?);
                if num_frames as usize > self.max_frames {
                    return Err(Refusal::Exhausted);
                }
                self.stage = Stage::InIdat;
                if self.pending.is_some() {
                    self.frame_span = Some(chunk.full);
                }
                Ok(())
            }
            Stage::InIdat => {
                if self.pending.is_some()
                    && let Some(span) = &mut self.frame_span
                {
                    span.end = chunk.full.end;
                }
                Ok(())
            }
            Stage::AfterIdat | Stage::InFdat => Err(Refusal::Invalid),
        }
    }

    fn fdat(&mut self, chunk: RawChunk) -> Result<(), Refusal> {
        match self.stage {
            Stage::AfterIdat if self.pending.is_some() => {
                self.stage = Stage::InFdat;
            }
            Stage::InFdat => {}
            _ => return Err(Refusal::Invalid),
        }
        if chunk.data.len() < 4 {
            return Err(Refusal::Invalid);
        }
        let seq_bytes = &self.bytes[chunk.data.start..chunk.data.start + 4];
        let seq = u32::from_be_bytes([seq_bytes[0], seq_bytes[1], seq_bytes[2], seq_bytes[3]]);
        if seq != self.next_seq {
            return Err(Refusal::Invalid);
        }
        self.next_seq = self.next_seq.checked_add(1).ok_or(Refusal::Invalid)?;
        match &mut self.frame_span {
            Some(span) => span.end = chunk.full.end,
            None => self.frame_span = Some(chunk.full),
        }
        Ok(())
    }

    fn close_run(&mut self) -> Result<(), Refusal> {
        match self.stage {
            Stage::InIdat | Stage::InFdat => {
                if let Some(fctl) = self.pending.take() {
                    if self
                        .actl
                        .is_some_and(|(max, _)| self.frames.len() >= max as usize)
                    {
                        return Err(Refusal::Invalid);
                    }
                    let span = self.frame_span.take().ok_or(Refusal::Invalid)?;
                    self.frames.push(Frame {
                        rect: fctl.rect,
                        disposal: fctl.disposal,
                        blend: fctl.blend,
                        delay_num: fctl.delay_num,
                        delay_den: fctl.delay_den,
                        span,
                        is_idat: self.stage == Stage::InIdat,
                    });
                }
                self.stage = Stage::AfterIdat;
            }
            Stage::BeforeIdat | Stage::AfterIdat => {}
        }
        Ok(())
    }

    fn finish(mut self) -> Result<Index, Refusal> {
        let (Some((num_frames, plays)), Some(screen)) = (self.actl, self.screen) else {
            return Err(Refusal::Invalid);
        };
        if self.frames.len() != num_frames as usize {
            return Err(Refusal::Invalid);
        }
        // APNG spec: `DISPOSE_OP_PREVIOUS` on the first frame acts as `BACKGROUND`.
        if let Some(first) = self.frames.first_mut()
            && first.disposal == Disposal::Restore
        {
            first.disposal = Disposal::Clear;
        }
        let has_alpha = matches!(self.ihdr_tail[1], 4 | 6) || self.trns.is_some();
        Ok(Index {
            screen,
            frames: self.frames,
            plays,
            has_alpha,
            ihdr_tail: self.ihdr_tail,
            plte: self.plte,
            trns: self.trns,
        })
    }
}

fn parse_fctl(
    data: &[u8],
    screen_w: u32,
    screen_h: u32,
    default_image: bool,
) -> Result<RawFctl, Refusal> {
    let width = u32::from_be_bytes([data[4], data[5], data[6], data[7]]);
    let height = u32::from_be_bytes([data[8], data[9], data[10], data[11]]);
    let left = u32::from_be_bytes([data[12], data[13], data[14], data[15]]);
    let top = u32::from_be_bytes([data[16], data[17], data[18], data[19]]);
    let delay_num = u16::from_be_bytes([data[20], data[21]]);
    let delay_den = u16::from_be_bytes([data[22], data[23]]);
    let disposal = match data[24] {
        0 => Disposal::Keep,
        1 => Disposal::Clear,
        2 => Disposal::Restore,
        _ => return Err(Refusal::Invalid),
    };
    let blend = match data[25] {
        0 => Blend::Source,
        1 => Blend::Over,
        _ => return Err(Refusal::Invalid),
    };
    if width == 0
        || height == 0
        || left.checked_add(width).is_none_or(|right| right > screen_w)
        || top
            .checked_add(height)
            .is_none_or(|bottom| bottom > screen_h)
    {
        return Err(Refusal::Invalid);
    }
    if default_image && (left != 0 || top != 0 || width != screen_w || height != screen_h) {
        return Err(Refusal::Invalid);
    }
    Ok(RawFctl {
        rect: Rect {
            left,
            top,
            width,
            height,
        },
        delay_num,
        delay_den,
        disposal,
        blend,
    })
}

const fn valid_color_depth(color_type: u8, bit_depth: u8) -> bool {
    match color_type {
        0 => matches!(bit_depth, 1 | 2 | 4 | 8 | 16),
        3 => matches!(bit_depth, 1 | 2 | 4 | 8),
        2 | 4 | 6 => matches!(bit_depth, 8 | 16),
        _ => false,
    }
}

struct Walk<'a> {
    bytes: &'a [u8],
    at: usize,
}

struct RawChunk {
    kind: [u8; 4],
    data: Range<usize>,
    full: Range<usize>,
    crc: u32,
}

impl RawChunk {
    fn crc_ok(&self, bytes: &[u8]) -> bool {
        crc32_chunk(self.kind, &bytes[self.data.clone()]) == self.crc
    }
}

impl Walk<'_> {
    fn next(&mut self) -> Result<Option<RawChunk>, Refusal> {
        if self.at == self.bytes.len() {
            return Ok(None);
        }
        let header = self
            .bytes
            .get(self.at..self.at + 8)
            .ok_or(Refusal::Invalid)?;
        let len = u32::from_be_bytes([header[0], header[1], header[2], header[3]]);
        if len > MAX_PNG_U31 {
            return Err(Refusal::Invalid);
        }
        let kind = [header[4], header[5], header[6], header[7]];
        let len = usize::try_from(len).map_err(|_| Refusal::Invalid)?;
        let data_start = self.at + 8;
        let data_end = data_start.checked_add(len).ok_or(Refusal::Invalid)?;
        let chunk_end = data_end.checked_add(4).ok_or(Refusal::Invalid)?;
        let crc_bytes = self
            .bytes
            .get(data_end..chunk_end)
            .ok_or(Refusal::Invalid)?;
        let crc = u32::from_be_bytes([crc_bytes[0], crc_bytes[1], crc_bytes[2], crc_bytes[3]]);
        let full = self.at..chunk_end;
        self.at = chunk_end;
        Ok(Some(RawChunk {
            kind,
            data: data_start..data_end,
            full,
            crc,
        }))
    }
}

/// Builds an exact `Timeline` from APNG rational frame delays.
///
/// A denominator of 0 means 100. Delays of at most 10 ms (`100 * num <= den`)
/// play as 100 ms (`1/10` s), matching browsers. Each rational is reduced by
/// its GCD; the time base is the LCM of reduced denominators when it fits
/// `TimeBase::MAX_PER_SECOND` and every frame's tick count fits `u32`.
/// Otherwise the largest decimal base in `10^9..=10^4` fitting every frame in
/// `u32` is chosen, rounding cumulative presentation boundaries in Q64.64 fixed
/// point so long timelines never accumulate drift.
///
/// # Errors
/// Propagates `Timeline::new` refusals.
pub fn timeline(index: &Index) -> Result<Timeline, Refusal> {
    let delays: Vec<(u32, u32)> = index
        .frames
        .iter()
        .map(|frame| clamp_delay(frame.delay_num, frame.delay_den))
        .collect();
    let (base, durations) = choose_timing(&delays)?;
    let repeat = NonZeroU32::new(index.plays).map_or(Repeat::Forever, Repeat::Plays);
    Timeline::new(base, durations, repeat)
}

/// Applies the APNG `den == 0 => 100` rule, browser 10 ms clamp (`<= 10 ms`
/// becomes `1/10` s), and GCD reduction.
const fn clamp_delay(delay_num: u16, delay_den: u16) -> (u32, u32) {
    let num = delay_num as u32;
    let den = if delay_den == 0 {
        100
    } else {
        delay_den as u32
    };
    if 100 * num <= den {
        return (1, 10);
    }
    let g = gcd(num, den);
    (num / g, den / g)
}

const fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn choose_timing(delays: &[(u32, u32)]) -> Result<(TimeBase, Vec<NonZeroU32>), Refusal> {
    let mut exact_lcm = Some(1_u64);
    for &(_, den) in delays {
        if let Some(current) = exact_lcm {
            let g = u64::from(gcd(
                u32::try_from(current % u64::from(den)).unwrap_or(0),
                den,
            ));
            let next = (current / g).checked_mul(u64::from(den));
            exact_lcm = next.filter(|&v| v <= u64::from(TimeBase::MAX_PER_SECOND));
        }
    }

    if let Some(lcm) = exact_lcm
        && let Ok(per_second) = u32::try_from(lcm)
        && let Some(ticks) = exact_ticks(delays, lcm)
    {
        return Ok((TimeBase::new(per_second)?, ticks));
    }

    for per_second in FALLBACK_BASES {
        if let Some(ticks) = rounded_ticks(delays, per_second) {
            return Ok((TimeBase::new(per_second)?, ticks));
        }
    }
    Err(Refusal::Backend)
}

fn exact_ticks(delays: &[(u32, u32)], base: u64) -> Option<Vec<NonZeroU32>> {
    let mut out = Vec::with_capacity(delays.len());
    for &(num, den) in delays {
        let ticks = u64::from(num).checked_mul(base / u64::from(den))?;
        let ticks = u32::try_from(ticks).ok().and_then(NonZeroU32::new)?;
        out.push(ticks);
    }
    Some(out)
}

/// Rounds cumulative exact presentation boundaries in Q64.64 fixed point so
/// fallback durations never accumulate drift across long timelines.
fn rounded_ticks(delays: &[(u32, u32)], base: u32) -> Option<Vec<NonZeroU32>> {
    let mut out = Vec::with_capacity(delays.len());
    let mut cum_q64 = 0_u128;
    let mut prev_tick = 0_u64;
    for &(num, den) in delays {
        let scaled = u128::from(num) * u128::from(base);
        let den128 = u128::from(den);
        let whole = scaled / den128;
        let rem = scaled % den128;
        let frac = ((rem << 64) + den128 / 2) / den128;
        let delta_q64 = (whole << 64).checked_add(frac)?;
        cum_q64 = cum_q64.checked_add(delta_q64)?;
        let next_tick = u64::try_from((cum_q64 + (1_u128 << 63)) >> 64).ok()?;
        let ticks = u32::try_from(next_tick.checked_sub(prev_tick)?)
            .ok()
            .and_then(NonZeroU32::new)?;
        prev_tick = next_tick;
        out.push(ticks);
    }
    Some(out)
}

/// Exact integer straight-alpha Porter-Duff source-over (`src` over `dst`).
///
/// Uses unrounded weights `ws = 255 * sa`, `wd = da * (255 - sa)`, `w = ws + wd`.
/// Output alpha is `(w + 127) / 255` (exact nearest integer; 255 is odd). Each
/// output color channel is `(sc * ws + dc * wd + w / 2) / w`, which rounds once
/// to the nearest integer with ties rounded up.
#[must_use]
pub const fn over(dst: [u8; 4], src: [u8; 4]) -> [u8; 4] {
    let [sr, sg, sb, sa] = src;
    if sa == 0 {
        return dst;
    }
    let [dr, dg, db, da] = dst;
    if sa == 255 || da == 0 {
        return src;
    }
    let sa_u = sa as u32;
    let da_u = da as u32;
    let ws = 255 * sa_u;
    let wd = da_u * (255 - sa_u);
    let w = ws + wd;
    let half = w / 2;
    let out_a = ((w + 127) / 255).to_le_bytes()[0];
    // `w` is in `509..=65025` and every numerator `s*ws + d*wd + w/2 < 256*w`,
    // so `ceil(2^40 / w)` gives an exact single-division reciprocal for all
    // three channels in `u64` (`numer * recip < 2^49`).
    let w64 = w as u64;
    let recip = (1_u64 << 40).div_ceil(w64);
    [
        mix_channel(sr, dr, ws, wd, half, recip),
        mix_channel(sg, dg, ws, wd, half, recip),
        mix_channel(sb, db, ws, wd, half, recip),
        out_a,
    ]
}

const fn mix_channel(s: u8, d: u8, ws: u32, wd: u32, half: u32, recip: u64) -> u8 {
    let numer = (s as u32 * ws + d as u32 * wd + half) as u64;
    ((numer * recip) >> 40).to_le_bytes()[0]
}

/// Reusable per-animation scratch buffers for single-pass APNG decoding,
/// avoiding per-frame 128 KiB inflate-window and scanline allocations.
#[derive(Default)]
pub struct Scratch {
    window: Vec<u8>,
    curr_row: Vec<u8>,
    prev_row: Vec<u8>,
}

impl Scratch {
    fn prepare(&mut self, window_len: usize, max_row_bytes: usize) {
        if self.window.len() != window_len {
            self.window.clear();
            if self.window.capacity() < window_len {
                self.window.reserve_exact(window_len);
            }
            self.window.resize(window_len, 0);
        }
        let needed = 1 + max_row_bytes;
        if self.curr_row.len() < needed {
            self.curr_row.resize(needed, 0);
        }
        if self.prev_row.len() < needed {
            self.prev_row.resize(needed, 0);
        }
    }
}

/// Decodes and composites one APNG frame onto `canvas` in a single zlib pass,
/// resuming past the `*done_rows` already applied to `canvas`.
///
/// Charges chunk reads, inflated bytes, and composited rows against `fuel`,
/// refusing as `Exhausted` once spent while preserving completed rows. `cancel`
/// is polled inside `FrameStream` (per chunk and every 16 KiB) and after every
/// scanline. Panics unwinding from `png` refuse as `Backend`.
///
/// # Errors
/// Refuses cancellation as `Cancelled`, work-budget or decoder memory limits
/// as `Exhausted`, corrupt zlib/Adler-32/CRC/filter/row data as `Invalid`, and
/// panics or broken decoder contracts as `Backend`.
#[allow(clippy::too_many_arguments)]
pub fn paint(
    bytes: &[u8],
    index: &Index,
    frame_index: u32,
    canvas: &mut [u8],
    dirty: &mut Dirty,
    scratch: &mut Scratch,
    done_rows: &mut u32,
    done_covered: &mut u64,
    fuel: &mut u64,
    cancel: Cancel<'_>,
) -> Result<bool, Refusal> {
    const WINDOW: usize = 128 * 1024;
    const LOOKBACK: usize = 32 * 1024;
    const SHIFT_AT: usize = 96 * 1024;

    let frame = &index.frames[frame_index as usize];
    let interlaced = index.ihdr_tail[4] == 1;
    let total_rows = frame_row_count(frame.rect.width, frame.rect.height, interlaced);
    let expected = expected_raw_bytes(index, frame).ok_or(Refusal::Backend)?;
    let format = ColorFormat::from_index(bytes, index)?;
    let max_row_bytes = format.row_data_bytes(frame.rect.width);
    scratch.prepare(WINDOW, max_row_bytes);

    let mut stream = FrameStream::new(bytes, index, frame);
    let mut opts = DecodeOptions::default();
    opts.set_ignore_adler32(false);
    // `FrameStream` verifies `fdAT` CRCs directly; `StreamingDecoder` verifies `IDAT` CRCs.
    opts.set_ignore_crc(!frame.is_idat);
    let mut decoder = StreamingDecoder::new_with_options(opts);
    let mut region = UnfilterRegion::default();
    let mut total_produced = 0_u64;

    let mut row_sink = (*done_rows < total_rows).then(|| {
        RowSink::new(
            canvas,
            dirty,
            &mut scratch.curr_row,
            &mut scratch.prev_row,
            done_rows,
            done_covered,
            index.screen.width(),
            frame,
            interlaced,
            format,
        )
    });

    let window = &mut scratch.window;
    loop {
        // Keep `region.filled <= SHIFT_AT < WINDOW` on every `update` call so
        // `png`'s `zlib::finish` always has spare output room and never skips
        // Adler-32 verification on a full buffer.
        if region.filled > SHIFT_AT {
            let drop_bytes = region.filled - LOOKBACK;
            window.copy_within(drop_bytes..region.filled, 0);
            region.filled = LOOKBACK;
            region.available = region.available.saturating_sub(drop_bytes);
        }
        let slice = stream.next_slice(fuel, cancel)?;
        if slice.is_empty() {
            return Err(Refusal::Invalid);
        }
        let before = region.filled;
        let (consumed, event) = guarded(|| {
            decoder
                .update(slice, Some(&mut region.as_buf(window)))
                .map_err(|error| classify(&error))
        })?;
        stream.advance(consumed);

        let produced = region.filled.saturating_sub(before);
        if produced > 0 {
            total_produced = total_produced.saturating_add(produced as u64);
            if total_produced > expected {
                return Err(Refusal::Invalid);
            }
            let new_bytes = &window[before..region.filled];
            if let Some(sink) = row_sink.as_mut() {
                sink.push(new_bytes, fuel, cancel)?;
            } else {
                burn(fuel, produced as u64)?;
                cancel.check()?;
            }
        }
        if matches!(event, Decoded::ImageDataFlushed) {
            let finished_rows = match row_sink {
                Some(sink) => *sink.done_rows,
                None => *done_rows,
            };
            if total_produced != expected || finished_rows != total_rows {
                return Err(Refusal::Invalid);
            }
            let total = u64::from(index.screen.width()) * u64::from(index.screen.height());
            return Ok(*done_covered == total);
        }
        if consumed == 0 {
            burn(fuel, 1)?;
            cancel.check()?;
            if region.filled > LOOKBACK {
                let drop_bytes = region.filled - LOOKBACK;
                window.copy_within(drop_bytes..region.filled, 0);
                region.filled = LOOKBACK;
                region.available = region.available.saturating_sub(drop_bytes);
            }
        }
    }
}

fn frame_row_count(width: u32, height: u32, interlaced: bool) -> u32 {
    if !interlaced {
        return height;
    }
    let mut rows = 0_u32;
    for (_, x_step, x_off, y_step, y_off) in ADAM7_PASSES {
        let samples = width.saturating_sub(x_off).div_ceil(x_step);
        let lines = height.saturating_sub(y_off).div_ceil(y_step);
        if samples > 0 {
            rows += lines;
        }
    }
    rows
}

fn burn(fuel: &mut u64, work: u64) -> Result<(), Refusal> {
    *fuel = fuel.checked_sub(work).ok_or(Refusal::Exhausted)?;
    Ok(())
}

/// Exact filtered scanline byte count required by `frame` under PNG encoding.
fn expected_raw_bytes(index: &Index, frame: &Frame) -> Option<u64> {
    let samples_per_pixel: u64 = match index.ihdr_tail[1] {
        0 | 3 => 1,
        2 => 3,
        4 => 2,
        6 => 4,
        _ => return None,
    };
    let bpp = u64::from(index.ihdr_tail[0]).checked_mul(samples_per_pixel)?;
    let row = |w: u32| u64::from(w).checked_mul(bpp)?.div_ceil(8).checked_add(1);
    if index.ihdr_tail[4] == 0 {
        return row(frame.rect.width)?.checked_mul(u64::from(frame.rect.height));
    }
    let mut total = 0_u64;
    for (_, x_step, x_off, y_step, y_off) in ADAM7_PASSES {
        let samples = frame.rect.width.saturating_sub(x_off).div_ceil(x_step);
        let lines = frame.rect.height.saturating_sub(y_off).div_ceil(y_step);
        if samples > 0 && lines > 0 {
            total = total.checked_add(row(samples)?.checked_mul(u64::from(lines))?)?;
        }
    }
    Some(total)
}

#[derive(Clone, Copy, Default)]
struct Pass {
    x_step: u32,
    x_off: u32,
    y_step: u32,
    y_off: u32,
    samples: u32,
    lines: u32,
    row_bytes: usize,
}

struct RowSink<'a> {
    canvas: &'a mut [u8],
    dirty: &'a mut Dirty,
    curr_row: &'a mut [u8],
    prev_row: &'a mut [u8],
    done_rows: &'a mut u32,
    done_covered: &'a mut u64,
    passes: [Pass; 7],
    pass_count: usize,
    pass_idx: usize,
    line_in_pass: u32,
    row_index: u32,
    row_filled: usize,
    has_prev: bool,
    screen_width: u32,
    frame: &'a Frame,
    format: ColorFormat,
}

impl<'a> RowSink<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        canvas: &'a mut [u8],
        dirty: &'a mut Dirty,
        curr_row: &'a mut [u8],
        prev_row: &'a mut [u8],
        done_rows: &'a mut u32,
        done_covered: &'a mut u64,
        screen_width: u32,
        frame: &'a Frame,
        interlaced: bool,
        format: ColorFormat,
    ) -> Self {
        let mut passes = [Pass::default(); 7];
        let mut pass_count = 0;
        if interlaced {
            for (_, x_step, x_off, y_step, y_off) in ADAM7_PASSES {
                let samples = frame.rect.width.saturating_sub(x_off).div_ceil(x_step);
                let lines = frame.rect.height.saturating_sub(y_off).div_ceil(y_step);
                if samples > 0 && lines > 0 {
                    passes[pass_count] = Pass {
                        x_step,
                        x_off,
                        y_step,
                        y_off,
                        samples,
                        lines,
                        row_bytes: format.row_data_bytes(samples),
                    };
                    pass_count += 1;
                }
            }
        } else {
            passes[0] = Pass {
                x_step: 1,
                x_off: 0,
                y_step: 1,
                y_off: 0,
                samples: frame.rect.width,
                lines: frame.rect.height,
                row_bytes: format.row_data_bytes(frame.rect.width),
            };
            pass_count = 1;
        }
        Self {
            canvas,
            dirty,
            curr_row,
            prev_row,
            done_rows,
            done_covered,
            passes,
            pass_count,
            pass_idx: 0,
            line_in_pass: 0,
            row_index: 0,
            row_filled: 0,
            has_prev: false,
            screen_width,
            frame,
            format,
        }
    }

    fn push(&mut self, mut data: &[u8], fuel: &mut u64, cancel: Cancel<'_>) -> Result<(), Refusal> {
        while !data.is_empty() {
            if self.pass_idx >= self.pass_count {
                return Err(Refusal::Backend);
            }
            let pass = self.passes[self.pass_idx];
            let filtered_len = 1 + pass.row_bytes;
            let take = data.len().min(filtered_len - self.row_filled);
            burn(fuel, take as u64)?;
            self.curr_row[self.row_filled..self.row_filled + take].copy_from_slice(&data[..take]);
            self.row_filled += take;
            data = &data[take..];

            if self.row_filled == filtered_len {
                self.finish_row(pass, fuel, cancel)?;
            }
        }
        Ok(())
    }

    fn finish_row(
        &mut self,
        pass: Pass,
        fuel: &mut u64,
        cancel: Cancel<'_>,
    ) -> Result<(), Refusal> {
        let filter = self.curr_row[0];
        let row_bytes = pass.row_bytes;
        let prev = if self.has_prev {
            &self.prev_row[1..=row_bytes]
        } else {
            &[]
        };

        if self.row_index >= *self.done_rows {
            burn(fuel, 1 + u64::from(pass.samples))?;
            unfilter_row(
                filter,
                self.format.filter_bpp(),
                prev,
                &mut self.curr_row[1..=row_bytes],
            )?;
            let y = self.frame.rect.top + pass.y_off + self.line_in_pass * pass.y_step;
            let left = self.frame.rect.left + pass.x_off;
            let right = left + (pass.samples - 1) * pass.x_step + 1;
            self.dirty.mark(y, left, right);
            *self.done_covered += self.format.composite_row(
                self.canvas,
                self.screen_width,
                y,
                left,
                pass.x_step,
                pass.samples,
                &self.curr_row[1..=row_bytes],
                self.frame.blend,
            );
            *self.done_rows += 1;
        } else {
            burn(fuel, 1)?;
            unfilter_row(
                filter,
                self.format.filter_bpp(),
                prev,
                &mut self.curr_row[1..=row_bytes],
            )?;
        }

        mem::swap(&mut self.curr_row, &mut self.prev_row);
        self.row_filled = 0;
        self.row_index += 1;
        self.line_in_pass += 1;
        if self.line_in_pass == pass.lines {
            self.line_in_pass = 0;
            self.pass_idx += 1;
            self.has_prev = false;
        } else {
            self.has_prev = true;
        }
        cancel.check()
    }
}

/// PNG RFC 2083 Paeth predictor (`p = a + b - c`, nearest of `a`, `b`, `c`,
/// breaking ties `a` then `b` then `c`).
const fn paeth(a: u8, b: u8, c: u8) -> u8 {
    let a_i = a as i16;
    let b_i = b as i16;
    let c_i = c as i16;
    let da = a_i - c_i;
    let db = b_i - c_i;
    let pa = db.abs();
    let pb = da.abs();
    let pc = (da + db).abs();
    let mut out = a;
    let mut min = pa;
    if pb < min {
        min = pb;
        out = b;
    }
    if pc < min {
        out = c;
    }
    out
}

/// Reconstructs one PNG filtered scanline in place.
///
/// `prev` must be empty (first scanline of a pass) or have the exact length of
/// `curr`. Refuses unknown filter bytes (`>= 5`) as `Invalid`.
fn unfilter_row(filter: u8, bpp: usize, prev: &[u8], curr: &mut [u8]) -> Result<(), Refusal> {
    if bpp == 0 || (!prev.is_empty() && prev.len() != curr.len()) {
        return Err(Refusal::Backend);
    }
    match filter {
        0 => Ok(()),
        1 => {
            unfilter_sub(bpp, curr);
            Ok(())
        }
        2 => {
            if !prev.is_empty() {
                for (c, &p) in curr.iter_mut().zip(prev) {
                    *c = c.wrapping_add(p);
                }
            }
            Ok(())
        }
        3 => {
            unfilter_avg(bpp, prev, curr);
            Ok(())
        }
        4 => {
            if prev.is_empty() {
                // `paeth(a, 0, 0) == a` for every `a`, so Paeth on the first
                // row of a pass is identical to Sub.
                unfilter_sub(bpp, curr);
            } else {
                unfilter_paeth(bpp, prev, curr);
            }
            Ok(())
        }
        _ => Err(Refusal::Invalid),
    }
}

fn unfilter_sub(bpp: usize, curr: &mut [u8]) {
    match bpp {
        1 => unfilter_sub_bpp::<1>(curr),
        2 => unfilter_sub_bpp::<2>(curr),
        3 => unfilter_sub_bpp::<3>(curr),
        4 => unfilter_sub_bpp::<4>(curr),
        6 => unfilter_sub_bpp::<6>(curr),
        8 => unfilter_sub_bpp::<8>(curr),
        _ => {
            for i in bpp..curr.len() {
                curr[i] = curr[i].wrapping_add(curr[i - bpp]);
            }
        }
    }
}

fn unfilter_sub_bpp<const BPP: usize>(curr: &mut [u8]) {
    let mut prev = [0_u8; BPP];
    let blocks = curr.len() / BPP;
    let body = &mut curr[..blocks * BPP];
    for blk in 0..blocks {
        let base = blk * BPP;
        let dst = &mut body[base..base + BPP];
        for lane in 0..BPP {
            let val = dst[lane].wrapping_add(prev[lane]);
            dst[lane] = val;
            prev[lane] = val;
        }
    }
    let tail = blocks * BPP;
    for i in tail..curr.len() {
        curr[i] = curr[i].wrapping_add(prev[i - tail]);
    }
}

fn unfilter_avg(bpp: usize, prev: &[u8], curr: &mut [u8]) {
    if prev.is_empty() {
        for i in bpp..curr.len() {
            curr[i] = curr[i].wrapping_add(curr[i - bpp] >> 1);
        }
        return;
    }
    match bpp {
        1 => unfilter_avg_bpp::<1>(prev, curr),
        2 => unfilter_avg_bpp::<2>(prev, curr),
        3 => unfilter_avg_bpp::<3>(prev, curr),
        4 => unfilter_avg_bpp::<4>(prev, curr),
        6 => unfilter_avg_bpp::<6>(prev, curr),
        8 => unfilter_avg_bpp::<8>(prev, curr),
        _ => {
            let head = bpp.min(curr.len());
            for i in 0..head {
                curr[i] = curr[i].wrapping_add(prev[i] >> 1);
            }
            for i in head..curr.len() {
                curr[i] = curr[i].wrapping_add(curr[i - bpp].midpoint(prev[i]));
            }
        }
    }
}

fn unfilter_avg_bpp<const BPP: usize>(prev_row: &[u8], curr: &mut [u8]) {
    let len = curr.len();
    let prev_row = &prev_row[..len];
    let mut left = [0_u8; BPP];
    let blocks = len / BPP;
    let body = &mut curr[..blocks * BPP];
    let prev_body = &prev_row[..blocks * BPP];
    for blk in 0..blocks {
        let base = blk * BPP;
        let dst = &mut body[base..base + BPP];
        let up = &prev_body[base..base + BPP];
        for lane in 0..BPP {
            let val = dst[lane].wrapping_add(left[lane].midpoint(up[lane]));
            dst[lane] = val;
            left[lane] = val;
        }
    }
    let tail = blocks * BPP;
    for i in tail..len {
        curr[i] = curr[i].wrapping_add(left[i - tail].midpoint(prev_row[i]));
    }
}

fn unfilter_paeth(bpp: usize, prev: &[u8], curr: &mut [u8]) {
    match bpp {
        1 => unfilter_paeth_bpp::<1>(prev, curr),
        2 => unfilter_paeth_bpp::<2>(prev, curr),
        3 => unfilter_paeth_bpp::<3>(prev, curr),
        4 => unfilter_paeth_bpp::<4>(prev, curr),
        6 => unfilter_paeth_bpp::<6>(prev, curr),
        8 => unfilter_paeth_bpp::<8>(prev, curr),
        _ => {
            let head = bpp.min(curr.len());
            for i in 0..head {
                curr[i] = curr[i].wrapping_add(prev[i]);
            }
            for i in head..curr.len() {
                curr[i] = curr[i].wrapping_add(paeth(curr[i - bpp], prev[i], prev[i - bpp]));
            }
        }
    }
}

fn unfilter_paeth_bpp<const BPP: usize>(prev_row: &[u8], curr: &mut [u8]) {
    let len = curr.len();
    let prev_row = &prev_row[..len];
    let mut a = [0_u8; BPP];
    let mut c = [0_u8; BPP];
    let blocks = len / BPP;
    let body = &mut curr[..blocks * BPP];
    let prev_body = &prev_row[..blocks * BPP];
    for blk in 0..blocks {
        let base = blk * BPP;
        let dst = &mut body[base..base + BPP];
        let up = &prev_body[base..base + BPP];
        for lane in 0..BPP {
            let b = up[lane];
            let val = dst[lane].wrapping_add(paeth(a[lane], b, c[lane]));
            dst[lane] = val;
            a[lane] = val;
            c[lane] = b;
        }
    }
    let tail = blocks * BPP;
    for i in tail..len {
        let lane = i - tail;
        let b = prev_row[i];
        curr[i] = curr[i].wrapping_add(paeth(a[lane], b, c[lane]));
    }
}

/// Narrows one 16-bit PNG sample to 8-bit via exact nearest integer
/// `(sample + 128) / 257`, matching `decode` and `resample`.
const fn narrow16(wide: u16) -> u8 {
    ((wide as u32 + 128) / 257).to_le_bytes()[0]
}

enum ColorFormat {
    GraySub {
        depth: u8,
        scale: u8,
        trns: Option<u8>,
    },
    Gray8 {
        trns: Option<u8>,
    },
    Gray16 {
        trns: Option<u16>,
    },
    Rgb8 {
        trns: Option<[u8; 3]>,
    },
    Rgb16 {
        trns: Option<[u16; 3]>,
    },
    IndexedSub {
        depth: u8,
        palette: [[u8; 4]; 256],
    },
    Indexed8 {
        palette: [[u8; 4]; 256],
    },
    Ga8,
    Ga16,
    Rgba8,
    Rgba16,
}

impl ColorFormat {
    fn from_index(bytes: &[u8], index: &Index) -> Result<Self, Refusal> {
        let [bit_depth, color_type, ..] = index.ihdr_tail;
        match color_type {
            0 => {
                // Match `png 0.18.1` (`parse_trns`): compare the low byte for
                // depths below 16 and the full big-endian u16 for 16-bit.
                let trns_low = index.trns.as_ref().map(|r| bytes[r.start + 1]);
                let trns_wide = index.trns.as_ref().map(|r| {
                    let d = &bytes[r.clone()];
                    u16::from_be_bytes([d[0], d[1]])
                });
                match bit_depth {
                    1 => Ok(Self::GraySub {
                        depth: 1,
                        scale: 255,
                        trns: trns_low,
                    }),
                    2 => Ok(Self::GraySub {
                        depth: 2,
                        scale: 85,
                        trns: trns_low,
                    }),
                    4 => Ok(Self::GraySub {
                        depth: 4,
                        scale: 17,
                        trns: trns_low,
                    }),
                    8 => Ok(Self::Gray8 { trns: trns_low }),
                    16 => Ok(Self::Gray16 { trns: trns_wide }),
                    _ => Err(Refusal::Backend),
                }
            }
            2 => match bit_depth {
                8 => {
                    let trns = index.trns.as_ref().map(|r| {
                        let d = &bytes[r.clone()];
                        [d[1], d[3], d[5]]
                    });
                    Ok(Self::Rgb8 { trns })
                }
                16 => {
                    let trns = index.trns.as_ref().map(|r| {
                        let d = &bytes[r.clone()];
                        [
                            u16::from_be_bytes([d[0], d[1]]),
                            u16::from_be_bytes([d[2], d[3]]),
                            u16::from_be_bytes([d[4], d[5]]),
                        ]
                    });
                    Ok(Self::Rgb16 { trns })
                }
                _ => Err(Refusal::Backend),
            },
            3 => {
                let plte_data = &bytes[index.plte.as_ref().ok_or(Refusal::Backend)?.clone()];
                let entries = plte_data.len() / 3;
                let trns_data = index.trns.as_ref().map_or(&[][..], |r| &bytes[r.clone()]);
                let mut palette = [[0, 0, 0, 255]; 256];
                for i in 0..entries {
                    let alpha = trns_data.get(i).copied().unwrap_or(255);
                    palette[i] = [
                        plte_data[3 * i],
                        plte_data[3 * i + 1],
                        plte_data[3 * i + 2],
                        alpha,
                    ];
                }
                match bit_depth {
                    1 | 2 | 4 => Ok(Self::IndexedSub {
                        depth: bit_depth,
                        palette,
                    }),
                    8 => Ok(Self::Indexed8 { palette }),
                    _ => Err(Refusal::Backend),
                }
            }
            4 => match bit_depth {
                8 => Ok(Self::Ga8),
                16 => Ok(Self::Ga16),
                _ => Err(Refusal::Backend),
            },
            6 => match bit_depth {
                8 => Ok(Self::Rgba8),
                16 => Ok(Self::Rgba16),
                _ => Err(Refusal::Backend),
            },
            _ => Err(Refusal::Backend),
        }
    }

    const fn filter_bpp(&self) -> usize {
        match self {
            Self::GraySub { .. }
            | Self::Gray8 { .. }
            | Self::IndexedSub { .. }
            | Self::Indexed8 { .. } => 1,
            Self::Gray16 { .. } | Self::Ga8 => 2,
            Self::Rgb8 { .. } => 3,
            Self::Ga16 | Self::Rgba8 => 4,
            Self::Rgb16 { .. } => 6,
            Self::Rgba16 => 8,
        }
    }

    const fn row_data_bytes(&self, samples: u32) -> usize {
        let count = samples as usize;
        match self {
            Self::GraySub { depth, .. } | Self::IndexedSub { depth, .. } => {
                (count * *depth as usize).div_ceil(8)
            }
            Self::Gray8 { .. } | Self::Indexed8 { .. } => count,
            Self::Gray16 { .. } | Self::Ga8 => 2 * count,
            Self::Rgb8 { .. } => 3 * count,
            Self::Ga16 | Self::Rgba8 => 4 * count,
            Self::Rgb16 { .. } => 6 * count,
            Self::Rgba16 => 8 * count,
        }
    }

    /// Composites one unfiltered scanline directly onto `canvas` at row `y`,
    /// starting at column `left` with horizontal pixel stride `x_step`.
    /// Returns how many pixels overwrote the destination independently of
    /// prior canvas content.
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn composite_row(
        &self,
        canvas: &mut [u8],
        screen_width: u32,
        y: u32,
        left: u32,
        x_step: u32,
        samples: u32,
        raw: &[u8],
        blend: Blend,
    ) -> u64 {
        let row_base = y as usize * screen_width as usize;
        let count = samples as usize;

        if x_step == 1 {
            match self {
                Self::Rgba8 => {
                    return composite_rgba8_seq(
                        canvas,
                        row_base,
                        left,
                        count,
                        &raw[..4 * count],
                        blend,
                    );
                }
                Self::Rgb8 { trns: None } => {
                    let dst_start = 4 * (row_base + left as usize);
                    let dst_row = &mut canvas[dst_start..dst_start + 4 * count];
                    for idx in 0..count {
                        let s = 3 * idx;
                        let d = 4 * idx;
                        dst_row[d] = raw[s];
                        dst_row[d + 1] = raw[s + 1];
                        dst_row[d + 2] = raw[s + 2];
                        dst_row[d + 3] = 255;
                    }
                    return u64::from(samples);
                }
                Self::Indexed8 { palette } => {
                    return composite_indexed8_seq(
                        canvas,
                        row_base,
                        left,
                        count,
                        &raw[..count],
                        palette,
                        blend,
                    );
                }
                Self::Rgba16 => {
                    return composite_rgba16_seq(
                        canvas,
                        row_base,
                        left,
                        count,
                        &raw[..8 * count],
                        blend,
                    );
                }
                _ => {}
            }
        }

        let mut covered = 0_u64;
        let mut x = left;
        match self {
            Self::GraySub { depth, scale, trns } => {
                let per_byte = 8 / usize::from(*depth);
                let mask = (1_u8 << *depth) - 1;
                for idx in 0..count {
                    let shift = (per_byte - 1 - (idx % per_byte)) * usize::from(*depth);
                    let val = (raw[idx / per_byte] >> shift) & mask;
                    let gray = val * *scale;
                    let alpha = if *trns == Some(val) { 0 } else { 255 };
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        [gray, gray, gray, alpha],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Gray8 { trns } => {
                for &gray in &raw[..count] {
                    let alpha = if *trns == Some(gray) { 0 } else { 255 };
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        [gray, gray, gray, alpha],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Gray16 { trns } => {
                for idx in 0..count {
                    let wide = u16::from_be_bytes([raw[2 * idx], raw[2 * idx + 1]]);
                    let gray = narrow16(wide);
                    let alpha = if *trns == Some(wide) { 0 } else { 255 };
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        [gray, gray, gray, alpha],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Rgb8 { trns } => {
                for idx in 0..count {
                    let off = 3 * idx;
                    let (red, green, blue) = (raw[off], raw[off + 1], raw[off + 2]);
                    let alpha = if *trns == Some([red, green, blue]) {
                        0
                    } else {
                        255
                    };
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        [red, green, blue, alpha],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Rgb16 { trns } => {
                for idx in 0..count {
                    let off = 6 * idx;
                    let r16 = u16::from_be_bytes([raw[off], raw[off + 1]]);
                    let g16 = u16::from_be_bytes([raw[off + 2], raw[off + 3]]);
                    let b16 = u16::from_be_bytes([raw[off + 4], raw[off + 5]]);
                    let alpha = if *trns == Some([r16, g16, b16]) {
                        0
                    } else {
                        255
                    };
                    let src = [narrow16(r16), narrow16(g16), narrow16(b16), alpha];
                    composite_pixel(canvas, row_base, x, src, blend, &mut covered);
                    x += x_step;
                }
            }
            Self::IndexedSub { depth, palette } => {
                let per_byte = 8 / usize::from(*depth);
                let mask = (1_u8 << *depth) - 1;
                for idx in 0..count {
                    let shift = (per_byte - 1 - (idx % per_byte)) * usize::from(*depth);
                    let val = (raw[idx / per_byte] >> shift) & mask;
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        palette[usize::from(val)],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Indexed8 { palette } => {
                for &val in &raw[..count] {
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        palette[usize::from(val)],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Ga8 => {
                for idx in 0..count {
                    let gray = raw[2 * idx];
                    let alpha = raw[2 * idx + 1];
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        [gray, gray, gray, alpha],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Ga16 => {
                for idx in 0..count {
                    let off = 4 * idx;
                    let gray = narrow16(u16::from_be_bytes([raw[off], raw[off + 1]]));
                    let alpha = narrow16(u16::from_be_bytes([raw[off + 2], raw[off + 3]]));
                    composite_pixel(
                        canvas,
                        row_base,
                        x,
                        [gray, gray, gray, alpha],
                        blend,
                        &mut covered,
                    );
                    x += x_step;
                }
            }
            Self::Rgba8 => {
                for idx in 0..count {
                    let off = 4 * idx;
                    let src = [raw[off], raw[off + 1], raw[off + 2], raw[off + 3]];
                    composite_pixel(canvas, row_base, x, src, blend, &mut covered);
                    x += x_step;
                }
            }
            Self::Rgba16 => {
                for idx in 0..count {
                    let off = 8 * idx;
                    let src = [
                        narrow16(u16::from_be_bytes([raw[off], raw[off + 1]])),
                        narrow16(u16::from_be_bytes([raw[off + 2], raw[off + 3]])),
                        narrow16(u16::from_be_bytes([raw[off + 4], raw[off + 5]])),
                        narrow16(u16::from_be_bytes([raw[off + 6], raw[off + 7]])),
                    ];
                    composite_pixel(canvas, row_base, x, src, blend, &mut covered);
                    x += x_step;
                }
            }
        }
        covered
    }
}

fn composite_rgba8_seq(
    canvas: &mut [u8],
    row_base: usize,
    left: u32,
    pixels: usize,
    src_row: &[u8],
    blend: Blend,
) -> u64 {
    let dst_start = 4 * (row_base + left as usize);
    let dst_row = &mut canvas[dst_start..dst_start + 4 * pixels];
    match blend {
        Blend::Source => {
            dst_row.copy_from_slice(src_row);
            u64::try_from(pixels).unwrap_or(u64::MAX)
        }
        Blend::Over => {
            let mut covered = 0_u64;
            for idx in 0..pixels {
                let off = 4 * idx;
                let sa = src_row[off + 3];
                if sa == 255 {
                    dst_row[off..off + 4].copy_from_slice(&src_row[off..off + 4]);
                    covered += 1;
                } else if sa != 0 {
                    let existing = [
                        dst_row[off],
                        dst_row[off + 1],
                        dst_row[off + 2],
                        dst_row[off + 3],
                    ];
                    let incoming = [src_row[off], src_row[off + 1], src_row[off + 2], sa];
                    dst_row[off..off + 4].copy_from_slice(&over(existing, incoming));
                }
            }
            covered
        }
    }
}

fn composite_indexed8_seq(
    canvas: &mut [u8],
    row_base: usize,
    left: u32,
    pixels: usize,
    indices: &[u8],
    palette: &[[u8; 4]; 256],
    blend: Blend,
) -> u64 {
    let dst_start = 4 * (row_base + left as usize);
    let dst_row = &mut canvas[dst_start..dst_start + 4 * pixels];
    match blend {
        Blend::Source => {
            for idx in 0..pixels {
                let off = 4 * idx;
                dst_row[off..off + 4].copy_from_slice(&palette[usize::from(indices[idx])]);
            }
            u64::try_from(pixels).unwrap_or(u64::MAX)
        }
        Blend::Over => {
            let mut covered = 0_u64;
            for idx in 0..pixels {
                let src = palette[usize::from(indices[idx])];
                let off = 4 * idx;
                if src[3] == 255 {
                    dst_row[off..off + 4].copy_from_slice(&src);
                    covered += 1;
                } else if src[3] != 0 {
                    let existing = [
                        dst_row[off],
                        dst_row[off + 1],
                        dst_row[off + 2],
                        dst_row[off + 3],
                    ];
                    dst_row[off..off + 4].copy_from_slice(&over(existing, src));
                }
            }
            covered
        }
    }
}

fn composite_rgba16_seq(
    canvas: &mut [u8],
    row_base: usize,
    left: u32,
    pixels: usize,
    src_row: &[u8],
    blend: Blend,
) -> u64 {
    let dst_start = 4 * (row_base + left as usize);
    let dst_row = &mut canvas[dst_start..dst_start + 4 * pixels];
    match blend {
        Blend::Source => {
            for idx in 0..pixels {
                let s = 8 * idx;
                let d = 4 * idx;
                dst_row[d] = narrow16(u16::from_be_bytes([src_row[s], src_row[s + 1]]));
                dst_row[d + 1] = narrow16(u16::from_be_bytes([src_row[s + 2], src_row[s + 3]]));
                dst_row[d + 2] = narrow16(u16::from_be_bytes([src_row[s + 4], src_row[s + 5]]));
                dst_row[d + 3] = narrow16(u16::from_be_bytes([src_row[s + 6], src_row[s + 7]]));
            }
            u64::try_from(pixels).unwrap_or(u64::MAX)
        }
        Blend::Over => {
            let mut covered = 0_u64;
            for idx in 0..pixels {
                let s = 8 * idx;
                let sa = narrow16(u16::from_be_bytes([src_row[s + 6], src_row[s + 7]]));
                if sa == 0 {
                    continue;
                }
                let src = [
                    narrow16(u16::from_be_bytes([src_row[s], src_row[s + 1]])),
                    narrow16(u16::from_be_bytes([src_row[s + 2], src_row[s + 3]])),
                    narrow16(u16::from_be_bytes([src_row[s + 4], src_row[s + 5]])),
                    sa,
                ];
                let d = 4 * idx;
                if sa == 255 {
                    dst_row[d..d + 4].copy_from_slice(&src);
                    covered += 1;
                } else {
                    let existing = [dst_row[d], dst_row[d + 1], dst_row[d + 2], dst_row[d + 3]];
                    dst_row[d..d + 4].copy_from_slice(&over(existing, src));
                }
            }
            covered
        }
    }
}

#[inline]
fn composite_pixel(
    canvas: &mut [u8],
    row_base: usize,
    x: u32,
    src: [u8; 4],
    blend: Blend,
    covered: &mut u64,
) {
    let at = 4 * (row_base + x as usize);
    let dst = &mut canvas[at..at + 4];
    match blend {
        Blend::Source => {
            dst.copy_from_slice(&src);
            *covered += 1;
        }
        Blend::Over => {
            if src[3] == 255 {
                dst.copy_from_slice(&src);
                *covered += 1;
            } else if src[3] != 0 {
                let existing = [dst[0], dst[1], dst[2], dst[3]];
                dst.copy_from_slice(&over(existing, src));
            }
        }
    }
}

fn guarded<T>(codec: impl FnOnce() -> Result<T, Refusal>) -> Result<T, Refusal> {
    catch_unwind(AssertUnwindSafe(codec)).unwrap_or(Err(Refusal::Backend))
}

const fn classify(error: &DecodingError) -> Refusal {
    match error {
        DecodingError::LimitsExceeded => Refusal::Exhausted,
        DecodingError::Format(_) | DecodingError::IoError(_) => Refusal::Invalid,
        DecodingError::Parameter(_) => Refusal::Backend,
    }
}

/// Active data chunk yielded lazily from a frame's source byte span.
enum ActiveChunk {
    Idat(Range<usize>),
    Fdat { data: Range<usize>, crc: u32 },
}

const ZERO_CRC: [u8; 4] = [0; 4];

/// Zero-copy view presenting one APNG frame as a minimal standalone PNG stream
/// (`signature`, patched `IHDR`, lazily walked `IDAT` or CRC-verified `fdAT`
/// rewritten as `IDAT`, `IEND`) for `png::StreamingDecoder`.
struct FrameStream<'a> {
    bytes: &'a [u8],
    walk_at: usize,
    walk_end: usize,
    is_idat: bool,
    header: [u8; 33],
    stage: StreamStage,
}

enum StreamStage {
    Header(usize),
    NextChunk,
    Chunk { chunk: ActiveChunk, part: ChunkPart },
    Iend(usize),
    Done,
}

enum ChunkPart {
    Start,
    Raw(usize),
    FdatHeader {
        buf: [u8; 8],
        offset: usize,
        fdat_crc: u32,
    },
    FdatPayload {
        offset: usize,
        fdat_crc: u32,
    },
    FdatCrc(usize),
}

impl<'a> FrameStream<'a> {
    fn new(bytes: &'a [u8], index: &'a Index, frame: &Frame) -> Self {
        let mut header = [0_u8; 33];
        header[0..8].copy_from_slice(&SIGNATURE);
        header[8..12].copy_from_slice(&13_u32.to_be_bytes());
        header[12..16].copy_from_slice(b"IHDR");
        header[16..20].copy_from_slice(&frame.rect.width.to_be_bytes());
        header[20..24].copy_from_slice(&frame.rect.height.to_be_bytes());
        header[24..29].copy_from_slice(&index.ihdr_tail);
        let crc = crc32_chunk(*b"IHDR", &header[16..29]);
        header[29..33].copy_from_slice(&crc.to_be_bytes());

        Self {
            bytes,
            walk_at: frame.span.start,
            walk_end: frame.span.end,
            is_idat: frame.is_idat,
            header,
            stage: StreamStage::Header(0),
        }
    }

    /// Walks lazily to the next `IDAT` or `fdAT` chunk inside `walk_at..walk_end`,
    /// skipping permitted ancillary chunks while polling cancellation and fuel.
    fn load_next_chunk(&mut self, fuel: &mut u64, cancel: Cancel<'_>) -> Result<(), Refusal> {
        let mut walk = Walk {
            bytes: &self.bytes[..self.walk_end],
            at: self.walk_at,
        };
        while let Some(raw) = walk.next()? {
            self.walk_at = walk.at;
            if self.is_idat && raw.kind == *b"IDAT" {
                self.stage = StreamStage::Chunk {
                    chunk: ActiveChunk::Idat(raw.full),
                    part: ChunkPart::Start,
                };
                return Ok(());
            }
            if !self.is_idat && raw.kind == *b"fdAT" {
                self.stage = StreamStage::Chunk {
                    chunk: ActiveChunk::Fdat {
                        data: raw.data,
                        crc: raw.crc,
                    },
                    part: ChunkPart::Start,
                };
                return Ok(());
            }
            cancel.check()?;
            burn(fuel, 1)?;
        }
        self.stage = StreamStage::Iend(0);
        Ok(())
    }

    /// Advances past any exhausted stage and returns the next non-empty slice
    /// (up to `CHUNK_POLL_STRIDE`), or `&[]` once `Done`.
    fn next_slice(&mut self, fuel: &mut u64, cancel: Cancel<'_>) -> Result<&[u8], Refusal> {
        cancel.check()?;
        burn(fuel, 1)?;
        loop {
            match &mut self.stage {
                StreamStage::Header(offset) => {
                    if *offset < self.header.len() {
                        break;
                    }
                    self.stage = StreamStage::NextChunk;
                }
                StreamStage::NextChunk => self.load_next_chunk(fuel, cancel)?,
                StreamStage::Chunk { chunk, part } => match chunk {
                    ActiveChunk::Idat(range) => match part {
                        ChunkPart::Start => *part = ChunkPart::Raw(0),
                        ChunkPart::Raw(offset) => {
                            if *offset < range.len() {
                                break;
                            }
                            self.stage = StreamStage::NextChunk;
                        }
                        _ => return Err(Refusal::Backend),
                    },
                    ActiveChunk::Fdat { data, crc } => {
                        if step_fdat(self.bytes, data, *crc, part)? {
                            break;
                        }
                        self.stage = StreamStage::NextChunk;
                    }
                },
                StreamStage::Iend(offset) => {
                    if *offset < IEND_CHUNK.len() {
                        break;
                    }
                    self.stage = StreamStage::Done;
                }
                StreamStage::Done => break,
            }
        }
        Ok(self.peek_slice())
    }

    fn peek_slice(&self) -> &[u8] {
        match &self.stage {
            StreamStage::Header(offset) => &self.header[*offset..],
            StreamStage::Chunk { chunk, part } => match (chunk, part) {
                (ActiveChunk::Idat(range), ChunkPart::Raw(offset)) => {
                    let slice = &self.bytes[range.clone()];
                    let end = (*offset + CHUNK_POLL_STRIDE).min(slice.len());
                    &slice[*offset..end]
                }
                (ActiveChunk::Fdat { .. }, ChunkPart::FdatHeader { buf, offset, .. }) => {
                    &buf[*offset..]
                }
                (ActiveChunk::Fdat { data, .. }, ChunkPart::FdatPayload { offset, .. }) => {
                    let payload = &self.bytes[data.start + 4..data.end];
                    let end = (*offset + CHUNK_POLL_STRIDE).min(payload.len());
                    &payload[*offset..end]
                }
                (ActiveChunk::Fdat { .. }, ChunkPart::FdatCrc(offset)) => &ZERO_CRC[*offset..],
                _ => &[],
            },
            StreamStage::Iend(offset) => &IEND_CHUNK[*offset..],
            StreamStage::NextChunk | StreamStage::Done => &[],
        }
    }

    fn advance(&mut self, amt: usize) {
        match &mut self.stage {
            StreamStage::Header(offset) | StreamStage::Iend(offset) => *offset += amt,
            StreamStage::Chunk { chunk, part } => match part {
                ChunkPart::Raw(offset)
                | ChunkPart::FdatHeader { offset, .. }
                | ChunkPart::FdatCrc(offset) => *offset += amt,
                ChunkPart::FdatPayload { offset, fdat_crc } => {
                    if let ActiveChunk::Fdat { data, .. } = chunk {
                        let start = data.start + 4 + *offset;
                        let consumed = &self.bytes[start..start + amt];
                        *fdat_crc = crc32_update(*fdat_crc, consumed);
                    }
                    *offset += amt;
                }
                ChunkPart::Start => {}
            },
            StreamStage::NextChunk | StreamStage::Done => {}
        }
    }
}

/// Advances one `fdAT` chunk's streaming state, returning `Ok(true)` when a
/// non-empty slice is ready or `Ok(false)` once its trailing placeholder CRC
/// has been emitted.
fn step_fdat(
    bytes: &[u8],
    data: &Range<usize>,
    crc: u32,
    part: &mut ChunkPart,
) -> Result<bool, Refusal> {
    loop {
        match part {
            ChunkPart::Start => {
                let seq = &bytes[data.start..data.start + 4];
                let payload_len = u32::try_from(data.len() - 4).map_err(|_| Refusal::Invalid)?;
                let mut buf = [0_u8; 8];
                buf[0..4].copy_from_slice(&payload_len.to_be_bytes());
                buf[4..8].copy_from_slice(b"IDAT");
                let fdat_crc = crc32_update(crc32_update(0xFFFF_FFFF_u32, b"fdAT"), seq);
                *part = ChunkPart::FdatHeader {
                    buf,
                    offset: 0,
                    fdat_crc,
                };
            }
            ChunkPart::FdatHeader {
                buf,
                offset,
                fdat_crc,
            } => {
                if *offset < buf.len() {
                    return Ok(true);
                }
                *part = ChunkPart::FdatPayload {
                    offset: 0,
                    fdat_crc: *fdat_crc,
                };
            }
            ChunkPart::FdatPayload { offset, fdat_crc } => {
                if *offset < data.len() - 4 {
                    return Ok(true);
                }
                if !*fdat_crc != crc {
                    return Err(Refusal::Invalid);
                }
                *part = ChunkPart::FdatCrc(0);
            }
            ChunkPart::FdatCrc(offset) => return Ok(*offset < ZERO_CRC.len()),
            ChunkPart::Raw(_) => return Err(Refusal::Backend),
        }
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn chunk(kind: [u8; 4], data: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(12 + data.len());
        out.extend_from_slice(&u32::try_from(data.len()).unwrap().to_be_bytes());
        out.extend_from_slice(&kind);
        out.extend_from_slice(data);
        out.extend_from_slice(&crc32_chunk(kind, data).to_be_bytes());
        out
    }

    fn ihdr(width: u32, height: u32, bit_depth: u8, color_type: u8, interlace: u8) -> Vec<u8> {
        let mut data = Vec::with_capacity(13);
        data.extend_from_slice(&width.to_be_bytes());
        data.extend_from_slice(&height.to_be_bytes());
        data.extend_from_slice(&[bit_depth, color_type, 0, 0, interlace]);
        chunk(*b"IHDR", &data)
    }

    fn actl(num_frames: u32, num_plays: u32) -> Vec<u8> {
        let mut data = Vec::with_capacity(8);
        data.extend_from_slice(&num_frames.to_be_bytes());
        data.extend_from_slice(&num_plays.to_be_bytes());
        chunk(*b"acTL", &data)
    }

    #[allow(clippy::too_many_arguments)]
    fn fctl(
        seq: u32,
        w: u32,
        h: u32,
        x: u32,
        y: u32,
        num: u16,
        den: u16,
        dispose: u8,
        blend: u8,
    ) -> Vec<u8> {
        let mut data = Vec::with_capacity(26);
        data.extend_from_slice(&seq.to_be_bytes());
        data.extend_from_slice(&w.to_be_bytes());
        data.extend_from_slice(&h.to_be_bytes());
        data.extend_from_slice(&x.to_be_bytes());
        data.extend_from_slice(&y.to_be_bytes());
        data.extend_from_slice(&num.to_be_bytes());
        data.extend_from_slice(&den.to_be_bytes());
        data.push(dispose);
        data.push(blend);
        chunk(*b"fcTL", &data)
    }

    fn fdat(seq: u32, payload: &[u8]) -> Vec<u8> {
        let mut data = Vec::with_capacity(4 + payload.len());
        data.extend_from_slice(&seq.to_be_bytes());
        data.extend_from_slice(payload);
        chunk(*b"fdAT", &data)
    }

    fn png_stream(chunks: &[Vec<u8>]) -> Vec<u8> {
        let mut out = SIGNATURE.to_vec();
        for c in chunks {
            out.extend_from_slice(c);
        }
        out
    }

    #[test]
    fn crc32_matches_png_iend_vector() {
        assert_eq!(crc32_chunk(*b"IEND", &[]), 0xAE42_6082);
    }

    #[test]
    fn still_png_refuses_as_unsupported_and_corrupt_header_as_invalid() {
        let still = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            chunk(*b"IDAT", &[1, 2]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&still, 16).unwrap_err(), Refusal::Unsupported);

        // acTL after IDAT is not an animated PNG.
        let late_actl = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            chunk(*b"IDAT", &[1, 2]),
            actl(1, 0),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&late_actl, 16).unwrap_err(), Refusal::Unsupported);

        // Missing IDAT is malformed.
        let no_idat = png_stream(&[ihdr(4, 4, 8, 6, 0), IEND_CHUNK.to_vec()]);
        assert_eq!(index(&no_idat, 16).unwrap_err(), Refusal::Invalid);

        // Bad IHDR CRC is malformed.
        let mut bad_crc = still;
        bad_crc[32] ^= 1;
        assert_eq!(index(&bad_crc, 16).unwrap_err(), Refusal::Invalid);
    }

    #[test]
    fn structural_validation_refuses_malformed_and_oversized_apng() {
        // Zero-frame acTL.
        let zero_frames = png_stream(&[
            ihdr(2, 2, 8, 6, 0),
            actl(0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&zero_frames, 16).unwrap_err(), Refusal::Invalid);

        // Too many frames declared in acTL.
        let too_many = png_stream(&[
            ihdr(2, 2, 8, 6, 0),
            actl(17, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&too_many, 16).unwrap_err(), Refusal::Exhausted);

        // Axis beyond MAX_AXIS refuses as Dimensions.
        let wide = png_stream(&[
            ihdr(MAX_AXIS + 1, 1, 8, 6, 0),
            actl(1, 0),
            fctl(0, MAX_AXIS + 1, 1, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&wide, 16).unwrap_err(), Refusal::Dimensions);

        // Sequence number gap in fcTL alone (no fdAT) refuses as Invalid.
        let bad_fctl_seq = png_stream(&[
            ihdr(2, 2, 8, 6, 0),
            actl(1, 0),
            fctl(1, 2, 2, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&bad_fctl_seq, 16).unwrap_err(), Refusal::Invalid);

        // Sequence number gap refuses as Invalid.
        let bad_seq = png_stream(&[
            ihdr(2, 2, 8, 6, 0),
            actl(2, 0),
            fctl(0, 2, 2, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            fctl(2, 2, 2, 0, 0, 1, 10, 0, 0),
            fdat(3, &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&bad_seq, 16).unwrap_err(), Refusal::Invalid);

        // Default-image fcTL smaller than IHDR refuses as Invalid.
        let small_default = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            actl(1, 0),
            fctl(0, 2, 2, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&small_default, 16).unwrap_err(), Refusal::Invalid);

        // Subframe extending outside screen refuses as Invalid.
        let out_of_bounds = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            actl(1, 0),
            chunk(*b"IDAT", &[]),
            fctl(0, 3, 2, 2, 0, 1, 10, 0, 0),
            fdat(1, &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&out_of_bounds, 16).unwrap_err(), Refusal::Invalid);

        // fcTL before acTL is legal per APNG spec.
        let fctl_first = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            fctl(0, 4, 4, 0, 0, 1, 10, 2, 0),
            actl(1, 3),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&fctl_first, 16).unwrap();
        assert_eq!(idx.frames.len(), 1);
        assert_eq!(idx.plays, 3);
        // Frame 0 `Previous` normalized to `Clear`.
        assert_eq!(idx.frames[0].disposal, Disposal::Clear);

        // Frame count mismatch (fewer frames than acTL declares).
        let short_count = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            actl(2, 0),
            fctl(0, 4, 4, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&short_count, 16).unwrap_err(), Refusal::Invalid);
    }

    fn zlib_stored(raw: &[u8]) -> Vec<u8> {
        let mut out = vec![0x78, 0x01];
        let mut rest = raw;
        loop {
            let take = rest.len().min(u16::MAX as usize);
            let (head, tail) = rest.split_at(take);
            out.push(u8::from(tail.is_empty()));
            let len = u16::try_from(head.len()).unwrap();
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(&(!len).to_le_bytes());
            out.extend_from_slice(head);
            rest = tail;
            if rest.is_empty() {
                break;
            }
        }
        let (mut s1, mut s2) = (1_u32, 0_u32);
        for &byte in raw {
            s1 = (s1 + u32::from(byte)) % 65521;
            s2 = (s2 + s1) % 65521;
        }
        out.extend_from_slice(&((s2 << 16) | s1).to_be_bytes());
        out
    }

    #[test]
    fn ancillary_between_fdats_adler32_and_large_fdat_cancel() {
        let pixel = [0_u8, 10, 20, 30, 255];
        let z = zlib_stored(&pixel);
        let mid = z.len() / 2;
        // APNG allows ancillary chunks between fdAT chunks of the same frame.
        let split_fdat = png_stream(&[
            ihdr(1, 1, 8, 6, 0),
            actl(1, 0),
            chunk(*b"IDAT", &[0]),
            fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
            fdat(1, &z[..mid]),
            chunk(*b"tEXt", b"k\0v"),
            fdat(2, &z[mid..]),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&split_fdat, 16).unwrap();
        let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (vec![0; 4], Dirty::new(1), Scratch::default(), 0, 0, 1 << 30);
        let _ = paint(
            &split_fdat,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut fuel,
            Cancel::never(),
        )
        .unwrap();
        assert_eq!(canvas, [10, 20, 30, 255]);

        // Damaged zlib Adler-32 trailer with valid enclosing CRC refuses as Invalid.
        let mut bad_adler = z;
        *bad_adler.last_mut().unwrap() ^= 1;
        let damaged = png_stream(&[
            ihdr(1, 1, 8, 6, 0),
            actl(1, 0),
            fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &bad_adler),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&damaged, 16).unwrap();
        let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (vec![0; 4], Dirty::new(1), Scratch::default(), 0, 0, 1 << 30);
        assert_eq!(
            paint(
                &damaged,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            ),
            Err(Refusal::Invalid)
        );
    }

    #[test]
    fn large_fdat_polls_cancellation_incrementally() {
        // Large single fdAT (> 64 KiB) polls cancellation incrementally every 16 KiB.
        let big_raw = vec![0_u8; 199 * (1 + 400)];
        let big_z = zlib_stored(&big_raw);
        let big = png_stream(&[
            ihdr(100, 199, 8, 6, 0),
            actl(1, 0),
            chunk(*b"IDAT", &[0]),
            fctl(0, 100, 199, 0, 0, 1, 10, 0, 0),
            fdat(1, &big_z),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&big, 16).unwrap();
        let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut fuel) = (
            vec![0; 4 * 100 * 199],
            Dirty::new(199),
            Scratch::default(),
            0,
            0,
            1 << 30,
        );
        crate::medium::trip::arm(Some(3));
        let res = paint(
            &big,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut fuel,
            Cancel::never(),
        );
        crate::medium::trip::arm(None);
        assert_eq!(res, Err(Refusal::Cancelled));
        assert!(rows < 199);
        assert!(
            paint(
                &big,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            )
            .unwrap()
        );
    }

    #[test]
    fn separate_chunk_and_missing_adler32_refuse_for_idat_and_fdat() {
        let z = zlib_stored(&[0_u8, 10, 20, 30, 255]);
        let split = z.len() - 4;
        let mut bad_tail = z[split..].to_vec();
        bad_tail[3] ^= 1;

        let cases = [
            // Separate trailing IDAT holding damaged Adler-32.
            png_stream(&[
                ihdr(1, 1, 8, 6, 0),
                actl(1, 0),
                fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
                chunk(*b"IDAT", &z[..split]),
                chunk(*b"IDAT", &bad_tail),
                IEND_CHUNK.to_vec(),
            ]),
            // IDAT with Adler-32 trailer omitted completely.
            png_stream(&[
                ihdr(1, 1, 8, 6, 0),
                actl(1, 0),
                fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
                chunk(*b"IDAT", &z[..split]),
                IEND_CHUNK.to_vec(),
            ]),
            // Separate trailing fdAT holding damaged Adler-32.
            png_stream(&[
                ihdr(1, 1, 8, 6, 0),
                actl(1, 0),
                chunk(*b"IDAT", &[0]),
                fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
                fdat(1, &z[..split]),
                fdat(2, &bad_tail),
                IEND_CHUNK.to_vec(),
            ]),
            // fdAT with Adler-32 trailer omitted completely.
            png_stream(&[
                ihdr(1, 1, 8, 6, 0),
                actl(1, 0),
                chunk(*b"IDAT", &[0]),
                fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
                fdat(1, &z[..split]),
                IEND_CHUNK.to_vec(),
            ]),
            // Small excess decompressed payload (6 bytes for 1x1 RGBA8) with valid Adler-32.
            png_stream(&[
                ihdr(1, 1, 8, 6, 0),
                actl(1, 0),
                fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
                chunk(*b"IDAT", &zlib_stored(&[0_u8, 10, 20, 30, 255, 0])),
                IEND_CHUNK.to_vec(),
            ]),
            // Large compressed bomb (256 KiB of zeros in a ~1 KiB IDAT) on a 1x1 frame:
            // must refuse permanently as Invalid even under tight fuel, never Exhausted.
            {
                let mut donor = Vec::new();
                let mut enc = png::Encoder::new(&mut donor, 512, 512);
                enc.set_color(png::ColorType::Grayscale);
                enc.set_depth(png::BitDepth::Eight);
                enc.write_header()
                    .unwrap()
                    .write_image_data(&vec![0_u8; 512 * 512])
                    .unwrap();
                let idat_pos = donor.windows(4).position(|w| w == b"IDAT").unwrap();
                let len = u32::from_be_bytes(donor[idat_pos - 4..idat_pos].try_into().unwrap());
                let payload = &donor[idat_pos + 4..idat_pos + 4 + len as usize];
                png_stream(&[
                    ihdr(1, 1, 8, 6, 0),
                    actl(1, 0),
                    fctl(0, 1, 1, 0, 0, 1, 10, 0, 0),
                    chunk(*b"IDAT", payload),
                    IEND_CHUNK.to_vec(),
                ])
            },
        ];

        for bytes in &cases {
            let idx = index(bytes, 16).unwrap();
            let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut fuel) =
                (vec![0; 4], Dirty::new(1), Scratch::default(), 0, 0, 500);
            assert_eq!(
                paint(
                    bytes,
                    &idx,
                    0,
                    &mut canvas,
                    &mut dirty,
                    &mut buf,
                    &mut rows,
                    &mut cov,
                    &mut fuel,
                    Cancel::never(),
                ),
                Err(Refusal::Invalid)
            );
        }
    }

    #[test]
    fn fragmented_empty_chunks_use_bounded_index_and_respect_fuel() {
        let z = zlib_stored(&[0_u8, 10, 20, 30, 255]);
        let mut chunks = Vec::with_capacity(20_005);
        chunks.push(ihdr(1, 1, 8, 6, 0));
        chunks.push(actl(1, 0));
        chunks.push(fctl(0, 1, 1, 0, 0, 1, 10, 0, 0));
        for _ in 0..20_000 {
            chunks.push(chunk(*b"IDAT", &[]));
        }
        chunks.push(chunk(*b"IDAT", &z));
        chunks.push(IEND_CHUNK.to_vec());
        let bytes = png_stream(&chunks);

        let idx = index(&bytes, 16).unwrap();
        assert_eq!(idx.frames.len(), 1);

        let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut low_fuel) =
            (vec![0; 4], Dirty::new(1), Scratch::default(), 0, 0, 100);
        assert_eq!(
            paint(
                &bytes,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut low_fuel,
                Cancel::never(),
            ),
            Err(Refusal::Exhausted)
        );
        assert_eq!(low_fuel, 0);
        assert_eq!(rows, 0);

        let mut plenty = 1 << 20;
        let _ = paint(
            &bytes,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut plenty,
            Cancel::never(),
        )
        .unwrap();
        assert_eq!(canvas, [10, 20, 30, 255]);
        assert!(plenty < (1 << 20) - 20_000);
        // Re-painting reuses the 128 KiB inflate window and both scanline buffers.
        let (window_ptr, curr_ptr, prev_ptr) = (
            buf.window.as_ptr(),
            buf.curr_row.as_ptr(),
            buf.prev_row.as_ptr(),
        );
        assert_eq!(buf.window.len(), 128 * 1024);
        let (mut rows2, mut cov2, mut fuel2) = (0, 0, 1 << 20);
        let _ = paint(
            &bytes,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows2,
            &mut cov2,
            &mut fuel2,
            Cancel::never(),
        )
        .unwrap();
        assert_eq!(buf.window.as_ptr(), window_ptr);
        assert_eq!(buf.curr_row.as_ptr(), curr_ptr);
        assert_eq!(buf.prev_row.as_ptr(), prev_ptr);
    }

    #[test]
    fn invalid_filter_byte_refuses_and_preserves_canvas() {
        let bad = png_stream(&[
            ihdr(2, 1, 8, 6, 0),
            actl(1, 0),
            fctl(0, 2, 1, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &zlib_stored(&[5_u8, 1, 2, 3, 4, 5, 6, 7, 8])),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&bad, 16).unwrap();
        let mut canvas = vec![42_u8; 8];
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(1), Scratch::default(), 0, 0, 1 << 20);
        assert_eq!(
            paint(
                &bad,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            ),
            Err(Refusal::Invalid)
        );
        assert_eq!(canvas, vec![42_u8; 8]);
        assert_eq!(rows, 0);
    }

    #[test]
    fn sub_byte_gray_rgb_trns_and_out_of_range_palette_decode_exact_pixels() {
        // 1-bit grayscale with tRNS = 0 and Blend::Over: pixels 0, 1, 0, 1 -> 0b0101_0000 = 0x50.
        let g1 = png_stream(&[
            ihdr(4, 1, 1, 0, 0),
            chunk(*b"tRNS", &[0x00, 0x00]),
            actl(1, 0),
            fctl(0, 4, 1, 0, 0, 1, 10, 0, 1),
            chunk(*b"IDAT", &zlib_stored(&[0_u8, 0x50])),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&g1, 16).unwrap();
        let mut canvas = [7, 8, 9, 255].repeat(4);
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(1), Scratch::default(), 0, 0, 1 << 20);
        assert!(
            !paint(
                &g1,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            )
            .unwrap()
        );
        assert_eq!(
            canvas,
            [
                7, 8, 9, 255, 255, 255, 255, 255, 7, 8, 9, 255, 255, 255, 255, 255
            ]
        );

        // 8-bit RGB with tRNS = (10, 20, 30) and Blend::Over.
        let rgb8 = png_stream(&[
            ihdr(2, 1, 8, 2, 0),
            chunk(*b"tRNS", &[0, 10, 0, 20, 0, 30]),
            actl(1, 0),
            fctl(0, 2, 1, 0, 0, 1, 10, 0, 1),
            chunk(*b"IDAT", &zlib_stored(&[0_u8, 10, 20, 30, 11, 22, 33])),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&rgb8, 16).unwrap();
        let mut canvas = vec![5, 6, 7, 255, 0, 0, 0, 0];
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(1), Scratch::default(), 0, 0, 1 << 20);
        assert!(
            !paint(
                &rgb8,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            )
            .unwrap()
        );
        assert_eq!(canvas, [5, 6, 7, 255, 11, 22, 33, 255]);

        // Indexed 8-bit with only 1 PLTE entry: index 2 maps to opaque black.
        let oob_pal = png_stream(&[
            ihdr(2, 1, 8, 3, 0),
            chunk(*b"PLTE", &[9, 8, 7]),
            actl(1, 0),
            fctl(0, 2, 1, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &zlib_stored(&[0_u8, 0, 2])),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&oob_pal, 16).unwrap();
        let mut canvas = vec![99; 8];
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(1), Scratch::default(), 0, 0, 1 << 20);
        assert!(
            paint(
                &oob_pal,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            )
            .unwrap()
        );
        assert_eq!(canvas, [9, 8, 7, 255, 0, 0, 0, 255]);
    }

    #[test]
    fn noncanonical_trns_high_bytes_match_low_byte_for_sub_16bit() {
        // Noncanonical Gray8 and RGB8 tRNS with nonzero high bytes match on
        // the low byte, matching `png 0.18.1` (`parse_trns`).
        let gray8_hi = png_stream(&[
            ihdr(2, 1, 8, 0, 0),
            chunk(*b"tRNS", &[0x01, 10]),
            actl(1, 0),
            fctl(0, 2, 1, 0, 0, 1, 10, 0, 1),
            chunk(*b"IDAT", &zlib_stored(&[0_u8, 10, 20])),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&gray8_hi, 16).unwrap();
        let mut canvas = vec![77, 66, 55, 255, 0, 0, 0, 0];
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(1), Scratch::default(), 0, 0, 1 << 20);
        assert!(
            !paint(
                &gray8_hi,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            )
            .unwrap()
        );
        assert_eq!(canvas, [77, 66, 55, 255, 20, 20, 20, 255]);

        let rgb8_hi = png_stream(&[
            ihdr(2, 1, 8, 2, 0),
            chunk(*b"tRNS", &[0x02, 10, 0x03, 20, 0x04, 30]),
            actl(1, 0),
            fctl(0, 2, 1, 0, 0, 1, 10, 0, 1),
            chunk(*b"IDAT", &zlib_stored(&[0_u8, 10, 20, 30, 11, 22, 33])),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&rgb8_hi, 16).unwrap();
        let mut canvas = vec![5, 6, 7, 255, 0, 0, 0, 0];
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(1), Scratch::default(), 0, 0, 1 << 20);
        assert!(
            !paint(
                &rgb8_hi,
                &idx,
                0,
                &mut canvas,
                &mut dirty,
                &mut buf,
                &mut rows,
                &mut cov,
                &mut fuel,
                Cancel::never(),
            )
            .unwrap()
        );
        assert_eq!(canvas, [5, 6, 7, 255, 11, 22, 33, 255]);
    }

    fn encode_single_frame_rgba8(w: u32, h: u32, pixels: &[u8]) -> Vec<u8> {
        let mut encoded = Vec::new();
        let mut enc = png::Encoder::new(&mut encoded, w, h);
        enc.set_color(png::ColorType::Rgba);
        enc.set_depth(png::BitDepth::Eight);
        enc.set_animated(1, 0).unwrap();
        let mut writer = enc.write_header().unwrap();
        writer.set_frame_delay(1, 10).unwrap();
        writer.write_image_data(pixels).unwrap();
        writer.finish().unwrap();
        encoded
    }

    #[test]
    fn rolling_window_shifts_preserve_pixels_resumption_and_adler32_checks() {
        // 256x280 RGBA8 = 287,000 filtered bytes (> 280 KiB), forcing multiple
        // compactions across the 96 KiB SHIFT_AT threshold with compressed
        // Paeth/Up/Sub/Avg rows produced by `png::Encoder`.
        let (w, h) = (256_u32, 280_u32);
        let mut expected = vec![0_u8; (4 * w * h) as usize];
        for y in 0..h {
            for x in 0..w {
                let off = 4 * (y * w + x) as usize;
                expected[off] = ((x.wrapping_mul(3) ^ y.wrapping_mul(7)) & 0xFF) as u8;
                expected[off + 1] = ((x.wrapping_add(y.wrapping_mul(5))) & 0xFF) as u8;
                expected[off + 2] = ((y.wrapping_mul(11).wrapping_sub(x)) & 0xFF) as u8;
                expected[off + 3] = 255;
            }
        }
        let encoded = encode_single_frame_rgba8(w, h, &expected);
        let idx = index(&encoded, 16).unwrap();

        // Cancel mid-frame across shift boundaries and resume to exact pixels.
        let mut canvas = vec![0_u8; expected.len()];
        let (mut dirty, mut buf, mut rows, mut cov, mut fuel) =
            (Dirty::new(h), Scratch::default(), 0, 0, 1 << 30);
        crate::medium::trip::arm(Some(120));
        let first = paint(
            &encoded,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut fuel,
            Cancel::never(),
        );
        crate::medium::trip::arm(None);
        assert_eq!(first, Err(Refusal::Cancelled));
        assert!(rows > 0 && rows < h);
        let resumed = paint(
            &encoded,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut fuel,
            Cancel::never(),
        );
        assert_eq!(resumed, Ok(true));
        assert_eq!(canvas, expected);

        // Extract compressed IDAT zlib payload and check damaged/missing Adler-32.
        let (mut walk, mut zlib) = (
            Walk {
                bytes: &encoded,
                at: 8,
            },
            Vec::new(),
        );
        while let Some(c) = walk.next().unwrap() {
            if c.kind == *b"IDAT" {
                zlib.extend_from_slice(&encoded[c.data]);
            }
        }
        let mut bad_adler = zlib.clone();
        *bad_adler.last_mut().unwrap() ^= 1;
        for payload in [&bad_adler[..], &zlib[..zlib.len() - 4]] {
            let damaged = png_stream(&[
                ihdr(w, h, 8, 6, 0),
                actl(1, 0),
                fctl(0, w, h, 0, 0, 1, 10, 0, 0),
                chunk(*b"IDAT", payload),
                IEND_CHUNK.to_vec(),
            ]);
            let d_idx = index(&damaged, 16).unwrap();
            let (mut dc, mut dd, mut db, mut dr, mut dv, mut df) = (
                vec![0_u8; expected.len()],
                Dirty::new(h),
                Scratch::default(),
                0,
                0,
                1 << 30,
            );
            let res = paint(
                &damaged,
                &d_idx,
                0,
                &mut dc,
                &mut dd,
                &mut db,
                &mut dr,
                &mut dv,
                &mut df,
                Cancel::never(),
            );
            assert_eq!(res, Err(Refusal::Invalid));
        }
    }

    #[test]
    fn non_rgba8_indexed_and_16bit_gray_trns_decode_exact_pixels() {
        // 2-bit indexed (color type 3) with PLTE + partial tRNS: indices 0, 1, 2, 3 -> 0b00_01_10_11 = 0x1b.
        let z_idx = zlib_stored(&[0_u8, 0x1b]);
        let indexed = png_stream(&[
            ihdr(4, 1, 2, 3, 0),
            chunk(*b"PLTE", &[1, 2, 3, 10, 20, 30, 40, 50, 60, 70, 80, 90]),
            chunk(*b"tRNS", &[0, 128]),
            actl(1, 0),
            fctl(0, 4, 1, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &z_idx),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&indexed, 16).unwrap();
        let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut fuel) = (
            vec![0; 16],
            Dirty::new(1),
            Scratch::default(),
            0,
            0,
            1 << 20,
        );
        let covered = paint(
            &indexed,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut fuel,
            Cancel::never(),
        )
        .unwrap();
        assert!(covered);
        assert_eq!(
            canvas,
            [
                1, 2, 3, 0, 10, 20, 30, 128, 40, 50, 60, 255, 70, 80, 90, 255
            ]
        );

        // 16-bit grayscale (color type 0) with tRNS = 0x1234 and BlendOp::Over:
        // pixel 0 is transparent so backdrop survives; narrowing edge values:
        // 0x0080 -> (128 + 128) / 257 = 0, 0x0081 -> (129 + 128) / 257 = 1, 0x8080 -> 128.
        let z_g16 = zlib_stored(&[0_u8, 0x12, 0x34, 0x00, 0x80, 0x00, 0x81, 0x80, 0x80]);
        let gray16 = png_stream(&[
            ihdr(4, 1, 16, 0, 0),
            chunk(*b"tRNS", &[0x12, 0x34]),
            actl(1, 0),
            fctl(0, 4, 1, 0, 0, 1, 10, 0, 1),
            chunk(*b"IDAT", &z_g16),
            IEND_CHUNK.to_vec(),
        ]);
        let idx = index(&gray16, 16).unwrap();
        let (mut canvas, mut dirty, mut buf, mut rows, mut cov, mut fuel) = (
            vec![99, 88, 77, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            Dirty::new(1),
            Scratch::default(),
            0,
            0,
            1 << 20,
        );
        let covered = paint(
            &gray16,
            &idx,
            0,
            &mut canvas,
            &mut dirty,
            &mut buf,
            &mut rows,
            &mut cov,
            &mut fuel,
            Cancel::never(),
        )
        .unwrap();
        assert!(!covered);
        assert_eq!(
            canvas,
            [
                99, 88, 77, 255, 0, 0, 0, 255, 1, 1, 1, 255, 128, 128, 128, 255
            ]
        );
    }

    #[test]
    fn structural_validation_refuses_bad_chunk_order_and_critical_chunks() {
        // Unknown critical chunk refuses as Invalid.
        let unknown_crit = png_stream(&[
            ihdr(4, 4, 8, 6, 0),
            actl(1, 0),
            chunk(*b"XXXX", &[]),
            fctl(0, 4, 4, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&unknown_crit, 16).unwrap_err(), Refusal::Invalid);

        // PLTE after tRNS refuses as Invalid.
        let plte_after_trns = png_stream(&[
            ihdr(4, 4, 8, 2, 0),
            chunk(*b"tRNS", &[0, 0, 0, 0, 0, 0]),
            chunk(*b"PLTE", &[0, 0, 0]),
            actl(1, 0),
            fctl(0, 4, 4, 0, 0, 1, 10, 0, 0),
            chunk(*b"IDAT", &[]),
            IEND_CHUNK.to_vec(),
        ]);
        assert_eq!(index(&plte_after_trns, 16).unwrap_err(), Refusal::Invalid);
    }

    #[test]
    fn delay_clamping_lcm_and_fallback_bases() {
        // den == 0 means 100; <= 10 ms clamps to 1/10 s.
        assert_eq!(clamp_delay(0, 0), (1, 10));
        assert_eq!(clamp_delay(1, 0), (1, 10));
        assert_eq!(clamp_delay(2, 0), (1, 50));
        assert_eq!(clamp_delay(10, 1000), (1, 10));
        assert_eq!(clamp_delay(11, 1000), (11, 1000));
        assert_eq!(clamp_delay(1, 99), (1, 99));
        assert_eq!(clamp_delay(1, 101), (1, 10));

        // Exact LCM of mixed denominators: 1/24, 1/30, 1001/30000 -> LCM = 30000.
        let (base, ticks) = choose_timing(&[(1, 24), (1, 30), (1001, 30_000)]).unwrap();
        assert_eq!(base.per_second(), 30_000);
        let raw: Vec<u32> = ticks.into_iter().map(NonZeroU32::get).collect();
        assert_eq!(raw, [1250, 1000, 1001]);

        // LCM exceeding 10^9 falls back to 10^9 ticks/s with half-up rounding.
        let primes = [(2, 101), (2, 103), (2, 107), (2, 109), (2, 113)];
        let (base, ticks) = choose_timing(&primes).unwrap();
        assert_eq!(base.per_second(), 1_000_000_000);
        // 2/101 s = 19_801_980.198... ns -> 19_801_980.
        assert_eq!(ticks[0].get(), 19_801_980);

        // Maximum APNG delay (65535 s) alongside prime denominators steps down
        // to 10^4 ticks/s so every frame fits `NonZeroU32`.
        let huge = [(65535, 1), (2, 101), (2, 103), (2, 107), (2, 109), (2, 113)];
        let (base, ticks) = choose_timing(&huge).unwrap();
        assert_eq!(base.per_second(), 10_000);
        assert_eq!(ticks[0].get(), 655_350_000);
        assert_eq!(ticks[1].get(), 198);

        // 60,000 frames at 1/60 s forced onto the 10,000 Hz fallback must not
        // accumulate drift: cumulative boundary is exactly 1000 s (10^7 ticks).
        let mut long = vec![(1, 60); 60_000];
        long.push((13, 1103));
        long.push((65535, 1));
        let (base, ticks) = choose_timing(&long).unwrap();
        assert_eq!(base.per_second(), 10_000);
        let sum_60k: u64 = ticks[..60_000].iter().map(|t| u64::from(t.get())).sum();
        assert_eq!(sum_60k, 10_000_000);
    }

    #[test]
    fn guard_contains_panics_as_backend() {
        assert_eq!(guarded::<()>(|| panic!("boom")), Err(Refusal::Backend));
    }

    proptest! {
        /// Slice-by-4 `crc32_update` equals bytewise CRC-32 on arbitrary inputs.
        #[test]
        fn crc32_slice_by_4_matches_bytewise_proptest(
            seed in any::<u32>(),
            data in prop::collection::vec(any::<u8>(), 0..=256),
        ) {
            let mut expected = seed;
            for &byte in &data {
                let index = usize::from((expected ^ u32::from(byte)).to_le_bytes()[0]);
                expected = CRC_TABLES[0][index] ^ (expected >> 8);
            }
            prop_assert_eq!(crc32_update(seed, &data), expected);
        }

        /// Exact integer `over` matches floating-point Porter-Duff source-over
        /// to within half a unit (ties half up) and satisfies boundary identities.
        #[test]
        fn over_matches_exact_porter_duff(
            dr in any::<u8>(), dg in any::<u8>(), db in any::<u8>(), da in any::<u8>(),
            sr in any::<u8>(), sg in any::<u8>(), sb in any::<u8>(), sa in any::<u8>(),
        ) {
            let dst = [dr, dg, db, da];
            let src = [sr, sg, sb, sa];
            let out = over(dst, src);
            if sa == 0 {
                prop_assert_eq!(out, dst);
            } else if sa == 255 || da == 0 {
                prop_assert_eq!(out, src);
            } else {
                let ws = 255_u64 * u64::from(sa);
                let wd = u64::from(da) * u64::from(255 - sa);
                let w = ws + wd;
                // Alpha: exact nearest integer to w / 255.
                let a_err = (u64::from(out[3]) * 255).abs_diff(w);
                prop_assert!(2 * a_err < 255);
                // Channels: exact nearest integer, half up.
                for i in 0..3 {
                    let numer = u64::from(src[i]) * ws + u64::from(dst[i]) * wd;
                    let target = u64::from(out[i]) * w;
                    let diff = target.abs_diff(numer);
                    prop_assert!(2 * diff <= w);
                    if 2 * diff == w {
                        prop_assert!(target > numer, "ties must round up");
                    }
                }
            }
            // Constant color preservation when alpha > 0.
            if sa > 0 && da > 0 {
                let same = over([sr, sg, sb, da], [sr, sg, sb, sa]);
                prop_assert_eq!([same[0], same[1], same[2]], [sr, sg, sb]);
            }
        }

        /// Arbitrary bytes after the PNG signature never panic `index`.
        #[test]
        fn index_is_total_on_arbitrary_bytes(tail in prop::collection::vec(any::<u8>(), 0..512)) {
            let mut data = SIGNATURE.to_vec();
            data.extend_from_slice(&tail);
            if let Ok(idx) = index(&data, 16) {
                prop_assert!(!idx.frames.is_empty() && idx.frames.len() <= 16);
                for frame in &idx.frames {
                    prop_assert!(frame.rect.left + frame.rect.width <= idx.screen.width());
                    prop_assert!(frame.rect.top + frame.rect.height <= idx.screen.height());
                }
            }
        }
        /// `unfilter_row` rejects `filter >= 5` and is the exact inverse of
        /// PNG forward filtering across all `bpp` (`1..=8`), row lengths
        /// (`0..=64`), and first-row vs subsequent-row contexts.
        #[test]
        fn unfilter_row_inverts_forward_filter(
            filter in 0_u8..=5,
            bpp in 1_usize..=8,
            has_prev in any::<bool>(),
            orig in prop::collection::vec(any::<u8>(), 0..=64),
            prev_seed in prop::collection::vec(any::<u8>(), 64),
        ) {
            let len = orig.len();
            let prev = if has_prev { &prev_seed[..len] } else { &[] };
            if filter == 5 {
                let mut buf = orig;
                prop_assert_eq!(unfilter_row(filter, bpp, prev, &mut buf), Err(Refusal::Invalid));
                return Ok(());
            }
            let mut filtered = vec![0_u8; len];
            for i in 0..len {
                let left = if i >= bpp { orig[i - bpp] } else { 0 };
                let up = if has_prev { prev[i] } else { 0 };
                let up_left = if has_prev && i >= bpp { prev[i - bpp] } else { 0 };
                let pred = match filter {
                    0 => 0,
                    1 => left,
                    2 => up,
                    3 => left.midpoint(up),
                    4 => paeth(left, up, up_left),
                    _ => unreachable!(),
                };
                filtered[i] = orig[i].wrapping_sub(pred);
            }
            prop_assert_eq!(unfilter_row(filter, bpp, prev, &mut filtered), Ok(()));
            prop_assert_eq!(filtered, orig);
        }

        /// Sequential `Rgba8` fast path matches pixel-by-pixel reference for
        /// both `Blend::Source` and `Blend::Over` across alpha edge cases.
        #[test]
        fn sequential_rgba8_composite_matches_reference(
            screen_w in 4_u32..=12,
            left in 0_u32..=3,
            row_w in 1_u32..=4,
            y in 0_u32..=3,
            seed in any::<u64>(),
            source_blend in any::<bool>(),
        ) {
            let left = left.min(screen_w - 1);
            let row_w = row_w.min(screen_w - left);
            let screen_h = 4_u32;
            let mut state = seed;
            let mut next_byte = || {
                state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let b = (state >> 56) as u8;
                match b % 6 {
                    0 => 0,
                    1 => 255,
                    _ => b,
                }
            };
            let initial: Vec<u8> = (0..(screen_w * screen_h * 4) as usize)
                .map(|_| next_byte())
                .collect();
            let row_slice: Vec<u8> = (0..(row_w * 4) as usize).map(|_| next_byte()).collect();
            let blend = if source_blend { Blend::Source } else { Blend::Over };

            let mut fast = initial.clone();
            let fast_cov = ColorFormat::Rgba8.composite_row(
                &mut fast,
                screen_w,
                y,
                left,
                1,
                row_w,
                &row_slice,
                blend,
            );

            let mut expected = initial;
            let mut expected_cov = 0_u64;
            for (i, &src) in row_slice.as_chunks::<4>().0.iter().enumerate() {
                let at = 4 * (y as usize * screen_w as usize + left as usize + i);
                let dst = &mut expected[at..at + 4];
                match blend {
                    Blend::Source => {
                        dst.copy_from_slice(&src);
                        expected_cov += 1;
                    }
                    Blend::Over => {
                        if src[3] == 255 {
                            dst.copy_from_slice(&src);
                            expected_cov += 1;
                        } else if src[3] != 0 {
                            let existing = [dst[0], dst[1], dst[2], dst[3]];
                            dst.copy_from_slice(&over(existing, src));
                        }
                    }
                }
            }
            prop_assert_eq!(fast, expected);
            prop_assert_eq!(fast_cov, expected_cov);
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Exact boundary identities, nearest-integer alpha, and exact floor-division
    /// quotient (`q * w <= numer < (q + 1) * w`, equivalent to `q == numer / w`)
    /// for the `u64`-reciprocal `apng::over` across all `2^64` RGBA8 pixel pairs
    /// without overflow.
    #[kani::proof]
    fn apng_over_boundaries_and_alpha_exact() {
        let dst: [u8; 4] = kani::any();
        let src: [u8; 4] = kani::any();
        let out = over(dst, src);
        let [dr, dg, db, da] = dst;
        let [sr, sg, sb, sa] = src;
        if sa == 0 {
            assert_eq!(out, dst);
        } else if sa == 255 || da == 0 {
            assert_eq!(out, src);
        } else {
            let ws = 255_u32 * u32::from(sa);
            let wd = u32::from(da) * u32::from(255 - sa);
            let w = ws + wd;
            let half = w / 2;
            let a_err = (u32::from(out[3]) * 255).abs_diff(w);
            assert!(2 * a_err < 255);
            for (q, s, d) in [(out[0], sr, dr), (out[1], sg, dg), (out[2], sb, db)] {
                let numer = u32::from(s) * ws + u32::from(d) * wd + half;
                let lo = u32::from(q) * w;
                assert!(lo <= numer && numer - lo < w);
            }
        }
    }

    /// Across every `u32` seed and arbitrary 4-byte word, the slice-by-4 step
    /// in `crc32_update` equals four bytewise CRC-32 updates.
    #[kani::proof]
    #[kani::unwind(6)]
    fn apng_crc32_slice_by_4_matches_bytewise() {
        let seed: u32 = kani::any();
        let word: [u8; 4] = kani::any();
        let mut expected = seed;
        for &byte in &word {
            let index = usize::from((expected ^ u32::from(byte)).to_le_bytes()[0]);
            expected = CRC_TABLES[0][index] ^ (expected >> 8);
        }
        assert_eq!(crc32_update(seed, &word), expected);
    }

    /// Across every `u32` seed and tail length `0..=3`, `crc32_update` handles
    /// both tail-only inputs (`0..=3` bytes) and word-plus-tail inputs
    /// (`4..=7` bytes) identically to bytewise CRC-32 updates over the tail.
    /// Combined with `apng_crc32_slice_by_4_matches_bytewise`, this covers all
    /// lengths `0..=7` and full-slice equivalence by induction.
    #[kani::proof]
    #[kani::unwind(6)]
    fn apng_crc32_tail_matches_bytewise() {
        let seed: u32 = kani::any();
        let data: [u8; 7] = kani::any();
        let tail_len: usize = kani::any();
        kani::assume(tail_len <= 3);

        // Tail-only path (`0..=3` bytes, zero 4-byte words).
        let tail_only = &data[..tail_len];
        let mut expected_tail = seed;
        for &byte in tail_only {
            let index = usize::from((expected_tail ^ u32::from(byte)).to_le_bytes()[0]);
            expected_tail = CRC_TABLES[0][index] ^ (expected_tail >> 8);
        }
        assert_eq!(crc32_update(seed, tail_only), expected_tail);

        // Word-plus-tail path (`4..=7` bytes, one 4-byte word plus `0..=3` tail).
        let after_word = crc32_update(seed, &data[..4]);
        let mut expected_combined = after_word;
        for &byte in &data[4..4 + tail_len] {
            let index = usize::from((expected_combined ^ u32::from(byte)).to_le_bytes()[0]);
            expected_combined = CRC_TABLES[0][index] ^ (expected_combined >> 8);
        }
        assert_eq!(crc32_update(seed, &data[..4 + tail_len]), expected_combined);
    }

    /// Over the full APNG axis domain `1..=16384`, `ADAM7_PASSES` partitions
    /// every pixel `(px, py)` in `0..w x 0..h` into exactly one pass (bijection
    /// with in-bounds pass coordinates) and `frame_row_count(w, h, true)`
    /// equals the exact count of nonempty pass rows without overflow.
    #[kani::proof]
    #[kani::unwind(9)]
    fn apng_adam7_pixel_bijection_and_row_count() {
        let w: u32 = kani::any();
        let h: u32 = kani::any();
        let px: u32 = kani::any();
        let py: u32 = kani::any();
        kani::assume((1..=MAX_AXIS).contains(&w) && (1..=MAX_AXIS).contains(&h));
        kani::assume(px < w && py < h);

        let mut hits = 0_u32;
        let mut total_rows = 0_u32;
        for (_, x_step, x_off, y_step, y_off) in ADAM7_PASSES {
            let samples = w.saturating_sub(x_off).div_ceil(x_step);
            let lines = h.saturating_sub(y_off).div_ceil(y_step);
            if samples > 0 && lines > 0 {
                total_rows += lines;
                // Maximum emitted coordinates stay strictly inside `0..w x 0..h`.
                assert!(x_off + (samples - 1) * x_step < w);
                assert!(y_off + (lines - 1) * y_step < h);
                if px >= x_off
                    && (px - x_off).is_multiple_of(x_step)
                    && py >= y_off
                    && (py - y_off).is_multiple_of(y_step)
                {
                    let lx = (px - x_off) / x_step;
                    let ly = (py - y_off) / y_step;
                    assert!(lx < samples && ly < lines);
                    hits += 1;
                }
            }
        }
        assert_eq!(hits, 1);
        assert_eq!(frame_row_count(w, h, true), total_rows);
    }

    /// Across all `65,536` `u16` samples, `narrow16` and `ColorFormat::Rgba16`
    /// / `Ga16` narrowing is monotone, maps endpoints `0 -> 0` and
    /// `65535 -> 255`, and is an exact left inverse of `c * 257` for every `u8`
    /// level `c`.
    #[kani::proof]
    fn apng_narrow16_monotone_and_exact_roundtrip() {
        let a: u16 = kani::any();
        let b: u16 = kani::any();
        let c: u8 = kani::any();
        let na = narrow16(a);
        let nb = narrow16(b);
        if a <= b {
            assert!(na <= nb);
        }
        if a == 0 {
            assert_eq!(na, 0);
        }
        assert_eq!(narrow16(u16::from(c) * 257), c);
        let [a_hi, a_lo] = a.to_be_bytes();
        let [b_hi, b_lo] = b.to_be_bytes();
        let [c_hi, c_lo] = (u16::from(c) * 257).to_be_bytes();
        let mut rgba_dst = [0_u8; 4];
        let _ = ColorFormat::Rgba16.composite_row(
            &mut rgba_dst,
            1,
            0,
            0,
            1,
            1,
            &[a_hi, a_lo, b_hi, b_lo, c_hi, c_lo, 0xFF, 0xFF],
            Blend::Source,
        );
        assert_eq!(rgba_dst, [na, nb, c, 255]);
        let mut ga_dst = [0_u8; 4];
        let _ = ColorFormat::Ga16.composite_row(
            &mut ga_dst,
            1,
            0,
            0,
            1,
            1,
            &[a_hi, a_lo, b_hi, b_lo],
            Blend::Source,
        );
        assert_eq!(ga_dst, [na, na, na, nb]);
    }

    /// Across all `256^3` `(a, b, c)` triples, `paeth` matches RFC 2083
    /// tie-breaking and satisfies `paeth(a, 0, 0) == a` and `paeth(0, b, 0) == b`.
    #[kani::proof]
    fn apng_paeth_exact_and_identities() {
        let a: u8 = kani::any();
        let b: u8 = kani::any();
        let c: u8 = kani::any();
        let p = i32::from(a) + i32::from(b) - i32::from(c);
        let pa = (p - i32::from(a)).abs();
        let pb = (p - i32::from(b)).abs();
        let pc = (p - i32::from(c)).abs();
        let ref_paeth = if pa <= pb && pa <= pc {
            a
        } else if pb <= pc {
            b
        } else {
            c
        };
        assert_eq!(paeth(a, b, c), ref_paeth);
        assert_eq!(paeth(a, 0, 0), a);
        assert_eq!(paeth(0, b, 0), b);
    }

    /// For every filter `0..=5`, every valid PNG `bpp` in `1..=8`, both
    /// first-row (`prev` empty) and subsequent-row contexts, and row lengths
    /// `1..=4`, `unfilter_row` rejects `filter >= 5` as `Invalid` and is the
    /// exact inverse of the PNG forward filter.
    #[kani::proof]
    #[kani::unwind(5)]
    fn apng_unfilter_row_roundtrip() {
        let filter: u8 = kani::any();
        let bpp: usize = kani::any();
        let len: usize = kani::any();
        let has_prev: bool = kani::any();
        kani::assume(filter <= 5 && (1..=8).contains(&bpp) && (1..=4).contains(&len));

        let prev_arr: [u8; 4] = kani::any();
        let orig_arr: [u8; 4] = kani::any();
        let prev = if has_prev { &prev_arr[..len] } else { &[] };
        let orig = &orig_arr[..len];

        let mut buf = [0_u8; 4];
        if filter == 5 {
            assert_eq!(
                unfilter_row(filter, bpp, prev, &mut buf[..len]),
                Err(Refusal::Invalid)
            );
            return;
        }
        // Apply PNG forward filter against `orig` and `prev`.
        for i in 0..len {
            let left = if i >= bpp { orig[i - bpp] } else { 0 };
            let up = if has_prev { prev[i] } else { 0 };
            let up_left = if has_prev && i >= bpp {
                prev[i - bpp]
            } else {
                0
            };
            let pred = match filter {
                0 => 0,
                1 => left,
                2 => up,
                3 => left.midpoint(up),
                4 => paeth(left, up, up_left),
                _ => unreachable!(),
            };
            buf[i] = orig[i].wrapping_sub(pred);
        }
        assert_eq!(unfilter_row(filter, bpp, prev, &mut buf[..len]), Ok(()));
        assert_eq!(&buf[..len], orig);
    }

    /// For PNG color types `0..=8`, valid bit depths `{1, 2, 4, 8, 16}`,
    /// interlace flags `0..=1`, and frame dimensions in `1..=64` (8 full Adam7
    /// tiles per axis), `expected_raw_bytes` rejects invalid color types,
    /// matches the exact non-interlaced filtered scanline formula, and bounds
    /// Adam7 filtered bytes tightly by total pixel bits plus nonempty pass rows.
    #[kani::proof]
    #[kani::unwind(9)]
    fn apng_expected_raw_bytes_exact_and_bounded() {
        let color_type: u8 = kani::any();
        let depth_idx: usize = kani::any();
        let interlace: u8 = kani::any();
        let w: u32 = kani::any();
        let h: u32 = kani::any();
        kani::assume(color_type <= 8 && depth_idx < 5 && interlace <= 1);
        kani::assume((1..=64).contains(&w) && (1..=64).contains(&h));
        let bit_depth = [1_u8, 2, 4, 8, 16][depth_idx];

        let index = Index {
            screen: NaturalSize::new(1, 1).unwrap(),
            ihdr_tail: [bit_depth, color_type, 0, 0, interlace],
            plte: None,
            trns: None,
            frames: Vec::new(),
            plays: 0,
            has_alpha: true,
        };
        let frame = Frame {
            rect: Rect {
                left: 0,
                top: 0,
                width: w,
                height: h,
            },
            delay_num: 1,
            delay_den: 10,
            disposal: Disposal::Keep,
            blend: Blend::Source,
            span: 0..0,
            is_idat: true,
        };
        let got = expected_raw_bytes(&index, &frame);
        let spp: Option<u64> = match color_type {
            0 | 3 => Some(1),
            2 => Some(3),
            4 => Some(2),
            6 => Some(4),
            _ => None,
        };
        match spp {
            None => assert_eq!(got, None),
            Some(samples_per_pixel) => {
                let bytes = got.unwrap();
                let bpp = u64::from(bit_depth) * samples_per_pixel;
                if interlace == 0 {
                    let row_bytes = (u64::from(w) * bpp).div_ceil(8) + 1;
                    assert_eq!(bytes, row_bytes * u64::from(h));
                } else {
                    let rows = u64::from(frame_row_count(w, h, true));
                    let total_bits = u64::from(w) * u64::from(h) * bpp;
                    assert!(bytes >= total_bits.div_ceil(8) + rows);
                    assert!(bytes <= total_bits / 8 + 2 * rows);
                }
            }
        }
    }
}
