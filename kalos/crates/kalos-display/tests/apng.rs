#![cfg(feature = "apng")]

use std::{num::NonZeroU32, sync::atomic::AtomicBool, time::Duration};

use kalos_display::{
    Animation, Cancel, Extent, Format, Medium, NaturalSize, Refusal, Repeat, Source, TimeBase,
    Timeline,
};
use png::{BitDepth, BlendOp, ColorType, DisposeOp, Encoder};
use proptest::{prelude::*, sample::Index};

#[derive(Clone, Debug)]
struct FrameSpec {
    x: u32,
    y: u32,
    width: u32,
    height: u32,
    pixels: Vec<u8>,
    dispose: DisposeOp,
    blend: BlendOp,
    delay_num: u16,
    delay_den: u16,
}

#[derive(Clone, Debug)]
struct Spec {
    width: u32,
    height: u32,
    sep_default: bool,
    frames: Vec<FrameSpec>,
}

fn frame_spec(width: u32, height: u32, whole_only: bool) -> impl Strategy<Value = FrameSpec> {
    let rect = if whole_only {
        Just((0, 0, width, height)).boxed()
    } else {
        prop_oneof![
            Just((0, 0, width, height)),
            (0..width, 0..height).prop_flat_map(move |(x, y)| {
                (Just(x), Just(y), 1..=(width - x), 1..=(height - y))
            }),
        ]
        .boxed()
    };
    let dispose = prop_oneof![
        Just(DisposeOp::None),
        Just(DisposeOp::Background),
        Just(DisposeOp::Previous),
    ];
    let blend = prop_oneof![Just(BlendOp::Source), Just(BlendOp::Over)];
    let delay = (
        0..20_u16,
        prop_oneof![Just(0_u16), Just(10), Just(30), Just(100)],
    );
    // Bias alpha toward 0, 255, and mid-range so every branch of `over` is hit.
    let alpha = prop_oneof![Just(0_u8), Just(255_u8), 1..=254_u8];
    (rect, dispose, blend, delay).prop_flat_map(
        move |((x, y, w, h), dispose, blend, (num, den))| {
            let count = (w * h) as usize;
            prop::collection::vec(
                (any::<u8>(), any::<u8>(), any::<u8>(), alpha.clone()),
                count,
            )
            .prop_map(move |rgba| {
                let mut pixels = Vec::with_capacity(4 * count);
                for pixel in rgba {
                    pixels.extend_from_slice(&<[u8; 4]>::from(pixel));
                }
                FrameSpec {
                    x,
                    y,
                    width: w,
                    height: h,
                    pixels,
                    dispose,
                    blend,
                    delay_num: num,
                    delay_den: den,
                }
            })
        },
    )
}

fn spec() -> impl Strategy<Value = Spec> {
    (1..=10_u32, 1..=10_u32, any::<bool>(), 1..=8_usize).prop_flat_map(
        |(width, height, sep_default, count)| {
            let first = frame_spec(width, height, !sep_default);
            let rest = prop::collection::vec(frame_spec(width, height, false), count - 1);
            (first, rest).prop_map(move |(first, mut rest)| {
                let mut frames = Vec::with_capacity(count);
                frames.push(first);
                frames.append(&mut rest);
                Spec {
                    width,
                    height,
                    sep_default,
                    frames,
                }
            })
        },
    )
}

impl Spec {
    fn encode(&self, plays: u32) -> Vec<u8> {
        let mut out = Vec::new();
        let mut encoder = Encoder::new(&mut out, self.width, self.height);
        encoder.set_color(ColorType::Rgba);
        encoder.set_depth(BitDepth::Eight);
        encoder
            .set_animated(u32::try_from(self.frames.len()).unwrap(), plays)
            .unwrap();
        if self.sep_default {
            encoder.set_sep_def_img(true).unwrap();
        }
        let mut writer = encoder.write_header().unwrap();
        if self.sep_default {
            writer
                .write_image_data(&vec![42; (4 * self.width * self.height) as usize])
                .unwrap();
        }
        for frame in &self.frames {
            writer.set_frame_position(0, 0).unwrap();
            writer
                .set_frame_dimension(frame.width, frame.height)
                .unwrap();
            writer.set_frame_position(frame.x, frame.y).unwrap();
            writer.set_dispose_op(frame.dispose).unwrap();
            writer.set_blend_op(frame.blend).unwrap();
            writer
                .set_frame_delay(frame.delay_num, frame.delay_den)
                .unwrap();
            writer.write_image_data(&frame.pixels).unwrap();
        }
        writer.finish().unwrap();
        out
    }

    /// Independent play-from-the-start APNG reference model.
    fn composites(&self) -> Vec<Vec<u8>> {
        let (width, height) = (self.width as usize, self.height as usize);
        let mut canvas = vec![0_u8; 4 * width * height];
        let mut saved = canvas.clone();
        let mut shown = Vec::with_capacity(self.frames.len());
        for (at, frame) in self.frames.iter().enumerate() {
            if let Some(before) = at.checked_sub(1).map(|i| &self.frames[i]) {
                // APNG spec: frame 0 `Previous` behaves as `Background`.
                let dispose = if at == 1 && before.dispose == DisposeOp::Previous {
                    DisposeOp::Background
                } else {
                    before.dispose
                };
                match dispose {
                    DisposeOp::None => {}
                    DisposeOp::Background => {
                        for row in before.y..before.y + before.height {
                            for col in before.x..before.x + before.width {
                                let offset = 4 * (row as usize * width + col as usize);
                                canvas[offset..offset + 4].fill(0);
                            }
                        }
                    }
                    DisposeOp::Previous => canvas.clone_from(&saved),
                }
            }
            if frame.dispose == DisposeOp::Previous {
                saved.clone_from(&canvas);
            }
            for row in 0..frame.height {
                for col in 0..frame.width {
                    let src_at = 4 * (row as usize * frame.width as usize + col as usize);
                    let dst_at = 4 * ((frame.y + row) as usize * width + (frame.x + col) as usize);
                    let src = [
                        frame.pixels[src_at],
                        frame.pixels[src_at + 1],
                        frame.pixels[src_at + 2],
                        frame.pixels[src_at + 3],
                    ];
                    match frame.blend {
                        BlendOp::Source => canvas[dst_at..dst_at + 4].copy_from_slice(&src),
                        BlendOp::Over => {
                            let dst = [
                                canvas[dst_at],
                                canvas[dst_at + 1],
                                canvas[dst_at + 2],
                                canvas[dst_at + 3],
                            ];
                            canvas[dst_at..dst_at + 4].copy_from_slice(&ref_over(dst, src));
                        }
                    }
                }
            }
            shown.push(canvas.clone());
        }
        shown
    }
}

fn ref_over(dst: [u8; 4], src: [u8; 4]) -> [u8; 4] {
    if src[3] == 0 {
        return dst;
    }
    if src[3] == 255 || dst[3] == 0 {
        return src;
    }
    let sa = u64::from(src[3]);
    let da = u64::from(dst[3]);
    let ws = 255 * sa;
    let wd = da * (255 - sa);
    let w = ws + wd;
    let out_a = u8::try_from((w + 127) / 255).unwrap();
    let mix = |s: u8, d: u8| {
        u8::try_from((2 * (u64::from(s) * ws + u64::from(d) * wd) + w) / (2 * w)).unwrap()
    };
    [
        mix(src[0], dst[0]),
        mix(src[1], dst[1]),
        mix(src[2], dst[2]),
        out_a,
    ]
}

fn open(bytes: &[u8]) -> Result<Animation, Refusal> {
    Animation::open(Source::admit(bytes)?)
}

fn whole() -> Extent {
    Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap()
}

fn render(animation: &mut Animation, index: u32) -> Vec<u8> {
    let cue = animation.timeline().cue(index).unwrap();
    animation
        .render(cue, whole(), Cancel::never())
        .unwrap()
        .into_rgba()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Seeking in any order shows exactly what playing from the first frame
    /// shows, including after a cancelled render.
    #[test]
    fn any_seek_order_equals_playing_from_the_start(
        spec in spec(),
        targets in prop::collection::vec(any::<Index>(), 1..16),
        cancel_at in any::<Index>(),
    ) {
        let bytes = spec.encode(0);
        let mut animation = open(&bytes).unwrap();
        let shown = spec.composites();
        let timeline = animation.timeline().clone();
        prop_assert_eq!(timeline.frames() as usize, shown.len());
        let cancelled = AtomicBool::new(true);
        let cancel_at = cancel_at.index(targets.len());
        for (step, target) in targets.iter().enumerate() {
            let frame = target.index(shown.len());
            let cue = timeline.cue(u32::try_from(frame).unwrap()).unwrap();
            if step == cancel_at {
                let refused = animation.render(cue, whole(), Cancel::new(&cancelled));
                prop_assert_eq!(refused.unwrap_err(), Refusal::Cancelled);
            }
            let raster = animation.render(cue, whole(), Cancel::never()).unwrap();
            prop_assert_eq!(raster.rgba(), &shown[frame][..]);
        }
    }

    /// Fitting never upscales and keeps the timeline's shape.
    #[test]
    fn renders_fit_any_bound(spec in spec(), width in 1..=12_u32, height in 1..=12_u32) {
        let bytes = spec.encode(0);
        let mut animation = open(&bytes).unwrap();
        let natural = animation.natural();
        prop_assert_eq!((natural.width(), natural.height()), (spec.width, spec.height));
        let bound = Extent::new(width, height).unwrap();
        let last = animation
            .timeline()
            .cue(animation.timeline().frames() - 1)
            .unwrap();
        let raster = animation.render(last, bound, Cancel::never()).unwrap();
        prop_assert_eq!(raster.extent(), bound.fit(natural));
        prop_assert_eq!(animation.timeline().repeat(), Repeat::Forever);
    }
}

fn crc32(kind: [u8; 4], data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFF_u32;
    for &byte in kind.iter().chain(data.iter()) {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            crc = if crc & 1 != 0 {
                0xEDB8_8320 ^ (crc >> 1)
            } else {
                crc >> 1
            };
        }
    }
    !crc
}

fn chunk(kind: [u8; 4], data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(12 + data.len());
    out.extend_from_slice(&u32::try_from(data.len()).unwrap().to_be_bytes());
    out.extend_from_slice(&kind);
    out.extend_from_slice(data);
    out.extend_from_slice(&crc32(kind, data).to_be_bytes());
    out
}

/// Minimal uncompressed zlib stream (RFC 1950 + stored deflate block) for
/// constructing exact test fixtures without extra dev-dependencies.
fn zlib_stored(raw: &[u8]) -> Vec<u8> {
    let mut out = vec![0x78, 0x01];
    let len = u16::try_from(raw.len()).unwrap();
    out.push(0x01); // BFINAL=1, BTYPE=00 (stored)
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(&(!len).to_le_bytes());
    out.extend_from_slice(raw);
    let (mut s1, mut s2) = (1_u32, 0_u32);
    for &byte in raw {
        s1 = (s1 + u32::from(byte)) % 65521;
        s2 = (s2 + s1) % 65521;
    }
    let adler = (s2 << 16) | s1;
    out.extend_from_slice(&adler.to_be_bytes());
    out
}

#[test]
fn still_png_refuses_as_unsupported_while_still_decodable() {
    let mut png = Vec::new();
    let mut encoder = Encoder::new(&mut png, 2, 2);
    encoder.set_color(ColorType::Rgba);
    encoder.set_depth(BitDepth::Eight);
    let mut writer = encoder.write_header().unwrap();
    let pixels = [10, 20, 30, 255].repeat(4);
    writer.write_image_data(&pixels).unwrap();
    writer.finish().unwrap();

    let source = Source::admit(&png).unwrap();
    assert_eq!(source.format(), Format::Png);
    assert_eq!(source.format().medium(), Medium::Still);
    assert_eq!(Animation::open(source).unwrap_err(), Refusal::Unsupported);
    assert_eq!(open(b"%PDF-1.7").unwrap_err(), Refusal::Unsupported);

    #[cfg(feature = "decode")]
    {
        let fitted = kalos_display::decode(source, whole(), Cancel::never()).unwrap();
        assert_eq!(fitted.raster().rgba(), &pixels[..]);
    }
}

fn encode_two_frame(
    color: ColorType,
    depth: BitDepth,
    palette: Option<&[u8]>,
    trns: Option<&[u8]>,
    frame0: &[u8],
    frame1: &[u8],
    blend1: BlendOp,
) -> Vec<u8> {
    let mut out = Vec::new();
    let mut encoder = Encoder::new(&mut out, 4, 1);
    encoder.set_color(color);
    encoder.set_depth(depth);
    if let Some(p) = palette {
        encoder.set_palette(p);
    }
    if let Some(t) = trns {
        encoder.set_trns(t);
    }
    encoder.set_animated(2, 1).unwrap();
    let mut writer = encoder.write_header().unwrap();
    writer.set_dispose_op(DisposeOp::None).unwrap();
    writer.set_blend_op(BlendOp::Source).unwrap();
    writer.write_image_data(frame0).unwrap();
    writer.set_dispose_op(DisposeOp::None).unwrap();
    writer.set_blend_op(blend1).unwrap();
    writer.write_image_data(frame1).unwrap();
    writer.finish().unwrap();
    out
}

/// Grayscale (1/2/4-bit) with and without `tRNS`.
#[test]
fn grayscale_subbyte_and_trns() {
    // Grayscale 1-bit with tRNS (value 0 transparent, value 1 opaque white).
    let g1 = encode_two_frame(
        ColorType::Grayscale,
        BitDepth::One,
        None,
        Some(&[0, 0]),
        &[0b1010_0000],
        &[0b0101_0000],
        BlendOp::Over,
    );
    let mut anim = open(&g1).unwrap();
    assert_eq!(
        render(&mut anim, 0),
        [
            255, 255, 255, 255, 0, 0, 0, 0, 255, 255, 255, 255, 0, 0, 0, 0
        ]
    );
    assert_eq!(render(&mut anim, 1), [255, 255, 255, 255].repeat(4));

    // Grayscale 2-bit opaque (0, 1, 2, 3 -> 0, 85, 170, 255).
    let g2 = encode_two_frame(
        ColorType::Grayscale,
        BitDepth::Two,
        None,
        None,
        &[0b00_01_10_11],
        &[0b11_10_01_00],
        BlendOp::Over,
    );
    let mut anim = open(&g2).unwrap();
    assert_eq!(
        render(&mut anim, 0),
        [
            0, 0, 0, 255, 85, 85, 85, 255, 170, 170, 170, 255, 255, 255, 255, 255
        ]
    );
    assert_eq!(
        render(&mut anim, 1),
        [
            255, 255, 255, 255, 170, 170, 170, 255, 85, 85, 85, 255, 0, 0, 0, 255
        ]
    );

    // Grayscale 4-bit opaque.
    let g4 = encode_two_frame(
        ColorType::Grayscale,
        BitDepth::Four,
        None,
        None,
        &[0x0F, 0x5A],
        &[0xA5, 0xF0],
        BlendOp::Source,
    );
    let mut anim = open(&g4).unwrap();
    assert_eq!(
        render(&mut anim, 0),
        [
            0, 0, 0, 255, 255, 255, 255, 255, 85, 85, 85, 255, 170, 170, 170, 255
        ]
    );
}

/// Grayscale 16-bit with `tRNS` and `GrayscaleAlpha` (8/16-bit), matching
/// `decode`'s 16-bit narrowing byte-for-byte.
#[test]
fn grayscale_16bit_and_alpha() {
    // Grayscale 16-bit with tRNS (exact 16-bit match before narrowing).
    let gray16_a: Vec<u8> = [0x0000_u16, 0x0080, 0x8000, 0xFFFF]
        .into_iter()
        .flat_map(u16::to_be_bytes)
        .collect();
    let gray16_b: Vec<u8> = [0x0101_u16, 0x0080, 0x0080, 0x0080]
        .into_iter()
        .flat_map(u16::to_be_bytes)
        .collect();
    let gray16 = encode_two_frame(
        ColorType::Grayscale,
        BitDepth::Sixteen,
        None,
        Some(&0x0080_u16.to_be_bytes()),
        &gray16_a,
        &gray16_b,
        BlendOp::Over,
    );
    let mut anim = open(&gray16).unwrap();
    let f0 = render(&mut anim, 0);
    // 0x0080 is transparent; 0x8000 -> (32768 + 128) / 257 = 128.
    assert_eq!(
        f0,
        [
            0, 0, 0, 255, 0, 0, 0, 0, 128, 128, 128, 255, 255, 255, 255, 255
        ]
    );
    #[cfg(feature = "decode")]
    {
        let decoded =
            kalos_display::decode(Source::admit(&gray16).unwrap(), whole(), Cancel::never())
                .unwrap();
        assert_eq!(decoded.raster().rgba(), &f0[..]);
    }
    assert_eq!(
        render(&mut anim, 1),
        [
            1, 1, 1, 255, 0, 0, 0, 0, 128, 128, 128, 255, 255, 255, 255, 255
        ]
    );

    // GrayscaleAlpha 8-bit and 16-bit.
    let ga8 = encode_two_frame(
        ColorType::GrayscaleAlpha,
        BitDepth::Eight,
        None,
        None,
        &[100, 255, 100, 255, 100, 255, 100, 255],
        &[200, 128, 200, 0, 200, 255, 50, 64],
        BlendOp::Over,
    );
    let mut anim = open(&ga8).unwrap();
    assert_eq!(
        render(&mut anim, 1),
        [
            ref_over([100, 100, 100, 255], [200, 200, 200, 128]),
            [100, 100, 100, 255],
            [200, 200, 200, 255],
            ref_over([100, 100, 100, 255], [50, 50, 50, 64]),
        ]
        .concat()
    );

    let luma_alpha16_raw: Vec<u8> = [
        0x8080_u16, 0xFFFF, 0x0000, 0xFFFF, 0x4040, 0x8080, 0xFFFF, 0x0000,
    ]
    .into_iter()
    .flat_map(u16::to_be_bytes)
    .collect();
    let luma_alpha16 = encode_two_frame(
        ColorType::GrayscaleAlpha,
        BitDepth::Sixteen,
        None,
        None,
        &luma_alpha16_raw,
        &luma_alpha16_raw,
        BlendOp::Source,
    );
    let mut anim = open(&luma_alpha16).unwrap();
    let got_la16 = render(&mut anim, 0);
    #[cfg(feature = "decode")]
    {
        let decoded = kalos_display::decode(
            Source::admit(&luma_alpha16).unwrap(),
            whole(),
            Cancel::never(),
        )
        .unwrap();
        assert_eq!(decoded.raster().rgba(), &got_la16[..]);
    }
    assert_eq!(
        got_la16,
        [
            128, 128, 128, 255, 0, 0, 0, 255, 64, 64, 64, 128, 255, 255, 255, 0
        ]
    );
}

/// RGB (8/16-bit), RGBA (16-bit), and Indexed (2-bit with `tRNS`) color types.
#[test]
fn rgb_rgba_and_indexed_color_types() {
    // RGB 8-bit with tRNS.
    let rgb8_trns = encode_two_frame(
        ColorType::Rgb,
        BitDepth::Eight,
        None,
        Some(&[0, 1, 0, 2, 0, 3]),
        &[10, 20, 30, 1, 2, 3, 40, 50, 60, 1, 2, 3],
        &[1, 2, 3, 70, 80, 90, 1, 2, 3, 1, 2, 3],
        BlendOp::Over,
    );
    let mut anim = open(&rgb8_trns).unwrap();
    assert_eq!(
        render(&mut anim, 1),
        [
            10, 20, 30, 255, 70, 80, 90, 255, 40, 50, 60, 255, 1, 2, 3, 0
        ]
    );

    // RGB 16-bit opaque.
    let wide_rgb_data: Vec<u8> = [
        0x1010_u16, 0x2020, 0x3030, 0x8000, 0x8001, 0xFFFF, 0x0000, 0x0080, 0x0081, 0xFEFF, 0xFF00,
        0xFF80,
    ]
    .into_iter()
    .flat_map(u16::to_be_bytes)
    .collect();
    let wide_rgb = encode_two_frame(
        ColorType::Rgb,
        BitDepth::Sixteen,
        None,
        None,
        &wide_rgb_data,
        &wide_rgb_data,
        BlendOp::Over,
    );
    let mut anim = open(&wide_rgb).unwrap();
    let got_rgb16 = render(&mut anim, 0);
    #[cfg(feature = "decode")]
    {
        let decoded =
            kalos_display::decode(Source::admit(&wide_rgb).unwrap(), whole(), Cancel::never())
                .unwrap();
        assert_eq!(decoded.raster().rgba(), &got_rgb16[..]);
    }
    assert_eq!(
        got_rgb16,
        [
            0x10, 0x20, 0x30, 255, 0x80, 0x80, 0xFF, 255, 0x00, 0x00, 0x01, 255, 0xFE, 0xFE, 0xFF,
            255,
        ]
    );

    // Indexed 2-bit with partial tRNS palette (translucent + implicit opaque).
    let palette = [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120];
    let trns = [0_u8, 128];
    let idx2 = encode_two_frame(
        ColorType::Indexed,
        BitDepth::Two,
        Some(&palette),
        Some(&trns),
        &[0b10_11_10_11],
        &[0b00_01_10_01],
        BlendOp::Over,
    );
    let mut anim = open(&idx2).unwrap();
    assert_eq!(
        render(&mut anim, 1),
        [
            [70, 80, 90, 255],
            ref_over([100, 110, 120, 255], [40, 50, 60, 128]),
            [70, 80, 90, 255],
            ref_over([100, 110, 120, 255], [40, 50, 60, 128]),
        ]
        .concat()
    );
}

/// RGBA 16-bit with semi-transparent `Over` compositing.
#[test]
fn rgba_16bit_over() {
    let alpha16_first: Vec<u8> = [
        0xFFFF_u16, 0x0000, 0x0000, 0xFFFF, 0x0000, 0xFFFF, 0x0000, 0xFFFF, 0x0000, 0x0000, 0xFFFF,
        0xFFFF, 0x8080, 0x8080, 0x8080, 0xFFFF,
    ]
    .into_iter()
    .flat_map(u16::to_be_bytes)
    .collect();
    let alpha16_second: Vec<u8> = [
        0x0000_u16, 0x0000, 0xFFFF, 0x8080, 0xFFFF, 0x0000, 0x0000, 0x0000, 0x0000, 0xFFFF, 0x0000,
        0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF, 0x4040,
    ]
    .into_iter()
    .flat_map(u16::to_be_bytes)
    .collect();
    let wide_rgba = encode_two_frame(
        ColorType::Rgba,
        BitDepth::Sixteen,
        None,
        None,
        &alpha16_first,
        &alpha16_second,
        BlendOp::Over,
    );
    let mut anim = open(&wide_rgba).unwrap();
    let f0 = render(&mut anim, 0);
    assert_eq!(&f0[0..4], [255, 0, 0, 255]);
    #[cfg(feature = "decode")]
    {
        let decoded =
            kalos_display::decode(Source::admit(&wide_rgba).unwrap(), whole(), Cancel::never())
                .unwrap();
        assert_eq!(decoded.raster().rgba(), &f0[..]);
    }
    assert_eq!(
        render(&mut anim, 1),
        [
            ref_over([255, 0, 0, 255], [0, 0, 255, 128]),
            [0, 255, 0, 255],
            [0, 255, 0, 255],
            ref_over([128, 128, 128, 255], [255, 255, 255, 64]),
        ]
        .concat()
    );
}

/// Encodes an RGBA8 image into Adam7 interlaced raw scanlines (filter byte 0).
fn adam7_raw(width: u32, height: u32, rgba: &[u8]) -> Vec<u8> {
    const PASSES: [(u32, u32, u32, u32); 7] = [
        (8, 0, 8, 0),
        (8, 4, 8, 0),
        (4, 0, 8, 4),
        (4, 2, 4, 0),
        (2, 0, 4, 2),
        (2, 1, 2, 0),
        (1, 0, 2, 1),
    ];
    let mut raw = Vec::new();
    for (x_step, x_off, y_step, y_off) in PASSES {
        let samples = width.saturating_sub(x_off).div_ceil(x_step);
        let lines = height.saturating_sub(y_off).div_ceil(y_step);
        if samples == 0 || lines == 0 {
            continue;
        }
        for line in 0..lines {
            let y = y_off + line * y_step;
            raw.push(0); // Filter::None
            for s in 0..samples {
                let x = x_off + s * x_step;
                let at = 4 * (y as usize * width as usize + x as usize);
                raw.extend_from_slice(&rgba[at..at + 4]);
            }
        }
    }
    raw
}

#[test]
fn adam7_interlaced_apng_renders_exactly_in_any_order() {
    let (w, h) = (9_u32, 7_u32);
    let f0: Vec<u8> = (0..w * h)
        .flat_map(|i| {
            let v = u8::try_from((i * 7) % 256).unwrap();
            [v, v.wrapping_add(40), v.wrapping_add(80), 255]
        })
        .collect();
    // Subframe 1: 5 x 5 at (2, 1), BlendOp::Over with alpha 128, DisposeOp::Previous.
    let f1: Vec<u8> = (0..25_u32)
        .flat_map(|i| [200, u8::try_from(i * 10).unwrap(), 50, 128])
        .collect();
    // Subframe 2: 3 x 4 at (6, 3), BlendOp::Source with alpha 64, DisposeOp::None.
    let f2: Vec<u8> = (0..12_u32)
        .flat_map(|i| [10, 20, u8::try_from(i * 20).unwrap(), 64])
        .collect();

    let mut ihdr = Vec::with_capacity(13);
    ihdr.extend_from_slice(&w.to_be_bytes());
    ihdr.extend_from_slice(&h.to_be_bytes());
    ihdr.extend_from_slice(&[8, 6, 0, 0, 1]); // RGBA8, Adam7

    let mut actl = Vec::with_capacity(8);
    actl.extend_from_slice(&3_u32.to_be_bytes());
    actl.extend_from_slice(&0_u32.to_be_bytes());

    let make_fctl = |seq: u32, fw: u32, fh: u32, x: u32, y: u32, dispose: u8, blend: u8| {
        let mut d = Vec::with_capacity(26);
        d.extend_from_slice(&seq.to_be_bytes());
        d.extend_from_slice(&fw.to_be_bytes());
        d.extend_from_slice(&fh.to_be_bytes());
        d.extend_from_slice(&x.to_be_bytes());
        d.extend_from_slice(&y.to_be_bytes());
        d.extend_from_slice(&1_u16.to_be_bytes());
        d.extend_from_slice(&10_u16.to_be_bytes());
        d.push(dispose);
        d.push(blend);
        chunk(*b"fcTL", &d)
    };
    let make_fdat = |seq: u32, z: &[u8]| {
        let mut d = Vec::with_capacity(4 + z.len());
        d.extend_from_slice(&seq.to_be_bytes());
        d.extend_from_slice(z);
        chunk(*b"fdAT", &d)
    };

    let mut bytes = b"\x89PNG\r\n\x1a\n".to_vec();
    bytes.extend_from_slice(&chunk(*b"IHDR", &ihdr));
    bytes.extend_from_slice(&chunk(*b"acTL", &actl));
    bytes.extend_from_slice(&make_fctl(0, w, h, 0, 0, 0, 0));
    bytes.extend_from_slice(&chunk(*b"IDAT", &zlib_stored(&adam7_raw(w, h, &f0))));
    bytes.extend_from_slice(&make_fctl(1, 5, 5, 2, 1, 2, 1));
    bytes.extend_from_slice(&make_fdat(2, &zlib_stored(&adam7_raw(5, 5, &f1))));
    bytes.extend_from_slice(&make_fctl(3, 3, 4, 6, 3, 0, 0));
    bytes.extend_from_slice(&make_fdat(4, &zlib_stored(&adam7_raw(3, 4, &f2))));
    bytes.extend_from_slice(&chunk(*b"IEND", &[]));

    let spec = Spec {
        width: w,
        height: h,
        sep_default: false,
        frames: vec![
            FrameSpec {
                x: 0,
                y: 0,
                width: w,
                height: h,
                pixels: f0,
                dispose: DisposeOp::None,
                blend: BlendOp::Source,
                delay_num: 1,
                delay_den: 10,
            },
            FrameSpec {
                x: 2,
                y: 1,
                width: 5,
                height: 5,
                pixels: f1,
                dispose: DisposeOp::Previous,
                blend: BlendOp::Over,
                delay_num: 1,
                delay_den: 10,
            },
            FrameSpec {
                x: 6,
                y: 3,
                width: 3,
                height: 4,
                pixels: f2,
                dispose: DisposeOp::None,
                blend: BlendOp::Source,
                delay_num: 1,
                delay_den: 10,
            },
        ],
    };
    let expected = spec.composites();
    let mut anim = open(&bytes).unwrap();
    for &idx in &[2_u32, 0, 1, 2, 1, 0] {
        assert_eq!(render(&mut anim, idx), expected[idx as usize]);
    }
}

/// Multiple `fdAT` chunks (including an empty 0-payload `fdAT`), ancillary
/// chunks between frames, and a separate default `IDAT` image.
#[test]
fn multiple_fdat_chunks_and_separate_default_image() {
    let default_rgba = [10, 20, 30, 255].repeat(4);
    let frame0_rgba = [200, 100, 50, 255].repeat(4);
    let raw_row = |rgba: &[u8]| {
        let mut r = Vec::new();
        for row in rgba.as_chunks::<8>().0 {
            r.push(0);
            r.extend_from_slice(row);
        }
        r
    };
    let z_def = zlib_stored(&raw_row(&default_rgba));
    let z_f0 = zlib_stored(&raw_row(&frame0_rgba));
    let mid = z_f0.len() / 2;

    let mut ihdr = Vec::with_capacity(13);
    ihdr.extend_from_slice(&2_u32.to_be_bytes());
    ihdr.extend_from_slice(&2_u32.to_be_bytes());
    ihdr.extend_from_slice(&[8, 6, 0, 0, 0]);
    let mut actl = Vec::with_capacity(8);
    actl.extend_from_slice(&1_u32.to_be_bytes());
    actl.extend_from_slice(&1_u32.to_be_bytes());
    let mut fctl = Vec::with_capacity(26);
    fctl.extend_from_slice(&0_u32.to_be_bytes());
    fctl.extend_from_slice(&2_u32.to_be_bytes());
    fctl.extend_from_slice(&2_u32.to_be_bytes());
    fctl.extend_from_slice(&0_u32.to_be_bytes());
    fctl.extend_from_slice(&0_u32.to_be_bytes());
    fctl.extend_from_slice(&1_u16.to_be_bytes());
    fctl.extend_from_slice(&10_u16.to_be_bytes());
    fctl.extend_from_slice(&[0, 0]);

    let make_fdat = |seq: u32, part: &[u8]| {
        let mut d = Vec::with_capacity(4 + part.len());
        d.extend_from_slice(&seq.to_be_bytes());
        d.extend_from_slice(part);
        chunk(*b"fdAT", &d)
    };

    let mut bytes = b"\x89PNG\r\n\x1a\n".to_vec();
    bytes.extend_from_slice(&chunk(*b"IHDR", &ihdr));
    bytes.extend_from_slice(&chunk(*b"acTL", &actl));
    bytes.extend_from_slice(&chunk(*b"IDAT", &z_def));
    bytes.extend_from_slice(&chunk(*b"tEXt", b"note\0between"));
    bytes.extend_from_slice(&chunk(*b"fcTL", &fctl));
    bytes.extend_from_slice(&make_fdat(1, &z_f0[..mid]));
    bytes.extend_from_slice(&make_fdat(2, &[])); // empty fdAT payload
    bytes.extend_from_slice(&make_fdat(3, &z_f0[mid..]));
    bytes.extend_from_slice(&chunk(*b"IEND", &[]));

    let source = Source::admit(&bytes).unwrap();
    let mut anim = Animation::open(source).unwrap();
    assert_eq!(anim.timeline().frames(), 1);
    assert_eq!(render(&mut anim, 0), frame0_rgba);

    #[cfg(feature = "decode")]
    {
        let still = kalos_display::decode(source, whole(), Cancel::never()).unwrap();
        assert_eq!(still.raster().rgba(), &default_rgba[..]);
    }
}

#[test]
fn delays_clamping_lcm_fallback_and_plays() {
    let make = |delays: &[(u16, u16)], plays: u32| {
        let frames: Vec<_> = delays
            .iter()
            .map(|&(delay_num, delay_den)| FrameSpec {
                x: 0,
                y: 0,
                width: 2,
                height: 2,
                pixels: vec![255; 16],
                dispose: DisposeOp::None,
                blend: BlendOp::Source,
                delay_num,
                delay_den,
            })
            .collect();
        Spec {
            width: 2,
            height: 2,
            sep_default: false,
            frames,
        }
        .encode(plays)
    };

    // den=0 means 100; <= 10 ms clamps to 100 ms; mixed fractions use exact LCM.
    let anim = open(&make(&[(0, 0), (1, 0), (2, 0), (1, 60)], 0)).unwrap();
    let timeline = anim.timeline();
    assert_eq!(timeline.base().per_second(), 300); // lcm(10, 50, 60) = 300
    assert_eq!(timeline.repeat(), Repeat::Forever);
    let spans: Vec<_> = (0..4)
        .map(|i| timeline.span(timeline.cue(i).unwrap()).unwrap())
        .collect();
    assert_eq!(spans, [0..30, 30..60, 60..66, 66..71]);

    // APNG `num_plays` is total plays (1 = once, 3 = thrice), unlike GIF's n + 1.
    assert_eq!(
        open(&make(&[(1, 10)], 1)).unwrap().timeline().repeat(),
        Repeat::Plays(NonZeroU32::MIN)
    );
    assert_eq!(
        open(&make(&[(1, 10)], 3)).unwrap().timeline().repeat(),
        Repeat::Plays(NonZeroU32::new(3).unwrap())
    );

    // Prime denominators whose LCM > 10^9 fall back to 10^9 ticks/s.
    let primes = open(&make(
        &[(2, 101), (2, 103), (2, 107), (2, 109), (2, 113)],
        1,
    ))
    .unwrap();
    assert_eq!(
        primes.timeline().base().per_second(),
        TimeBase::MAX_PER_SECOND
    );

    // 65535 s alongside prime denominators steps down to 10^4 ticks/s.
    let huge = open(&make(
        &[(65535, 1), (2, 101), (2, 103), (2, 107), (2, 109), (2, 113)],
        1,
    ))
    .unwrap();
    assert_eq!(huge.timeline().base().per_second(), 10_000);

    // Zero delays cannot spin: 500 frames last 50 s, first wake at 100 ms.
    let zero = open(&make(&vec![(0, 100); 500], 0)).unwrap();
    let tl = zero.timeline();
    assert_eq!(tl.base().elapsed(tl.period()), Duration::from_secs(50));
    assert_eq!(tl.wake(Duration::ZERO), Some(Duration::from_millis(100)));
}

#[test]
fn memory_and_dimension_bounds_are_enforced_before_pixels() {
    let header_apng = |w: u32, h: u32, frame0_dispose: u8, extra_restore: bool| {
        let mut ihdr = Vec::with_capacity(13);
        ihdr.extend_from_slice(&w.to_be_bytes());
        ihdr.extend_from_slice(&h.to_be_bytes());
        ihdr.extend_from_slice(&[8, 6, 0, 0, 0]);
        let count = if extra_restore { 2_u32 } else { 1_u32 };
        let mut actl = Vec::with_capacity(8);
        actl.extend_from_slice(&count.to_be_bytes());
        actl.extend_from_slice(&0_u32.to_be_bytes());
        let make_fctl = |seq: u32, fw: u32, fh: u32, dispose: u8| {
            let mut d = Vec::with_capacity(26);
            d.extend_from_slice(&seq.to_be_bytes());
            d.extend_from_slice(&fw.to_be_bytes());
            d.extend_from_slice(&fh.to_be_bytes());
            d.extend_from_slice(&0_u32.to_be_bytes());
            d.extend_from_slice(&0_u32.to_be_bytes());
            d.extend_from_slice(&1_u16.to_be_bytes());
            d.extend_from_slice(&10_u16.to_be_bytes());
            d.extend_from_slice(&[dispose, 0]);
            chunk(*b"fcTL", &d)
        };
        let mut bytes = b"\x89PNG\r\n\x1a\n".to_vec();
        bytes.extend_from_slice(&chunk(*b"IHDR", &ihdr));
        bytes.extend_from_slice(&chunk(*b"acTL", &actl));
        bytes.extend_from_slice(&make_fctl(0, w, h, frame0_dispose));
        bytes.extend_from_slice(&chunk(*b"IDAT", &[0]));
        if extra_restore {
            bytes.extend_from_slice(&make_fctl(1, 1, 1, 2)); // Previous on frame 1
            bytes.extend_from_slice(&chunk(*b"fdAT", &[0, 0, 0, 2, 0]));
        }
        bytes.extend_from_slice(&chunk(*b"IEND", &[]));
        bytes
    };

    // 4096 x 4096 RGBA8 is the exact 64 MiB canvas budget.
    let keep = open(&header_apng(4096, 4096, 0, false)).unwrap();
    assert_eq!(keep.natural(), NaturalSize::new(4096, 4096).unwrap());
    // Frame 0 `Previous` normalizes to `Clear`, so it adds no restore buffer.
    let f0_prev = open(&header_apng(4096, 4096, 2, false)).unwrap();
    assert_eq!(f0_prev.natural(), NaturalSize::new(4096, 4096).unwrap());
    // Frame 1 `Previous` needs a restore buffer beyond 64 MiB -> Exhausted.
    assert_eq!(
        open(&header_apng(4096, 4096, 0, true)).unwrap_err(),
        Refusal::Exhausted
    );
    // Axis beyond 16384 -> Dimensions.
    assert_eq!(
        open(&header_apng(16385, 1, 0, false)).unwrap_err(),
        Refusal::Dimensions
    );
    // More frames than Timeline::MAX_FRAMES -> Exhausted.
    let mut many = b"\x89PNG\r\n\x1a\n".to_vec();
    many.extend_from_slice(&chunk(*b"IHDR", &[0, 0, 0, 1, 0, 0, 0, 1, 8, 6, 0, 0, 0]));
    let mut actl = Vec::with_capacity(8);
    actl.extend_from_slice(&(Timeline::MAX_FRAMES + 1).to_be_bytes());
    actl.extend_from_slice(&0_u32.to_be_bytes());
    many.extend_from_slice(&chunk(*b"acTL", &actl));
    many.extend_from_slice(&chunk(*b"IDAT", &[0]));
    many.extend_from_slice(&chunk(*b"IEND", &[]));
    assert_eq!(open(&many).unwrap_err(), Refusal::Exhausted);
}

#[test]
fn corrupt_fdat_payload_and_crc_refuse_as_invalid_without_poisoning_other_frames() {
    let f0 = [10, 20, 30, 255].repeat(4);
    let f1 = [40, 50, 60, 255].repeat(4);
    let bytes = Spec {
        width: 2,
        height: 2,
        sep_default: false,
        frames: vec![
            FrameSpec {
                x: 0,
                y: 0,
                width: 2,
                height: 2,
                pixels: f0.clone(),
                dispose: DisposeOp::None,
                blend: BlendOp::Source,
                delay_num: 1,
                delay_den: 10,
            },
            FrameSpec {
                x: 0,
                y: 0,
                width: 2,
                height: 2,
                pixels: f1,
                dispose: DisposeOp::None,
                blend: BlendOp::Over,
                delay_num: 1,
                delay_den: 10,
            },
        ],
    }
    .encode(0);

    // Find the `fdAT` chunk and corrupt its CRC.
    let fdat_pos = bytes.windows(4).position(|w| w == b"fdAT").unwrap();
    let fdat_len = u32::from_be_bytes(bytes[fdat_pos - 4..fdat_pos].try_into().unwrap()) as usize;
    let mut bad_crc = bytes.clone();
    bad_crc[fdat_pos + 4 + fdat_len] ^= 0xFF;
    let mut anim = open(&bad_crc).unwrap();
    assert_eq!(render(&mut anim, 0), f0);
    let cue1 = anim.timeline().cue(1).unwrap();
    assert_eq!(
        anim.render(cue1, whole(), Cancel::never()).unwrap_err(),
        Refusal::Invalid
    );
    // Seeking back to frame 0 still renders cleanly.
    assert_eq!(render(&mut anim, 0), f0);

    // Corrupt zlib payload inside `fdAT` with a valid CRC.
    let mut bad_zlib = bytes;
    let payload_start = fdat_pos + 4;
    let payload_end = payload_start + fdat_len;
    bad_zlib[payload_start + 4] ^= 0xFF;
    let fixed_crc = crc32(*b"fdAT", &bad_zlib[payload_start..payload_end]);
    bad_zlib[payload_end..payload_end + 4].copy_from_slice(&fixed_crc.to_be_bytes());
    let mut anim = open(&bad_zlib).unwrap();
    assert_eq!(
        anim.render(anim.timeline().cue(1).unwrap(), whole(), Cancel::never())
            .unwrap_err(),
        Refusal::Invalid
    );
    assert_eq!(render(&mut anim, 0), f0);
}

#[test]
fn cues_of_other_frame_counts_refuse() {
    let make = |n: usize| {
        Spec {
            width: 2,
            height: 2,
            sep_default: false,
            frames: vec![
                FrameSpec {
                    x: 0,
                    y: 0,
                    width: 2,
                    height: 2,
                    pixels: vec![255; 16],
                    dispose: DisposeOp::None,
                    blend: BlendOp::Source,
                    delay_num: 1,
                    delay_den: 10,
                };
                n
            ],
        }
        .encode(0)
    };
    let (mut two, three) = (open(&make(2)).unwrap(), open(&make(3)).unwrap());
    let foreign = three.timeline().first();
    assert_eq!(
        two.render(foreign, whole(), Cancel::never()).unwrap_err(),
        Refusal::Page
    );
}
