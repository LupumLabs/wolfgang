#![cfg(feature = "gif")]

use std::{borrow::Cow, num::NonZeroU32, sync::atomic::AtomicBool, time::Duration};

use gif_oracle::{DisposalMethod, Encoder, Frame, Repeat as Loops};
use kalos_display::{
    Animation, Cancel, Extent, Format, Medium, NaturalSize, Refusal, Repeat, Source, TimeBase,
};
use proptest::{prelude::*, sample::Index};

/// One frame as written, with its pixels in stream order. Fewer pixels than
/// the rectangle holds model data that ends early.
#[derive(Clone, Debug)]
struct Layer {
    left: u16,
    top: u16,
    width: u16,
    height: u16,
    pixels: Vec<u8>,
    palette: Option<Vec<u8>>,
    transparent: Option<u8>,
    dispose: DisposalMethod,
    interlaced: bool,
    delay: u16,
}

#[derive(Clone, Debug)]
struct Spec {
    width: u16,
    height: u16,
    global: Vec<u8>,
    layers: Vec<Layer>,
}

fn palette() -> impl Strategy<Value = Vec<u8>> {
    (1..=4_u32).prop_flat_map(|bits| prop::collection::vec(any::<u8>(), 3 * (1 << bits)))
}

fn layer(width: u16, height: u16, global: bool) -> impl Strategy<Value = Layer> {
    let rect = prop_oneof![
        Just((0, 0, width, height)),
        (0..=width, 0..=height, 1..=width + 2, 1..=height + 2),
    ];
    let local = if global {
        prop::option::weighted(0.3, palette()).boxed()
    } else {
        palette().prop_map(Some).boxed()
    };
    let dispose = prop_oneof![
        Just(DisposalMethod::Any),
        Just(DisposalMethod::Keep),
        Just(DisposalMethod::Background),
        Just(DisposalMethod::Previous),
    ];
    let transparent = prop::option::weighted(0.3, 0..18_u8);
    let short = prop::bool::weighted(0.15);
    (
        rect,
        local,
        dispose,
        any::<bool>(),
        0..20_u16,
        transparent,
        short,
    )
        .prop_flat_map(
            |((left, top, w, h), palette, dispose, interlaced, delay, transparent, short)| {
                let area = usize::from(w) * usize::from(h);
                // Some cut short; indices reach just beyond a 16-entry table.
                let len = if short { 0..area } else { area..area + 1 };
                prop::collection::vec(0..18_u8, len).prop_map(move |pixels| Layer {
                    left,
                    top,
                    width: w,
                    height: h,
                    pixels,
                    palette: palette.clone(),
                    transparent,
                    dispose,
                    interlaced,
                    delay,
                })
            },
        )
}

fn spec() -> impl Strategy<Value = Spec> {
    (
        1..=10_u16,
        1..=10_u16,
        prop::option::weighted(0.8, palette()),
    )
        .prop_flat_map(|(width, height, global)| {
            let layers = prop::collection::vec(layer(width, height, global.is_some()), 1..=8);
            (Just(global.unwrap_or_default()), layers).prop_map(move |(global, layers)| Spec {
                width,
                height,
                global,
                layers,
            })
        })
}

impl Spec {
    fn encode(&self, loops: Option<Loops>) -> Vec<u8> {
        let mut out = Vec::new();
        let mut encoder = Encoder::new(&mut out, self.width, self.height, &self.global).unwrap();
        if let Some(loops) = loops {
            encoder.set_repeat(loops).unwrap();
        }
        for layer in &self.layers {
            let mut frame = Frame {
                left: layer.left,
                top: layer.top,
                width: layer.width,
                height: layer.height,
                buffer: Cow::Borrowed(&layer.pixels),
                palette: layer.palette.clone(),
                transparent: layer.transparent,
                dispose: layer.dispose,
                interlaced: layer.interlaced,
                delay: layer.delay,
                ..Frame::default()
            };
            frame.make_lzw_pre_encoded();
            encoder.write_lzw_pre_encoded_frame(&frame).unwrap();
        }
        drop(encoder);
        out
    }

    /// The canvas grows to cover the first frame, as in Chromium.
    fn canvas(&self) -> (usize, usize) {
        let first = &self.layers[0];
        (
            usize::from(self.width).max(usize::from(first.left) + usize::from(first.width)),
            usize::from(self.height).max(usize::from(first.top) + usize::from(first.height)),
        )
    }

    /// Plays every frame from the first on a whole-canvas model.
    fn composites(&self) -> Vec<Vec<u8>> {
        let (width, height) = self.canvas();
        let mut canvas = vec![0_u8; 4 * width * height];
        let mut saved = canvas.clone();
        let mut shown = Vec::new();
        for (at, layer) in self.layers.iter().enumerate() {
            if let Some(before) = at.checked_sub(1).map(|before| &self.layers[before]) {
                match before.dispose {
                    DisposalMethod::Background => {
                        for (x, y) in rect(before, width, height) {
                            canvas[4 * (y * width + x)..][..4].fill(0);
                        }
                    }
                    DisposalMethod::Previous => canvas.clone_from(&saved),
                    _ => {}
                }
            }
            if layer.dispose == DisposalMethod::Previous {
                saved.clone_from(&canvas);
            }
            let table = padded(layer.palette.as_deref().unwrap_or(&self.global));
            let rows = row_order(usize::from(layer.height), layer.interlaced);
            let w = usize::from(layer.width);
            let copies = at == 0 && layer.interlaced && layer.transparent.is_none();
            for (p, &value) in layer.pixels.iter().enumerate() {
                let (pass, row) = rows[p / w];
                let (x, y) = (
                    usize::from(layer.left) + p % w,
                    usize::from(layer.top) + row,
                );
                if x < width && y < height && layer.transparent != Some(value) {
                    let color = &table[3 * usize::from(value)..][..3];
                    canvas[4 * (y * width + x)..][..4]
                        .copy_from_slice(&[color[0], color[1], color[2], 255]);
                }
                // A completed early row of the first frame stands in for the
                // rows below it that later passes fill.
                if copies && p % w == w - 1 && pass < 3 && y < height {
                    let reach = [7, 3, 1][pass];
                    let last =
                        (row + reach).min(usize::from(layer.height) - 1) + usize::from(layer.top);
                    for below in y + 1..=last.min(height - 1) {
                        for x in usize::from(layer.left)..(usize::from(layer.left) + w).min(width) {
                            let pixel: [u8; 4] =
                                canvas[4 * (y * width + x)..][..4].try_into().unwrap();
                            canvas[4 * (below * width + x)..][..4].copy_from_slice(&pixel);
                        }
                    }
                }
            }
            shown.push(canvas.clone());
        }
        shown
    }
}

fn rect(layer: &Layer, width: usize, height: usize) -> impl Iterator<Item = (usize, usize)> {
    let (left, top) = (usize::from(layer.left), usize::from(layer.top));
    let (right, bottom) = (
        (left + usize::from(layer.width)).min(width),
        (top + usize::from(layer.height)).min(height),
    );
    (top.min(bottom)..bottom).flat_map(move |y| (left.min(right)..right).map(move |x| (x, y)))
}

/// Chromium's palette has 256 entries; those the table lacks are black.
fn padded(table: &[u8]) -> Vec<u8> {
    let mut padded = table.to_vec();
    padded.resize(3 * 256, 0);
    padded
}

/// Stream rows as `(pass, row)`.
fn row_order(height: usize, interlaced: bool) -> Vec<(usize, usize)> {
    if !interlaced {
        return (0..height).map(|row| (3, row)).collect();
    }
    [(0, 8), (4, 8), (2, 4), (1, 2)]
        .into_iter()
        .enumerate()
        .flat_map(|(pass, (start, step))| (start..height).step_by(step).map(move |row| (pass, row)))
        .collect()
}

fn open(bytes: &[u8]) -> Result<Animation, Refusal> {
    Animation::open(Source::admit(bytes)?)
}

fn whole() -> Extent {
    Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Seeking in any order shows exactly what playing from the first frame
    /// shows, including after a cancelled render.
    #[test]
    fn any_seek_order_equals_playing_from_the_start(
        spec in spec(),
        targets in prop::collection::vec(any::<Index>(), 1..16),
        cancel_at in any::<Index>(),
    ) {
        let bytes = spec.encode(None);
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
        let bytes = spec.encode(Some(Loops::Infinite));
        let mut animation = open(&bytes).unwrap();
        let natural = animation.natural();
        let canvas = spec.canvas();
        prop_assert_eq!((natural.width() as usize, natural.height() as usize), canvas);
        let bound = Extent::new(width, height).unwrap();
        let last = animation.timeline().cue(animation.timeline().frames() - 1).unwrap();
        let raster = animation.render(last, bound, Cancel::never()).unwrap();
        prop_assert_eq!(raster.extent(), bound.fit(natural));
        prop_assert_eq!(animation.timeline().repeat(), Repeat::Forever);
    }
}

fn spec_of(layers: Vec<Layer>) -> Spec {
    Spec {
        width: 4,
        height: 2,
        global: vec![255, 0, 0, 0, 0, 255],
        layers,
    }
}

fn solid(value: u8, delay: u16, dispose: DisposalMethod) -> Layer {
    Layer {
        left: 0,
        top: 0,
        width: 4,
        height: 2,
        pixels: vec![value; 8],
        palette: None,
        transparent: None,
        dispose,
        interlaced: false,
        delay,
    }
}

#[test]
fn gif_is_an_animated_medium() {
    let bytes = spec_of(vec![solid(0, 0, DisposalMethod::Keep)]).encode(None);
    let source = Source::admit(&bytes).unwrap();
    assert_eq!(source.format(), Format::Gif);
    assert_eq!(source.format().name(), "gif");
    assert_eq!(source.format().medium(), Medium::Animated);
    assert_eq!(Format::sniff(b"GIF87a"), Some(Format::Gif));
    assert_eq!(Format::sniff(b"GIF88a"), None);
    assert_eq!(open(b"%PDF-1.7").unwrap_err(), Refusal::Unsupported);
}

#[test]
fn delays_follow_browsers_and_loops_count_plays() {
    let layers = [0, 1, 2, 7]
        .map(|delay| solid(0, delay, DisposalMethod::Keep))
        .to_vec();
    let spec = spec_of(layers);
    let animation = open(&spec.encode(None)).unwrap();
    let timeline = animation.timeline();
    assert_eq!(timeline.base(), TimeBase::CENTISECONDS);
    let spans: Vec<_> = (0..4)
        .map(|index| timeline.span(timeline.cue(index).unwrap()).unwrap())
        .collect();
    assert_eq!(spans, [0..10, 10..20, 20..22, 22..29]);
    assert_eq!(timeline.repeat(), Repeat::Plays(NonZeroU32::MIN));
    // The encoder writes no extension for zero repetitions, and a count of
    // zero for ever.
    let once = open(&spec.encode(Some(Loops::Finite(0)))).unwrap();
    assert_eq!(once.timeline().repeat(), Repeat::Plays(NonZeroU32::MIN));
    let forever = open(&spec.encode(Some(Loops::Infinite))).unwrap();
    assert_eq!(forever.timeline().repeat(), Repeat::Forever);
    let thrice = open(&spec.encode(Some(Loops::Finite(2)))).unwrap();
    assert_eq!(
        thrice.timeline().repeat(),
        Repeat::Plays(NonZeroU32::new(3).unwrap())
    );
}

/// Three thousand frames of zero delay last five minutes, as in browsers.
#[test]
fn zero_delays_cannot_spin() {
    let spec = spec_of(vec![solid(1, 0, DisposalMethod::Keep); 3000]);
    let animation = open(&spec.encode(None)).unwrap();
    let timeline = animation.timeline();
    assert_eq!(timeline.frames(), 3000);
    assert_eq!(
        timeline.base().elapsed(timeline.period()),
        Duration::from_secs(300)
    );
    assert_eq!(
        timeline.wake(Duration::ZERO),
        Some(Duration::from_millis(100))
    );
}

#[test]
fn memory_is_bounded_before_pixels() {
    // 4096 x 4096 RGBA8 is the 64 MiB budget exactly; a restoring frame
    // needs more.
    let header = |dispose: u8| {
        let mut bytes = b"GIF89a\0\x10\0\x10\x80\0\0".to_vec();
        bytes.extend_from_slice(&[0; 6]);
        bytes.extend_from_slice(&[0x21, 0xF9, 4, dispose << 2, 0, 0, 0, 0]);
        bytes.extend_from_slice(&[0x2C, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0x4C, 0x01, 0, 0x3B]);
        bytes
    };
    let keep = open(&header(1)).unwrap();
    assert_eq!(keep.natural(), NaturalSize::new(4096, 4096).unwrap());
    assert_eq!(open(&header(3)).unwrap_err(), Refusal::Exhausted);
    // A frame count beyond the timeline's cap.
    let mut many = b"GIF89a\x01\0\x01\0\x80\0\0\0\0\0\0\0\0".to_vec();
    for _ in 0..=kalos_display::Timeline::MAX_FRAMES {
        many.extend_from_slice(&[0x2C, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0x4C, 0x01, 0]);
    }
    assert_eq!(open(&many).unwrap_err(), Refusal::Exhausted);
}

#[test]
fn cues_of_other_timelines_refuse() {
    let two = spec_of(vec![solid(0, 5, DisposalMethod::Keep); 2]).encode(None);
    let three = spec_of(vec![solid(0, 5, DisposalMethod::Keep); 3]).encode(None);
    let (mut two, three) = (open(&two).unwrap(), open(&three).unwrap());
    let foreign = three.timeline().first();
    let refused = two.render(foreign, whole(), Cancel::never());
    assert_eq!(refused.unwrap_err(), Refusal::Page);
}
