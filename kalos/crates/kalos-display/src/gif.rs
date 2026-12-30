//! `GIF87a` and `GIF89a`: structure walk, LZW, and frame painting.
//!
//! Total on arbitrary bytes: every read is bounds-checked, every loop consumes
//! input or produces output, and nothing is allocated in proportion to the
//! image until the walk has bounded it. The walk keeps the frames a stream
//! completes and stops quietly at a truncation or an unknown block, as
//! browsers do; it refuses only a stream with no usable frame.

use std::ops::Range;

use crate::{
    NaturalSize, Refusal,
    animation::{Dirty, Disposal, Rect},
};

/// Values 0 and 1 keep, 2 clears, 3 restores; browsers read 4 as 3 and
/// the undefined 5 to 7 as keep.
const fn disposal_from_field(packed: u8) -> Disposal {
    match (packed >> 2) & 0b111 {
        2 => Disposal::Clear,
        3 | 4 => Disposal::Restore,
        _ => Disposal::Keep,
    }
}

/// One image with the graphic control that preceded it.
#[derive(Clone, Debug)]
pub struct Layer {
    pub rect: Rect,
    pub interlaced: bool,
    /// RGB triples in the source: the local table, else the global one.
    pub palette: Range<usize>,
    pub min_code: u8,
    /// The image's data sub-blocks, length bytes included, excluding the
    /// terminator; a truncated chain runs to the end of the source.
    pub data: Range<usize>,
    pub disposal: Disposal,
    pub transparent: Option<u8>,
    /// Declared delay in hundredths of a second.
    pub delay: u16,
}

impl Layer {
    /// Leading values of the stream that can reach `screen`: decoding stops
    /// after the last pixel inside it, since later ones are never shown.
    pub fn visible(&self, screen: NaturalSize) -> u64 {
        let rect = self.rect;
        let rows = screen.height().saturating_sub(rect.top).min(rect.height);
        let columns = screen.width().saturating_sub(rect.left).min(rect.width);
        if rows == 0 || columns == 0 {
            return 0;
        }
        let last = if self.interlaced {
            Rows::last_position(rect.height, rows)
        } else {
            rows - 1
        };
        u64::from(last) * u64::from(rect.width) + u64::from(columns)
    }
}

/// A GIF's structure, as ranges into its source.
#[derive(Debug)]
pub struct Index {
    pub screen: NaturalSize,
    pub layers: Vec<Layer>,
    /// Netscape loop count: `None` when absent, `Some(0)` for ever.
    pub loops: Option<u16>,
}

/// Graphic control for the next image only.
#[derive(Clone, Copy)]
struct Control {
    disposal: Disposal,
    transparent: Option<u8>,
    delay: u16,
}

impl Control {
    const NONE: Self = Self {
        disposal: Disposal::Keep,
        transparent: None,
        delay: 0,
    };
}

/// Walks the structure without decoding pixels. Work is linear in the input.
///
/// Where engines differ this follows Chromium: the canvas grows to cover
/// the first frame; a graphic control must be one block of four bytes, and
/// the stream ends at one that is not; the last well-formed loop count wins;
/// a minimum code size beyond 8 ends the stream before its frame.
///
/// # Errors
/// Refuses a stream without the signature, screen descriptor, or a complete
/// global colour table as `Invalid`, an empty canvas as `Invalid`, a canvas
/// beyond `NaturalSize::MAX_PIXELS` as `Dimensions`, a stream with no frame
/// as `Invalid`, and more than `max_layers` frames as `Exhausted`.
pub fn index(bytes: &[u8], max_layers: usize) -> Result<Index, Refusal> {
    let (b"GIF87a" | b"GIF89a") = bytes.first_chunk::<6>().ok_or(Refusal::Invalid)? else {
        return Err(Refusal::Invalid);
    };
    let &[w0, w1, h0, h1, packed, _background, _aspect] =
        bytes.get(6..13).ok_or(Refusal::Invalid)?
    else {
        return Err(Refusal::Invalid);
    };
    let mut walk = Walk { bytes, at: 13 };
    let global = walk.table(packed).ok_or(Refusal::Invalid)?;
    let mut layers: Vec<Layer> = Vec::new();
    let mut loops = None;
    let mut control = Control::NONE;
    // Each arm consumes at least one byte or ends the walk.
    'walk: while let Some(introducer) = walk.byte() {
        match introducer {
            0x21 => {
                let Some(label) = walk.byte() else { break };
                let (mut netscape, mut pending) = (false, None);
                for at in 0.. {
                    let data = match walk.block() {
                        Block::Data(data) => data,
                        Block::End => break,
                        Block::Truncated => break 'walk,
                    };
                    match (label, at, data) {
                        (0xF9, 0, &[packed, lo, hi, index]) => {
                            pending = Some(Control::parse(packed, [lo, hi], index));
                        }
                        (0xF9, ..) => break 'walk,
                        (0xFF, 0, _) => netscape = matches!(data, b"NETSCAPE2.0" | b"ANIMEXTS1.0"),
                        // Only the sub-block after the identifier, as Chromium.
                        (0xFF, 1, &[1, lo, hi]) if netscape => {
                            loops = Some(u16::from_le_bytes([lo, hi]));
                        }
                        _ => {}
                    }
                }
                if label == 0xF9 {
                    let Some(pending) = pending else { break };
                    control = pending;
                }
            }
            0x2C => {
                let Some((layer, complete)) = walk.layer(global.clone(), control) else {
                    break;
                };
                if layer.min_code > Lzw::MAX_CODE {
                    break;
                }
                control = Control::NONE;
                if layers.len() == max_layers {
                    return Err(Refusal::Exhausted);
                }
                layers.push(layer);
                if !complete {
                    break;
                }
            }
            // The trailer, or a block no decoder knows: stop as browsers do.
            _ => break,
        }
    }
    let first = layers.first().ok_or(Refusal::Invalid)?.rect;
    let width = u32::from(u16::from_le_bytes([w0, w1])).max(first.left + first.width);
    let height = u32::from(u16::from_le_bytes([h0, h1])).max(first.top + first.height);
    if width == 0 || height == 0 {
        return Err(Refusal::Invalid);
    }
    Ok(Index {
        screen: NaturalSize::new(width, height)?,
        layers,
        loops,
    })
}

impl Control {
    const fn parse(packed: u8, delay: [u8; 2], index: u8) -> Self {
        Self {
            disposal: disposal_from_field(packed),
            transparent: if packed & 1 == 1 { Some(index) } else { None },
            delay: u16::from_le_bytes(delay),
        }
    }
}

struct Walk<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Walk<'a> {
    fn byte(&mut self) -> Option<u8> {
        let byte = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(byte)
    }

    fn take(&mut self, len: usize) -> Option<Range<usize>> {
        let end = self
            .at
            .checked_add(len)
            .filter(|&end| end <= self.bytes.len())?;
        let range = self.at..end;
        self.at = end;
        Some(range)
    }

    /// A colour table if `packed` declares one: `Some(empty)` if not, `None`
    /// if the input ends inside it.
    fn table(&mut self, packed: u8) -> Option<Range<usize>> {
        if packed & 0x80 == 0 {
            return Some(self.at..self.at);
        }
        self.take(3 << ((packed & 0b111) + 1))
    }

    /// The next data sub-block, with the terminator consumed at its end.
    fn block(&mut self) -> Block<'a> {
        let Some(len) = self.byte() else {
            return Block::Truncated;
        };
        if len == 0 {
            return Block::End;
        }
        if let Some(range) = self.take(usize::from(len)) {
            Block::Data(&self.bytes[range])
        } else {
            self.at = self.bytes.len();
            Block::Truncated
        }
    }

    /// An image descriptor through its data, and whether its chain ended
    /// with a terminator; `None` if the input ends before the data begins.
    /// Data cut short runs to the end of the input.
    fn layer(&mut self, global: Range<usize>, control: Control) -> Option<(Layer, bool)> {
        let descriptor = self.take(9)?;
        let &[l0, l1, t0, t1, w0, w1, h0, h1, packed] = &self.bytes[descriptor] else {
            return None;
        };
        let local = self.table(packed)?;
        let min_code = self.byte()?;
        let start = self.at;
        let complete = loop {
            match self.block() {
                Block::Data(_) => {}
                Block::End => break true,
                Block::Truncated => break false,
            }
        };
        let end = if complete { self.at - 1 } else { self.at };
        let word = |lo, hi| u32::from(u16::from_le_bytes([lo, hi]));
        let layer = Layer {
            rect: Rect {
                left: word(l0, l1),
                top: word(t0, t1),
                width: word(w0, w1),
                height: word(h0, h1),
            },
            interlaced: packed & 0x40 != 0,
            palette: if local.is_empty() { global } else { local },
            min_code,
            data: start..end,
            disposal: control.disposal,
            transparent: control.transparent,
            delay: control.delay,
        };
        Some((layer, complete))
    }
}

enum Block<'a> {
    Data(&'a [u8]),
    End,
    Truncated,
}

/// LZW tables, reused across frames: 28 KiB (`u8` pixel indices fit L1).
pub struct Lzw {
    prefix: [u16; Self::CODES],
    first: [u8; Self::CODES],
    suffix: [u8; Self::CODES],
    length: [u16; Self::CODES],
    string: [u8; Self::CODES],
}

impl Lzw {
    const CODES: usize = 1 << 12;
    /// The largest minimum code size: literals then fit a 256-entry palette.
    pub const MAX_CODE: u8 = 8;
    /// Codes between polls: clear codes emit nothing, so output alone cannot
    /// pace cancellation.
    pub const POLL_CODES: u32 = 1 << 12;

    pub fn new() -> Box<Self> {
        Box::new(Self {
            prefix: [0; Self::CODES],
            first: [0; Self::CODES],
            suffix: [0; Self::CODES],
            length: [0; Self::CODES],
            string: [0; Self::CODES],
        })
    }

    /// Decodes `data`, a sub-block chain, emitting at most `pixels` values in
    /// order, each below `1 << min_code`. Stops at the end code, the end of
    /// data, or a code beyond the next free one, keeping what came before, as
    /// Chromium does; returns the values emitted. `poll` runs every
    /// `POLL_CODES` codes, whether or not they emit anything.
    ///
    /// # Errors
    /// Only what `emit` returns.
    pub fn decode(
        &mut self,
        data: &[u8],
        min_code: u8,
        pixels: u64,
        mut emit: impl FnMut(Span<'_>) -> Result<(), Refusal>,
        mut poll: impl FnMut() -> Result<(), Refusal>,
    ) -> Result<u64, Refusal> {
        // Size 0 leaves no room for the end code at its initial width; its
        // reading differs between engines, so it draws nothing.
        if !(1..=Self::MAX_CODE).contains(&min_code) || pixels == 0 {
            return Ok(0);
        }
        let clear = 1_u16 << min_code;
        let end = clear + 1;
        for code in 0..clear {
            let at = usize::from(code);
            let byte = code.to_le_bytes()[0];
            (self.first[at], self.suffix[at], self.length[at]) = (byte, byte, 1);
        }
        let mut bits = Bits::new(data);
        let mut width = min_code + 1;
        let mut next = clear + 2;
        let mut previous: Option<u16> = None;
        let mut emitted = 0_u64;
        let mut codes = 0_u32;
        while let Some(code) = bits.read(width) {
            codes = codes.wrapping_add(1);
            if codes.is_multiple_of(Self::POLL_CODES) {
                poll()?;
            }
            if code == clear {
                (width, next, previous) = (min_code + 1, clear + 2, None);
                continue;
            }
            if code == end {
                break;
            }
            match previous {
                None if code < clear => {}
                Some(previous) if code < next => {
                    let first = self.first[usize::from(code)];
                    self.add(&mut next, previous, first);
                }
                // KwKwK: the code being defined is the previous string plus its own first value.
                Some(previous) if code == next && usize::from(next) < Self::CODES => {
                    let first = self.first[usize::from(previous)];
                    self.add(&mut next, previous, first);
                }
                _ => break,
            }
            // After every code, as Chromium and giflib do: size 1 starts with
            // its next code at the limit and widens after the first literal.
            if next >= 1 << width && width < 12 {
                width += 1;
            }
            previous = Some(code);
            let length = self.length[usize::from(code)];
            // At most `length`, so it fits.
            let wanted = u16::try_from((pixels - emitted).min(u64::from(length))).unwrap_or(length);
            let built = if length == 1 {
                self.string[0] = self.suffix[usize::from(code)];
                true
            } else {
                false
            };
            emit(Span {
                code,
                length,
                wanted: usize::from(wanted),
                prefix: &self.prefix,
                suffix: &self.suffix,
                string: &mut self.string,
                built,
            })?;
            emitted += u64::from(wanted);
            if emitted == pixels {
                break;
            }
        }
        Ok(emitted)
    }

    /// Defines `next` as `previous` followed by `value`, while the table has
    /// room; a full table defers to the next clear code.
    fn add(&mut self, next: &mut u16, previous: u16, value: u8) {
        let at = usize::from(*next);
        if at == Self::CODES {
            return;
        }
        let from = usize::from(previous);
        self.prefix[at] = previous;
        self.first[at] = self.first[from];
        self.suffix[at] = value;
        self.length[at] = self.length[from] + 1;
        *next += 1;
    }
}

/// Decoded values, produced only when asked for.
pub trait Values {
    fn count(&self) -> usize;
    fn values(&mut self) -> &[u8];
}

impl Values for &[u8] {
    fn count(&self) -> usize {
        self.len()
    }

    fn values(&mut self) -> &[u8] {
        self
    }
}

/// The leading values of one decoded string, built at most once and only if
/// some of them reach the canvas, so values beside it cost their code alone.
pub struct Span<'t> {
    code: u16,
    length: u16,
    wanted: usize,
    prefix: &'t [u16; Lzw::CODES],
    suffix: &'t [u8; Lzw::CODES],
    string: &'t mut [u8; Lzw::CODES],
    built: bool,
}

impl Values for Span<'_> {
    fn count(&self) -> usize {
        self.wanted
    }

    fn values(&mut self) -> &[u8] {
        if !self.built {
            let mut walk = self.code;
            for slot in self.string[..usize::from(self.length)].iter_mut().rev() {
                *slot = self.suffix[usize::from(walk)];
                walk = self.prefix[usize::from(walk)];
            }
            self.built = true;
        }
        &self.string[..self.wanted]
    }
}

/// Least-significant-bit-first codes across a sub-block chain.
struct Bits<'a> {
    chain: &'a [u8],
    at: usize,
    /// Bytes left in the current sub-block.
    left: usize,
    held: u32,
    count: u8,
}

impl<'a> Bits<'a> {
    const fn new(chain: &'a [u8]) -> Self {
        Self {
            chain,
            at: 0,
            left: 0,
            held: 0,
            count: 0,
        }
    }

    fn byte(&mut self) -> Option<u8> {
        while self.left == 0 {
            let len = *self.chain.get(self.at)?;
            self.at += 1;
            self.left = usize::from(len);
        }
        let byte = *self.chain.get(self.at)?;
        self.at += 1;
        self.left -= 1;
        Some(byte)
    }

    /// `width` is at most 12, so at most 19 bits are held.
    fn read(&mut self, width: u8) -> Option<u16> {
        while self.count < width {
            self.held |= u32::from(self.byte()?) << self.count;
            self.count += 8;
        }
        let code = self.held & ((1 << width) - 1);
        self.held >>= width;
        self.count -= width;
        u16::try_from(code).ok()
    }
}

/// Paints decoded values of one layer onto a straight-alpha RGBA8 canvas.
pub struct Paint<'c> {
    canvas: &'c mut [u8],
    dirty: &'c mut Dirty,
    screen: NaturalSize,
    rect: Rect,
    /// Pre-expanded 256-entry opaque RGBA8 palette; out-of-palette entries are
    /// opaque black (`[0, 0, 0, 255]`).
    rgba: [[u8; 4]; 256],
    transparent: Option<u8>,
    /// Copy each early interlaced row down over rows later passes fill.
    replicate: bool,
    rows: Rows,
    column: u32,
    /// Opaque pixels written within the canvas, copies excluded.
    pub covered: u64,
}

impl<'c> Paint<'c> {
    /// `first` marks the first frame, whose interlaced rows Chromium copies
    /// down while it has no transparent index; the copies show only where its
    /// data ends early, since later passes overwrite them. Every span painted
    /// or copied is marked in `dirty`.
    pub fn new(
        canvas: &'c mut [u8],
        dirty: &'c mut Dirty,
        screen: NaturalSize,
        layer: &Layer,
        palette: &[u8],
        first: bool,
    ) -> Self {
        let mut rgba = [[0, 0, 0, 255]; 256];
        let entries = (palette.len() / 3).min(256);
        for (idx, dst) in rgba.iter_mut().take(entries).enumerate() {
            let off = idx * 3;
            *dst = [palette[off], palette[off + 1], palette[off + 2], 255];
        }
        Self {
            canvas,
            dirty,
            screen,
            rect: layer.rect,
            rgba,
            transparent: layer.transparent,
            replicate: first && layer.interlaced && layer.transparent.is_none(),
            rows: Rows::new(layer.rect.height, layer.interlaced),
            column: 0,
            covered: 0,
        }
    }

    /// Paints `values` in raster order; `row` is polled after each completed
    /// row. The transparent index leaves the canvas as it was; any other value
    /// is opaque, and one beyond the palette, or with none, is black. Values
    /// beside the canvas are skipped without being built.
    ///
    /// # Errors
    /// Only what `row` returns.
    pub fn run(
        &mut self,
        mut values: impl Values,
        mut row: impl FnMut() -> Result<(), Refusal>,
    ) -> Result<(), Refusal> {
        let (width, height) = (self.screen.width(), self.screen.height());
        let columns = width.saturating_sub(self.rect.left).min(self.rect.width);
        let count = values.count();
        let mut offset = 0;
        // Each pass consumes at least one value, as the width is nonzero.
        while offset < count {
            let rest = self.rect.width - self.column;
            let take = u32::try_from(count - offset).map_or(rest, |left| left.min(rest));
            let y = self.rect.top + self.rows.y;
            let (from, to) = (self.column, (self.column + take).min(columns));
            if y < height && from < to {
                self.dirty
                    .mark(y, self.rect.left + from, self.rect.left + to);
                let skip = offset + (from - self.column) as usize;
                let span_len = (to - from) as usize;
                let shown = &values.values()[skip..skip + span_len];
                let start = (y as usize * width as usize + (self.rect.left + from) as usize) * 4;
                let dst_span = &mut self.canvas[start..start + span_len * 4];
                if let Some(transparent) = self.transparent {
                    for (idx, &value) in shown.iter().enumerate() {
                        if value != transparent {
                            let at = idx * 4;
                            dst_span[at..at + 4].copy_from_slice(&self.rgba[usize::from(value)]);
                            self.covered += 1;
                        }
                    }
                } else {
                    for (idx, &value) in shown.iter().enumerate() {
                        let at = idx * 4;
                        dst_span[at..at + 4].copy_from_slice(&self.rgba[usize::from(value)]);
                    }
                    self.covered += u64::try_from(span_len).unwrap_or(u64::MAX);
                }
            }
            offset += take as usize;
            self.column += take;
            if self.column == self.rect.width {
                self.column = 0;
                if self.replicate {
                    self.copy_down();
                }
                self.rows.advance();
                row()?;
            }
        }
        Ok(())
    }

    /// Copies the row just painted over the next 7, 3, or 1 rows of the
    /// first three passes, within the frame and the canvas.
    fn copy_down(&mut self) {
        let Some(reach) = [7, 3, 1].get(self.rows.pass).copied() else {
            return;
        };
        let rect = self.rect.clip(self.screen);
        let y = self.rect.top + self.rows.y;
        if y >= self.screen.height() || rect.width == 0 {
            return;
        }
        let stride = 4 * self.screen.width() as usize;
        let start = y as usize * stride + 4 * rect.left as usize;
        let source = start..start + 4 * rect.width as usize;
        let last = (self.rows.y + reach).min(self.rect.height - 1) + self.rect.top;
        for below in y + 1..=last.min(self.screen.height() - 1) {
            self.canvas
                .copy_within(source.clone(), source.start + (below - y) as usize * stride);
            self.dirty.mark(below, rect.left, rect.left + rect.width);
        }
    }
}

/// Source row order: sequential, or the four interlaced passes.
struct Rows {
    height: u32,
    interlaced: bool,
    pass: usize,
    y: u32,
}

impl Rows {
    const STARTS: [u32; 4] = [0, 4, 2, 1];
    const STEPS: [u32; 4] = [8, 8, 4, 2];

    const fn new(height: u32, interlaced: bool) -> Self {
        Self {
            height,
            interlaced,
            pass: 0,
            y: 0,
        }
    }

    /// The stream position of the last of the top `rows` rows of an
    /// interlaced image `height` tall; `rows` is at least 1.
    const fn last_position(height: u32, rows: u32) -> u32 {
        const fn count(start: u32, step: u32, limit: u32) -> u32 {
            if limit > start {
                (limit - start).div_ceil(step)
            } else {
                0
            }
        }
        let (mut before, mut last, mut pass) = (0, 0, 0);
        while pass < 4 {
            let within = count(Self::STARTS[pass], Self::STEPS[pass], rows);
            if within > 0 {
                last = before + within - 1;
            }
            before += count(Self::STARTS[pass], Self::STEPS[pass], height);
            pass += 1;
        }
        last
    }

    const fn advance(&mut self) {
        if !self.interlaced {
            self.y += 1;
            return;
        }
        self.y += Self::STEPS[self.pass];
        while self.y >= self.height && self.pass < 3 {
            self.pass += 1;
            self.y = Self::STARTS[self.pass];
        }
    }
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;

    use gif_oracle::{DisposalMethod, Encoder, Frame};
    use proptest::prelude::*;

    use super::*;

    /// Codes packed least-significant bit first into one sub-block chain.
    fn chain(codes: &[(u16, u8)]) -> Vec<u8> {
        let (mut packed, mut held, mut count) = (Vec::new(), 0_u32, 0);
        for &(code, width) in codes {
            held |= u32::from(code) << count;
            count += width;
            while count >= 8 {
                packed.push(held.to_le_bytes()[0]);
                (held, count) = (held >> 8, count - 8);
            }
        }
        if count > 0 {
            packed.push(held.to_le_bytes()[0]);
        }
        let mut out = Vec::new();
        for block in packed.chunks(255) {
            out.push(u8::try_from(block.len()).unwrap());
            out.extend_from_slice(block);
        }
        out
    }

    fn decoded(data: &[u8], min_code: u8, pixels: u64) -> Vec<u8> {
        let mut out = Vec::new();
        let emitted = Lzw::new()
            .decode(
                data,
                min_code,
                pixels,
                |mut span| {
                    out.extend_from_slice(span.values());
                    Ok(())
                },
                || Ok(()),
            )
            .unwrap();
        assert_eq!(emitted, out.len() as u64);
        out
    }

    /// The weezl-encoded data of one frame, as the GIF carries it.
    fn encoded(pixels: &[u8]) -> (u8, Vec<u8>) {
        let mut frame = Frame {
            width: u16::try_from(pixels.len()).unwrap(),
            height: 1,
            buffer: Cow::Borrowed(pixels),
            ..Frame::default()
        };
        frame.make_lzw_pre_encoded();
        let (&min_code, data) = frame.buffer.split_first().unwrap();
        let mut out = Vec::new();
        for block in data.chunks(255) {
            out.push(u8::try_from(block.len()).unwrap());
            out.extend_from_slice(block);
        }
        (min_code, out)
    }

    proptest! {
        /// Whatever the encoder writes, we read back.
        #[test]
        fn decodes_what_weezl_encodes(pixels in prop::collection::vec(any::<u8>(), 1..2000), runs in any::<bool>()) {
            let pixels: Vec<u8> = if runs { pixels.iter().map(|p| p % 3).collect() } else { pixels };
            let (min_code, data) = encoded(&pixels);
            let values = decoded(&data, min_code, pixels.len() as u64);
            prop_assert_eq!(&values, &pixels);
            // Fewer pixels wanted: a prefix, never more.
            let half = pixels.len() as u64 / 2;
            prop_assert_eq!(decoded(&data, min_code, half).len() as u64, half);
        }

        #[test]
        fn walk_and_decode_are_total(bytes in prop::collection::vec(any::<u8>(), 0..512), min_code in any::<u8>()) {
            let mut gif = b"GIF89a\x04\0\x04\0\x80\0\0".to_vec();
            gif.extend_from_slice(&[0; 6]);
            gif.extend_from_slice(&bytes);
            if let Ok(index) = index(&gif, 8) {
                prop_assert!(!index.layers.is_empty() && index.layers.len() <= 8);
                for layer in &index.layers {
                    prop_assert!(layer.data.end <= gif.len() && layer.palette.end <= gif.len());
                }
            }
            let _ = decoded(&bytes, min_code, 4096);
        }
    }

    #[test]
    fn kwkwk_and_a_full_table_without_clear() {
        // min code 2: clear 4, end 5, first free 6.
        let mut codes = vec![(4, 3), (1, 3), (6, 3)];
        // `1, 1 1`: then define codes until the table is full, never clearing.
        let mut width = 3;
        let mut next = 7_u16;
        while next < 4096 {
            codes.push((1, width));
            next += 1;
            if next == 1 << width && width < 12 {
                width += 1;
            }
        }
        // Deferred clear: decoding continues at width 12, adding nothing.
        codes.extend([(0, 12), (6, 12), (5, 12)]);
        let values = decoded(&chain(&codes), 2, u64::MAX);
        assert_eq!(&values[..3], &[1, 1, 1]);
        assert_eq!(&values[values.len() - 3..], &[0, 1, 1]);
        assert_eq!(values.len(), 3 + (4096 - 7) + 3);
    }

    /// A stream of clear codes emits nothing and is still polled.
    #[test]
    fn clear_codes_are_polled() {
        let codes = vec![(2, 2); 100_000];
        let mut polls = 0;
        let emitted = Lzw::new()
            .decode(
                &chain(&codes),
                1,
                64,
                |_| Ok(()),
                || {
                    polls += 1;
                    Ok(())
                },
            )
            .unwrap();
        assert_eq!((emitted, polls), (0, 100_000 / Lzw::POLL_CODES));
        let refused = Lzw::new().decode(
            &chain(&codes),
            1,
            64,
            |_| Ok(()),
            || Err(Refusal::Cancelled),
        );
        assert_eq!(refused, Err(Refusal::Cancelled));
    }

    /// Size 1 widens after its first literal, as Chromium and giflib do.
    #[test]
    fn code_size_one_widens_after_the_first_literal() {
        let codes = [(2, 2), (1, 2), (1, 3), (4, 3), (3, 3)];
        assert_eq!(decoded(&chain(&codes), 1, 64), [1, 1, 1, 1]);
    }

    #[test]
    fn an_impossible_code_keeps_what_came_before() {
        // A code beyond the next free one, then data after it.
        let values = decoded(&chain(&[(4, 3), (2, 3), (7, 3), (1, 3)]), 2, 16);
        assert_eq!(values, [2]);
        // A non-literal first code after a clear.
        assert_eq!(decoded(&chain(&[(4, 3), (6, 3)]), 2, 16), [] as [u8; 0]);
        // The end code stops; data after it is ignored.
        assert_eq!(decoded(&chain(&[(3, 3), (5, 3), (2, 3)]), 2, 16), [3]);
        // Truncation keeps the prefix.
        assert_eq!(decoded(&chain(&[(3, 3), (2, 3)]), 2, 16), [3, 2]);
        // Minimum code sizes outside 1 to 8 draw nothing.
        assert_eq!(decoded(&chain(&[(0, 2)]), 0, 16), [] as [u8; 0]);
        assert_eq!(decoded(&chain(&[(0, 10)]), 9, 16), [] as [u8; 0]);
    }

    fn gif(frames: &[Frame<'_>], global: &[u8], repeat: Option<gif_oracle::Repeat>) -> Vec<u8> {
        let mut out = Vec::new();
        let mut encoder = Encoder::new(&mut out, 4, 3, global).unwrap();
        if let Some(repeat) = repeat {
            encoder.set_repeat(repeat).unwrap();
        }
        for frame in frames {
            encoder.write_frame(frame).unwrap();
        }
        drop(encoder);
        out
    }

    #[test]
    fn walk_reads_controls_loops_and_tables() {
        let palette = [10, 20, 30, 40, 50, 60];
        let frames = [
            Frame {
                width: 4,
                height: 3,
                buffer: Cow::Owned(vec![1; 12]),
                delay: 7,
                dispose: DisposalMethod::Background,
                transparent: Some(0),
                ..Frame::default()
            },
            Frame {
                left: 2,
                top: 1,
                width: 9,
                height: 1,
                buffer: Cow::Owned(vec![0; 9]),
                palette: Some(vec![1, 2, 3, 4, 5, 6, 7, 8, 9]),
                dispose: DisposalMethod::Previous,
                interlaced: true,
                ..Frame::default()
            },
        ];
        let bytes = gif(&frames, &palette, Some(gif_oracle::Repeat::Finite(3)));
        let index = index(&bytes, 8).unwrap();
        assert_eq!((index.screen.width(), index.screen.height()), (4, 3));
        assert_eq!(index.loops, Some(3));
        let [first, second] = &index.layers[..] else {
            panic!("two layers")
        };
        assert_eq!(&bytes[first.palette.clone()], palette);
        assert_eq!(
            (first.disposal, first.transparent, first.delay),
            (Disposal::Clear, Some(0), 7)
        );
        assert_eq!(
            &bytes[second.palette.clone()][..9],
            [1, 2, 3, 4, 5, 6, 7, 8, 9]
        );
        assert_eq!(
            second.rect,
            Rect {
                left: 2,
                top: 1,
                width: 9,
                height: 1
            }
        );
        assert_eq!(
            second.rect.clip(index.screen),
            Rect {
                left: 2,
                top: 1,
                width: 2,
                height: 1
            }
        );
        assert!(second.interlaced && second.transparent.is_none());
        assert_eq!(second.disposal, Disposal::Restore);
        // Without the extension, no loop count; the trailer may be missing.
        let once = gif(&frames[..1], &palette, None);
        let index = super::index(&once[..once.len() - 1], 8).unwrap();
        assert_eq!((index.loops, index.layers.len()), (None, 1));
        // Too many frames.
        assert_eq!(super::index(&bytes, 1).unwrap_err(), Refusal::Exhausted);
    }

    #[test]
    fn truncation_keeps_complete_frames_and_partial_data() {
        let frame = Frame {
            width: 4,
            height: 3,
            buffer: Cow::Owned((0..12).collect()),
            palette: Some(vec![0; 48]),
            ..Frame::default()
        };
        let bytes = gif(&[frame.clone(), frame], &[], None);
        let whole = index(&bytes, 8).unwrap();
        let second = whole.layers[1].clone();
        // Cut inside the second frame's data: it stays, its data runs to the end.
        let cut = &bytes[..second.data.start + 3];
        let index = index(cut, 8).unwrap();
        assert_eq!(index.layers.len(), 2);
        assert_eq!(index.layers[1].data, second.data.start..cut.len());
        // Cut inside its descriptor: only the first survives.
        let cut = &bytes[..second.data.start - 30];
        assert_eq!(super::index(cut, 8).unwrap().layers.len(), 1);
        // No frame at all.
        assert_eq!(super::index(&bytes[..13], 8).unwrap_err(), Refusal::Invalid);
    }

    /// One 1 x 1 frame at `left`, `top` with a 1 x 1 rectangle, data `1`.
    fn frame_at(left: u8, top: u8) -> Vec<u8> {
        vec![0x2C, left, 0, top, 0, 1, 0, 1, 0, 0, 2, 2, 0x4C, 0x01, 0]
    }

    fn stream(screen: [u8; 4], body: &[u8]) -> Vec<u8> {
        let mut bytes = b"GIF89a".to_vec();
        bytes.extend_from_slice(&screen);
        bytes.extend_from_slice(&[0x80, 0, 0, 1, 2, 3, 4, 5, 6]);
        bytes.extend_from_slice(body);
        bytes.push(0x3B);
        bytes
    }

    #[test]
    fn walk_refuses_malformed_screens() {
        assert_eq!(
            index(b"GIF89a\0\0\x01\0\0\0\0;", 8).unwrap_err(),
            Refusal::Invalid
        );
        let huge = stream([0xFF, 0xFF, 0xFF, 0xFF], &frame_at(0, 0));
        assert_eq!(index(&huge, 8).unwrap_err(), Refusal::Dimensions);
        // A declared global table cut short.
        assert_eq!(
            index(b"GIF89a\x01\0\x01\0\x80\0\0\0\0", 8).unwrap_err(),
            Refusal::Invalid
        );
        assert_eq!(
            index(b"GIF88a\x01\0\x01\0\0\0\0;", 8).unwrap_err(),
            Refusal::Invalid
        );
    }

    /// Chromium grows the canvas to cover the first frame only, so a zero
    /// screen takes the first frame's extent.
    #[test]
    fn the_canvas_covers_the_first_frame() {
        let mut body = frame_at(4, 2);
        body.extend(frame_at(9, 9));
        let grown = index(&stream([3, 0, 1, 0], &body), 8).unwrap();
        assert_eq!((grown.screen.width(), grown.screen.height()), (5, 3));
        let zero = index(&stream([0, 0, 0, 0], &frame_at(0, 0)), 8).unwrap();
        assert_eq!((zero.screen.width(), zero.screen.height()), (1, 1));
        let mut empty = frame_at(0, 0);
        empty[5] = 0;
        assert_eq!(
            index(&stream([0, 0, 0, 0], &empty), 8).unwrap_err(),
            Refusal::Invalid
        );
    }

    #[test]
    fn malformed_controls_and_code_sizes_end_the_stream() {
        let control = |block: &[u8]| {
            let mut body = frame_at(0, 0);
            body.extend_from_slice(&[0x21, 0xF9]);
            body.extend_from_slice(block);
            body.extend(frame_at(0, 0));
            index(&stream([1, 0, 1, 0], &body), 8).unwrap().layers.len()
        };
        assert_eq!(control(&[4, 0b1001, 7, 0, 3, 0]), 2);
        assert_eq!(control(&[3, 0, 7, 0, 0]), 1);
        assert_eq!(control(&[5, 0, 7, 0, 3, 0, 0]), 1);
        assert_eq!(control(&[4, 0, 7, 0, 3, 1, 9, 0]), 1);
        assert_eq!(control(&[0]), 1);
        let mut body = frame_at(0, 0);
        body.extend_from_slice(&[0x21, 0xF9, 4, 0b1001, 7, 0, 3, 0]);
        body.extend(frame_at(0, 0));
        let second = &index(&stream([1, 0, 1, 0], &body), 8).unwrap().layers[1];
        assert_eq!(
            (second.disposal, second.transparent, second.delay),
            (Disposal::Clear, Some(3), 7)
        );
        // Minimum code size 9 ends the stream before its frame.
        let mut wide = frame_at(0, 0);
        wide[10] = 9;
        let mut body = frame_at(0, 0);
        body.extend(wide.clone());
        assert_eq!(
            index(&stream([1, 0, 1, 0], &body), 8).unwrap().layers.len(),
            1
        );
        assert_eq!(
            index(&stream([1, 0, 1, 0], &wide), 8).unwrap_err(),
            Refusal::Invalid
        );
    }

    #[test]
    fn the_last_well_formed_loop_count_wins() {
        let netscape = |count: &[u8]| {
            let mut block = vec![0x21, 0xFF, 11];
            block.extend_from_slice(b"NETSCAPE2.0");
            block.push(u8::try_from(count.len()).unwrap());
            block.extend_from_slice(count);
            block.push(0);
            block
        };
        let mut body = netscape(&[1, 5, 0]);
        body.extend(frame_at(0, 0));
        body.extend(netscape(&[1, 9, 0]));
        body.extend(netscape(&[1, 7, 0, 0]));
        body.extend(netscape(&[2, 6, 0]));
        assert_eq!(
            index(&stream([1, 0, 1, 0], &body), 8).unwrap().loops,
            Some(9)
        );
        // A count after another sub-block is not read, as in Chromium.
        let mut late = vec![0x21, 0xFF, 11];
        late.extend_from_slice(b"NETSCAPE2.0");
        late.extend_from_slice(&[5, 2, 0, 0, 0, 0, 3, 1, 5, 0, 0]);
        late.extend(frame_at(0, 0));
        assert_eq!(index(&stream([1, 0, 1, 0], &late), 8).unwrap().loops, None);
    }

    #[test]
    fn values_beyond_the_palette_or_without_one_are_opaque_black() {
        let bytes = stream([1, 0, 1, 0], &frame_at(0, 0));
        let index = index(&bytes, 8).unwrap();
        let screen = index.screen;
        let layer = &index.layers[0];
        for (palette, expect) in [
            (&bytes[layer.palette.clone()], [4, 5, 6, 255]),
            (&[][..], [0, 0, 0, 255]),
            (&[9, 9, 9][..], [0, 0, 0, 255]),
        ] {
            let (mut canvas, mut dirty) = (vec![7; 4], Dirty::new(1));
            let mut paint = Paint::new(&mut canvas, &mut dirty, screen, layer, palette, false);
            paint.run(&[1_u8][..], || Ok(())).unwrap();
            let covered = paint.covered;
            assert_eq!((canvas, covered), (expect.to_vec(), 1));
        }
    }

    /// The first frame's early interlaced rows stand in for rows still to
    /// come, as in Chromium; a complete frame overwrites every copy.
    #[test]
    fn early_interlaced_rows_are_copied_down_in_the_first_frame() {
        let screen = NaturalSize::new(1, 10).unwrap();
        let layer = Layer {
            rect: Rect {
                left: 0,
                top: 0,
                width: 1,
                height: 10,
            },
            interlaced: true,
            palette: 0..0,
            min_code: 2,
            data: 0..0,
            disposal: Disposal::Keep,
            transparent: None,
            delay: 0,
        };
        let palette = [0, 0, 0, 10, 10, 10, 20, 20, 20, 30, 30, 30];
        let paint = |first: bool, values: &[u8]| {
            let mut canvas = vec![0; 40];
            Paint::new(
                &mut canvas,
                &mut Dirty::new(10),
                screen,
                &layer,
                &palette,
                first,
            )
            .run(values, || Ok(()))
            .unwrap();
            canvas.chunks(4).map(|pixel| pixel[0]).collect::<Vec<_>>()
        };
        // Rows 0 and 8 (pass one), then row 4 (pass two).
        assert_eq!(
            paint(true, &[1, 2, 3]),
            [10, 10, 10, 10, 30, 30, 30, 30, 20, 20]
        );
        assert_eq!(paint(false, &[1, 2, 3]), [10, 0, 0, 0, 30, 0, 0, 0, 20, 0]);
        let all = [1, 1, 2, 2, 3, 3, 1, 2, 3, 1];
        assert_eq!(paint(true, &all), paint(false, &all));
    }

    proptest! {
        /// Decoding stops exactly after the last value inside the canvas.
        #[test]
        fn visible_values_end_at_the_last_pixel_inside(
            left in 0..12_u32, top in 0..12_u32, width in 1..12_u32, height in 1..40_u32,
            screen_width in 1..12_u32, screen_height in 1..12_u32, interlaced in any::<bool>(),
        ) {
            let screen = NaturalSize::new(screen_width, screen_height).unwrap();
            let layer = Layer {
                rect: Rect { left, top, width, height },
                interlaced,
                palette: 0..0,
                min_code: 2,
                data: 0..0,
                disposal: Disposal::Keep,
                transparent: None,
                delay: 0,
            };
            let mut rows = Rows::new(height, interlaced);
            let mut last = 0;
            for position in 0..u64::from(width * height) {
                let x = left + u32::try_from(position % u64::from(width)).unwrap();
                if x < screen_width && top + rows.y < screen_height {
                    last = position + 1;
                }
                if (position + 1) % u64::from(width) == 0 {
                    rows.advance();
                }
            }
            prop_assert_eq!(layer.visible(screen), last);
        }
    }

    #[test]
    fn disposal_fields_follow_browsers() {
        let disposals = (0..8).map(|value| disposal_from_field(value << 2));
        assert!(disposals.eq([
            Disposal::Keep,
            Disposal::Keep,
            Disposal::Clear,
            Disposal::Restore,
            Disposal::Restore,
            Disposal::Keep,
            Disposal::Keep,
            Disposal::Keep,
        ]));
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Over all 256 packed graphic-control bytes, `disposal_from_field` maps
    /// bits 2..=4 to Chromium's exact disposal semantics and ignores all other bits.
    #[kani::proof]
    fn gif_disposal_from_field_chromium_mapping() {
        let packed: u8 = kani::any();
        let method = (packed >> 2) & 0b111;
        let expected = match method {
            2 => Disposal::Clear,
            3 | 4 => Disposal::Restore,
            _ => Disposal::Keep,
        };
        assert_eq!(disposal_from_field(packed), expected);
    }

    /// For interlaced heights in `1..=16` and `1 <= visible <= height`, `Rows`
    /// visits every row `0..height` exactly once (a bijection) and
    /// `Rows::last_position(height, visible)` equals the exact last stream
    /// position of any row `< visible`.
    #[kani::proof]
    #[kani::unwind(18)]
    fn gif_rows_interlaced_bijection_and_last_position() {
        let height: u32 = kani::any();
        let visible: u32 = kani::any();
        kani::assume((1..=16).contains(&height) && (1..=height).contains(&visible));

        let mut rows = Rows::new(height, true);
        let mut seen = [false; 16];
        let mut observed_last = 0_u32;
        for pos in 0..height {
            let y = rows.y;
            assert!(y < height);
            assert!(!seen[y as usize]);
            seen[y as usize] = true;
            if y < visible {
                observed_last = pos;
            }
            rows.advance();
        }
        for y in 0..height {
            assert!(seen[y as usize]);
        }
        assert_eq!(Rows::last_position(height, visible), observed_last);
    }

    /// Over arbitrary sub-block chains of length `0..=5` and two independent
    /// code widths `w0, w1` in `2..=12`, `Bits::read` never panics, leaves
    /// `count <= 7` after successful reads and `count < width` after failed
    /// reads, and matches an independent LSB-first sub-block reference decoder
    /// across single-block, multi-block, zero-length, and truncated chains.
    #[kani::proof]
    #[kani::unwind(7)]
    fn gif_bits_reader_total_and_bounded() {
        let buf: [u8; 5] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let w0: u8 = kani::any();
        let w1: u8 = kani::any();
        kani::assume((2..=12).contains(&w0) && (2..=12).contains(&w1));

        // Independent single-pass sub-block payload unpacker over `buf[..len]`.
        let mut payload = [0_u8; 4];
        let mut nbytes = 0_usize;
        let mut rem = 0_u8;
        for (i, &byte) in buf.iter().enumerate() {
            if i >= len {
                break;
            }
            if rem == 0 {
                rem = byte;
            } else {
                payload[nbytes] = byte;
                nbytes += 1;
                rem -= 1;
            }
        }
        let total_bits = 8 * nbytes;
        let stream = u32::from_le_bytes(payload);

        let mut bits = Bits::new(&buf[..len]);
        let first = bits.read(w0);
        let expected_first = if total_bits >= usize::from(w0) {
            let mask0 = (1_u32 << w0) - 1;
            Some((stream & mask0) as u16)
        } else {
            None
        };
        assert_eq!(first, expected_first);
        if first.is_some() {
            assert!(bits.count <= 7);
            let second = bits.read(w1);
            let expected_second = if total_bits >= usize::from(w0) + usize::from(w1) {
                let mask1 = (1_u32 << w1) - 1;
                Some(((stream >> w0) & mask1) as u16)
            } else {
                None
            };
            assert_eq!(second, expected_second);
            if second.is_some() {
                assert!(bits.count <= 7);
            } else {
                assert!(bits.count < w1);
            }
        } else {
            assert!(bits.count < w0);
        }
    }
}
