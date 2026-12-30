//! Header scan mirroring zune-jpeg 0.5.15's marker loop (`decoder.rs:436-539`)
//! and the bytes each of its segment parsers consumes, so both find the same
//! frame and first scan. With a count of scan markers, it runs before the codec
//! and bounds the codec's header and scan work. The exact pin in `Cargo.toml`
//! enforces that version for every consumer; a differential test compares this
//! scan with the codec's own header parse. Total on arbitrary bytes: every step
//! consumes input and every read is bounds-checked, so its own work is linear
//! in the input.

// The pin binds the audited codec; library code reaches it through `image`.
use zune_jpeg as _;

/// Marker segments admitted before the first scan. zune-jpeg 0.5.15
/// re-sorts and re-walks pending extended-XMP segments after every header
/// marker (`decoder.rs:485-487`, `341-386`), so its header work grows with the
/// square of this count. Ordinary photos carry a few dozen segments; multi-chunk
/// ICC and extended XMP filling the 8 MiB input need about 130 at 64 KiB each.
const MAX_SEGMENTS: u32 = 1 << 10;

/// Scan headers admitted from the first scan on. A sequential stream whose
/// first scan omits components restarts its MCU-row loop at every further scan
/// header, with no codec cap (`mcu.rs:269`, `643-648`); progressive streams
/// stop at 100 scans (`mcu_prog.rs:163-167`), counted at scan headers only. Our
/// count is never below the scans the codec parses, so at the same 100 its
/// limit is unreachable and too many scans always refuses as `Exhausted`.
const MAX_SCANS: usize = 100;

/// The walk's outcome before the codec sees a JPEG.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Walk {
    Admitted(Frame),
    /// A frame axis beyond the caller's limit, whatever follows the frame.
    Oversized,
    /// No frame the codec accepts before the first scan.
    NoFrame,
    TooManySegments,
    TooManyScans,
}

/// Structural limits before the codec sees a JPEG, with `longest` as the
/// stored-axis limit.
///
/// Before the first scan, header payloads are skipped by the codec's own rule,
/// which the walk mirrors. From the first scan on we do not mirror the codec's
/// entropy scanning; instead every `FF DA` pair whose following bytes could be
/// a scan header the codec accepts counts, a local superset that never
/// undercounts the scans it parses.
pub fn preflight(bytes: &[u8], longest: u32) -> Walk {
    match walk(bytes, longest) {
        Walk::Admitted(frame) if frame.segments > MAX_SEGMENTS => Walk::TooManySegments,
        Walk::Admitted(frame) if bytes.get(frame.first_scan..).map_or(0, scans) > MAX_SCANS => {
            Walk::TooManyScans
        }
        outcome => outcome,
    }
}

/// `FF DA` pairs in `bytes` followed by an acceptable scan header. The codec
/// reads a marker code only directly after `FF` (`bitstream.rs:200-219`,
/// `mcu_prog.rs:643-673`) and parses its header from the next bytes; every
/// caller ends decoding when that parse fails.
fn scans(bytes: &[u8]) -> usize {
    bytes
        .windows(2)
        .enumerate()
        .filter(|(at, pair)| *pair == [0xFF, 0xDA] && bytes.get(at + 2..).is_some_and(scan_header))
        .count()
}

/// A superset of the scan headers zune-jpeg 0.5.15 accepts (`headers.rs:302-433`):
/// length `6 + 2 * Ns` (`:315`), `Ns` in 1..=4 (`:322`), distinct component ids
/// (`:340`), `Ss` and `Se` at most 63 (`:405`, `:411`), and `Ah` and `Al` at
/// most 13 (`:417`, `:426`). The codec's further check that ids name frame
/// components (`:362`) is omitted, so no frame state is needed.
fn scan_header(header: &[u8]) -> bool {
    let Some((&[high, low, count], rest)) = header.split_first_chunk::<3>() else {
        return false;
    };
    if !(1..=4).contains(&count) || u16::from_be_bytes([high, low]) != 6 + 2 * u16::from(count) {
        return false;
    }
    let Some((components, rest)) = rest.split_at_checked(2 * usize::from(count)) else {
        return false;
    };
    let Some(&[start, end, approximation]) = rest.first_chunk::<3>() else {
        return false;
    };
    let ids = components.as_chunks::<2>().0;
    let distinct = ids
        .iter()
        .enumerate()
        .all(|(at, [id, _])| ids[..at].iter().all(|[other, _]| other != id));
    distinct && start <= 63 && end <= 63 && approximation >> 4 <= 13 && approximation & 0x0F <= 13
}

/// The frame zune-jpeg will decode, as far as working memory depends on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// SOF0 or SOF1 with every component in the first scan: row-scale buffers
    /// only. Anything else holds whole-image coefficient planes.
    pub sequential: bool,
    pub components: u8,
    pub h_max: u8,
    pub v_max: u8,
    /// Stored dimensions from the frame header.
    pub width: u32,
    pub height: u32,
    /// Marker segments before the first scan, the frame included.
    pub segments: u32,
    /// Offset of the first scan marker's `FF DA`.
    pub first_scan: usize,
}

/// Walks headers through the first scan header. An oversized frame stops it
/// at once; segment and scan limits apply to an admitted walk.
fn walk(bytes: &[u8], longest: u32) -> Walk {
    walk_to_scan(bytes, longest).unwrap_or(Walk::NoFrame)
}

/// `None` when the input ends first.
fn walk_to_scan(bytes: &[u8], longest: u32) -> Option<Walk> {
    let mut reader = Reader { bytes, at: 0 };
    if reader.u16()? != 0xFFD8 {
        return Some(Walk::NoFrame);
    }
    let (mut last, mut found, mut segments) = (0_u8, None::<Sof>, 0_u32);
    loop {
        let mut marker = reader.u8()?;
        // Fill bytes: zune skips 0xFF and 0x00 after 0xFF.
        if (marker == 0xFF || marker == 0) && last == 0xFF {
            while marker == 0xFF || marker == 0 {
                last = marker;
                marker = reader.u8()?;
            }
        }
        if last == 0xFF {
            if marker != 0xDA {
                segments = segments.saturating_add(1);
            }
            match marker {
                0xC0..=0xC2 if found.is_some() => return Some(Walk::NoFrame),
                0xC0..=0xC2 => {
                    let Some(sof) = start_of_frame(&mut reader, marker == 0xC2) else {
                        return Some(Walk::NoFrame);
                    };
                    // An empty axis is malformed whatever the other is, as
                    // the codec and PNG rule it (`headers.rs:224`).
                    if sof.width == 0 || sof.height == 0 {
                        return Some(Walk::NoFrame);
                    }
                    if sof.width > longest || sof.height > longest {
                        return Some(Walk::Oversized);
                    }
                    found = Some(sof);
                }
                0xDA => {
                    let Some(sof) = found else {
                        return Some(Walk::NoFrame);
                    };
                    // The byte before the code is the marker's `FF`.
                    let first_scan = reader.at.checked_sub(2)?;
                    let _length = reader.u16()?;
                    let in_first_scan = reader.u8()?;
                    return Some(Walk::Admitted(Frame {
                        sequential: !sof.progressive && in_first_scan == sof.components,
                        components: sof.components,
                        h_max: sof.h_max,
                        v_max: sof.v_max,
                        width: sof.width,
                        height: sof.height,
                        segments,
                        first_scan,
                    }));
                }
                0xCC | 0xD9 | 0xDC => return Some(Walk::NoFrame),
                // APP0 consumes 5 identifier bytes whenever its length exceeds 5.
                0xE0 => {
                    let mut length = usize::from(reader.u16()?);
                    if length < 2 {
                        return Some(Walk::NoFrame);
                    }
                    if length > 5 {
                        reader.skip(5)?;
                        length -= 5;
                    }
                    reader.skip(length.saturating_sub(2))?;
                }
                _ => {
                    let length = usize::from(reader.u16()?);
                    let Some(payload) = length.checked_sub(2) else {
                        return Some(Walk::NoFrame);
                    };
                    reader.skip(payload)?;
                }
            }
        }
        last = marker;
    }
}

/// The frame header fields the walk needs.
#[derive(Clone, Copy)]
struct Sof {
    progressive: bool,
    components: u8,
    h_max: u8,
    v_max: u8,
    width: u32,
    height: u32,
}

/// `None` when the input ends first or for a length zune rejects, as it
/// requires exactly `8 + 3 * components`; either way there is no frame.
fn start_of_frame(reader: &mut Reader<'_>, progressive: bool) -> Option<Sof> {
    let length = reader.u16()?;
    reader.skip(1)?;
    let height = u32::from(reader.u16()?);
    let width = u32::from(reader.u16()?);
    let components = reader.u8()?;
    if length != 8 + 3 * u16::from(components) {
        return None;
    }
    let (mut h_max, mut v_max) = (1, 1);
    for _ in 0..components {
        reader.skip(1)?;
        let sampling = reader.u8()?;
        reader.skip(1)?;
        h_max = h_max.max(sampling >> 4);
        v_max = v_max.max(sampling & 0x0F);
    }
    Some(Sof {
        progressive,
        components,
        h_max,
        v_max,
        width,
        height,
    })
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn u8(&mut self) -> Option<u8> {
        let byte = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(byte)
    }

    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_be_bytes([self.u8()?, self.u8()?]))
    }

    fn skip(&mut self, len: usize) -> Option<()> {
        let end = self
            .at
            .checked_add(len)
            .filter(|end| *end <= self.bytes.len())?;
        self.at = end;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use image::{ExtendedColorType, ImageEncoder as _, codecs::jpeg::JpegEncoder};
    use proptest::prelude::*;
    use zune_jpeg::{
        JpegDecoder,
        zune_core::{bytestream::ZCursor, options::DecoderOptions},
    };

    use super::*;

    fn encoded(width: u32, height: u32, gray: bool, exif: bool) -> Vec<u8> {
        let (color, channels) = if gray {
            (ExtendedColorType::L8, 1)
        } else {
            (ExtendedColorType::Rgb8, 3)
        };
        let samples = vec![90; (width * height * channels) as usize];
        let mut jpeg = Vec::new();
        let mut encoder = JpegEncoder::new(&mut jpeg);
        if exif {
            encoder
                .set_exif_metadata(b"MM\0*\0\0\0\x08\0\0".to_vec())
                .unwrap();
        }
        encoder.write_image(&samples, width, height, color).unwrap();
        jpeg
    }

    /// Offset of the first `marker` in an encoder-written stream.
    fn find(jpeg: &[u8], marker: u8) -> usize {
        jpeg.windows(2)
            .position(|pair| pair == [0xFF, marker])
            .unwrap()
    }

    /// The walk without limits: the frame it finds through the first scan.
    fn frame(bytes: &[u8]) -> Option<Frame> {
        match walk(bytes, u32::MAX) {
            Walk::Admitted(frame) => Some(frame),
            _ => None,
        }
    }

    /// The image crate's options for zune-jpeg (`codecs/jpeg/decoder.rs:34-37`).
    fn options() -> DecoderOptions {
        DecoderOptions::default()
            .set_strict_mode(false)
            .set_max_width(usize::MAX)
            .set_max_height(usize::MAX)
    }

    /// The codec's own header parse: `(components, progressive, width,
    /// height)` when it accepts.
    fn zune(bytes: &[u8]) -> Option<(u8, bool, u32, u32)> {
        let mut decoder = JpegDecoder::new_with_options(ZCursor::new(bytes), options());
        decoder.decode_headers().ok()?;
        let info = decoder.info()?;
        let (width, height) = (u32::from(info.width), u32::from(info.height));
        Some((info.components, info.sof.is_progressive(), width, height))
    }

    /// Disagreement may only make the budget count more memory, never less:
    /// wherever the codec accepts, `frame` finds a frame with the same
    /// component count and never calls a progressive frame sequential. Where
    /// the codec rejects, decoding refuses before the budget matters, so a
    /// `None` from `frame` must coincide with rejection. The stored size the
    /// walk reports, and limits early, is the codec's.
    fn agrees(bytes: &[u8]) -> Result<(), TestCaseError> {
        if let Some((components, progressive, width, height)) = zune(bytes) {
            let found = frame(bytes);
            prop_assert!(found.is_some(), "codec accepts a frame the scan misses");
            let found = found.unwrap();
            prop_assert_eq!(found.components, components);
            prop_assert_eq!((found.width, found.height), (width, height));
            prop_assert!(
                !(progressive && found.sequential),
                "progressive counted as sequential"
            );
        }
        Ok(())
    }

    /// Bytes spliced before a header segment.
    #[derive(Clone, Debug)]
    enum Insert {
        /// A well-formed APP1 to APP15 segment; APP0 edges are `App0`.
        App(u8, Vec<u8>),
        /// APP0 with an arbitrary declared length.
        App0(u16, Vec<u8>),
        Fill(Vec<u8>),
        Junk(Vec<u8>),
    }

    impl Insert {
        fn bytes(&self) -> Vec<u8> {
            match self {
                Self::App(n, payload) => {
                    let length = u16::try_from(payload.len() + 2).unwrap();
                    [&[0xFF, 0xE1 + n % 15][..], &length.to_be_bytes(), payload].concat()
                }
                Self::App0(length, payload) => {
                    [&[0xFF, 0xE0][..], &length.to_be_bytes(), payload].concat()
                }
                Self::Fill(bytes) | Self::Junk(bytes) => bytes.clone(),
            }
        }
    }

    fn insert() -> impl Strategy<Value = Insert> {
        let payload =
            || prop::collection::vec(prop_oneof![Just(0xFF), Just(0), any::<u8>()], 0..24);
        prop_oneof![
            (any::<u8>(), payload()).prop_map(|(n, payload)| Insert::App(n, payload)),
            (0..12_u16, payload()).prop_map(|(length, payload)| Insert::App0(length, payload)),
            prop::collection::vec(prop_oneof![Just(0xFF), Just(0)], 1..4).prop_map(Insert::Fill),
            payload().prop_map(Insert::Junk),
        ]
    }

    /// The frame header to write instead of the encoder's: marker and
    /// `(sampling)` per component, with ids and tables as the encoder assigns.
    fn rebuilt_frame(marker: u8, height: u16, width: u16, samplings: &[u8]) -> Vec<u8> {
        let count = u8::try_from(samplings.len()).unwrap();
        let mut frame = vec![0xFF, marker];
        frame.extend((8 + 3 * u16::from(count)).to_be_bytes());
        frame.push(8);
        frame.extend(height.to_be_bytes());
        frame.extend(width.to_be_bytes());
        frame.push(count);
        for (index, sampling) in (1..).zip(samplings) {
            frame.extend([index, *sampling, u8::from(index > 1)]);
        }
        frame
    }

    /// Splits an encoder-written stream into its header segments before the
    /// first scan, each with its marker, and the scan onward.
    fn segments(jpeg: &[u8]) -> (Vec<Vec<u8>>, &[u8]) {
        let (mut at, mut segments) = (2, Vec::new());
        while jpeg[at + 1] != 0xDA {
            let length = usize::from(u16::from_be_bytes([jpeg[at + 2], jpeg[at + 3]]));
            segments.push(jpeg[at..at + 2 + length].to_vec());
            at += 2 + length;
        }
        (segments, &jpeg[at..])
    }

    fn sampling() -> impl Strategy<Value = u8> {
        prop_oneof![
            prop::sample::select(vec![0x11, 0x12, 0x21, 0x22, 0x41, 0x14, 0x44]),
            any::<u8>(),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(512))]
        #[test]
        fn scan_agrees_with_the_codec_on_mutated_headers(
            (width, height) in (1..32_u16, 1..32_u16),
            (gray, exif) in (any::<bool>(), any::<bool>()),
            marker in prop::sample::select(vec![0xC0, 0xC1, 0xC2]),
            samplings in prop::option::of(prop::collection::vec(sampling(), 0..6)),
            inserts in prop::collection::vec((any::<prop::sample::Index>(), insert()), 0..4),
        ) {
            let jpeg = encoded(u32::from(width), u32::from(height), gray, exif);
            let (mut header, scan) = segments(&jpeg);
            let frame_at = header.iter().position(|segment| segment[1] == 0xC0).unwrap();
            header[frame_at][1] = marker;
            if let Some(samplings) = samplings {
                header[frame_at] = rebuilt_frame(marker, height, width, &samplings);
            }
            let mut stream = vec![0xFF, 0xD8];
            let mut inserts = inserts;
            inserts.sort_by_key(|(at, _)| at.index(header.len() + 1));
            let mut pending = inserts.iter().peekable();
            for (index, segment) in header.iter().enumerate() {
                while let Some((_, insert)) = pending.next_if(|(at, _)| at.index(header.len() + 1) == index) {
                    stream.extend(insert.bytes());
                }
                stream.extend(segment);
            }
            for (_, insert) in pending {
                stream.extend(insert.bytes());
            }
            stream.extend(scan);
            agrees(&stream)?;
            // Well-formed inserts each add one visited segment; fill adds none.
            let structured = inserts.iter().all(|(_, insert)| matches!(insert, Insert::App(..) | Insert::Fill(_)));
            if let (true, Some(found)) = (structured, frame(&stream)) {
                let apps = inserts.iter().filter(|(_, insert)| matches!(insert, Insert::App(..))).count();
                prop_assert_eq!(found.segments as usize, header.len() + apps);
            }
        }

        #[test]
        fn arbitrary_and_damaged_streams_never_panic_and_agree(
            bytes in prop::collection::vec(any::<u8>(), 0..512),
            cut in any::<prop::sample::Index>(),
            flips in prop::collection::vec((any::<prop::sample::Index>(), any::<u8>()), 0..8),
        ) {
            agrees(&bytes)?;
            agrees(&[&[0xFF, 0xD8][..], &bytes].concat())?;
            let mut damaged = encoded(16, 8, false, true);
            for (at, byte) in flips {
                let at = at.index(damaged.len());
                damaged[at] = byte;
            }
            agrees(&damaged[..cut.index(damaged.len())])?;
        }

        #[test]
        fn encoder_output_is_sequential(
            width in 1..64_u32,
            height in 1..64_u32,
            gray in any::<bool>(),
            exif in any::<bool>(),
        ) {
            let jpeg = encoded(width, height, gray, exif);
            agrees(&jpeg)?;
            let frame = frame(&jpeg).unwrap();
            prop_assert!(frame.sequential);
            prop_assert_eq!(frame.components, if gray { 1 } else { 3 });
            prop_assert_eq!(frame.first_scan, find(&jpeg, 0xDA));
        }
    }

    /// Named cases: each agrees with the codec and has the stated outcome.
    #[test]
    fn named_header_edges_agree_with_the_codec() {
        let rgb = encoded(16, 16, false, false);
        let (frame_at, scan_at) = (find(&rgb, 0xC0), find(&rgb, 0xDA));
        let with = |prefix: &[u8], rest: &[u8]| [&[0xFF, 0xD8][..], prefix, rest].concat();
        let swapped = |marker: u8| {
            let mut jpeg = rgb.clone();
            jpeg[frame_at + 1] = marker;
            jpeg
        };
        let multi_scan = {
            let mut jpeg = rgb.clone();
            jpeg[scan_at + 2..scan_at + 5].copy_from_slice(&[0, 8, 1]);
            jpeg
        };
        let cases: [(&str, Vec<u8>, Option<bool>); 9] = [
            ("baseline", rgb.clone(), Some(true)),
            ("extended sequential", swapped(0xC1), Some(true)),
            ("progressive", swapped(0xC2), Some(false)),
            ("first scan omits components", multi_scan, Some(false)),
            // Zune consumes 5 bytes of an APP0 longer than 5, here the frame's 0xFF.
            (
                "APP0 of length 6",
                with(b"\xFF\xE0\x00\x06abcd", &rgb[frame_at..]),
                None,
            ),
            (
                "APP0 of length 7",
                with(b"\xFF\xE0\x00\x07abcde", &rgb[frame_at..]),
                Some(true),
            ),
            (
                "APP0 of length 1",
                with(b"\xFF\xE0\x00\x01", &rgb[2..]),
                None,
            ),
            (
                "fill before the frame",
                with(b"\xFF\xFF\xFF\x00", &rgb[frame_at..]),
                Some(true),
            ),
            (
                "unknown SOF3 segment skipped",
                with(b"\xFF\xC3\x00\x04ab", &rgb[2..]),
                Some(true),
            ),
        ];
        for (name, stream, sequential) in cases {
            agrees(&stream).unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(
                frame(&stream).map(|frame| frame.sequential),
                sequential,
                "{name}"
            );
        }
        let doubled = [&rgb[..scan_at], &rgb[frame_at..]].concat();
        assert_eq!(
            (frame(&doubled), zune(&doubled)),
            (None, None),
            "two frames"
        );
    }

    /// A valid all-zero progressive 8 x 8 RGB stream of `count` scans in the
    /// encoder's standard tables, followed by `trailer`.
    fn progressive(count: usize, trailer: &[u8]) -> Vec<u8> {
        let mut jpeg = encoded(8, 8, false, false);
        let frame_at = find(&jpeg, 0xC0);
        jpeg[frame_at + 1] = 0xC2;
        let first = find(&jpeg, 0xDA);
        let mut stream = jpeg[..first].to_vec();
        stream.extend(b"\xFF\xDA\x00\x0C\x03\x01\x00\x02\x11\x03\x11\x00\x00\x00\x03");
        for index in 1..count {
            let component = u8::try_from(index % 3).unwrap() + 1;
            let band = u8::try_from(index / 3).unwrap() % 63 + 1;
            let (tables, eob) = if component == 1 {
                (0x00, 0xAF)
            } else {
                (0x11, 0x3F)
            };
            stream.extend([0xFF, 0xDA, 0, 8, 1, component, tables, band, band, 0, eob]);
        }
        stream.extend(b"\xFF\xD9");
        stream.extend(trailer);
        stream
    }

    fn valid_scan_header() -> impl Strategy<Value = Vec<u8>> {
        (1..=4_usize)
            .prop_flat_map(|count| {
                (
                    prop::sample::subsequence((0..=255_u8).collect::<Vec<_>>(), count),
                    prop::collection::vec(any::<u8>(), count),
                    (0..=63_u8, 0..=63_u8, 0..=13_u8, 0..=13_u8),
                )
            })
            .prop_map(|(ids, tables, (start, end, high, low))| {
                let count = u8::try_from(ids.len()).unwrap();
                let mut header = vec![0xFF, 0xDA, 0, 6 + 2 * count, count];
                for (id, table) in ids.iter().zip(&tables) {
                    header.extend([*id, *table]);
                }
                header.extend([start, end, high << 4 | low]);
                header
            })
    }

    proptest! {
        #[test]
        fn scan_count_never_falls_below_inserted_headers(
            pieces in prop::collection::vec(
                (valid_scan_header(), prop::collection::vec(any::<u8>(), 0..64)),
                0..40,
            ),
        ) {
            let stream: Vec<u8> = pieces.iter().flat_map(|(header, filler)| [&header[..], filler].concat()).collect();
            prop_assert!(scans(&stream) >= pieces.len());
        }

        #[test]
        fn admitted_streams_never_reach_the_codec_scan_limit(
            count in 1..=140_usize,
            trailer in prop::collection::vec(any::<u8>(), 0..256),
        ) {
            // The codec's only scan-count oracle is its own limit of 100.
            let stream = progressive(count, &trailer);
            if matches!(preflight(&stream, u32::MAX), Walk::Admitted(_)) {
                let mut decoder = JpegDecoder::new_with_options(ZCursor::new(&stream[..]), options());
                let error = decoder.decode().err().map(|error| format!("{error:?}"));
                prop_assert!(!error.is_some_and(|error| error.contains("Too many scans")));
            } else {
                prop_assert!(count > 100);
            }
        }
    }

    #[test]
    fn scan_header_predicate_edges() {
        let good = [0, 8, 1, 1, 0x00, 0, 63, 0xDD];
        assert!(scan_header(&good));
        for (at, byte) in [
            (1, 10),
            (2, 0),
            (2, 5),
            (6, 64),
            (5, 64),
            (7, 0xE0),
            (7, 0x0E),
        ] {
            let mut bad = good;
            bad[at] = byte;
            assert!(!scan_header(&bad), "byte {at} = {byte}");
        }
        assert!(!scan_header(&good[..7]));
        assert!(
            !scan_header(&[0, 10, 2, 1, 0, 1, 0, 0, 63, 0]),
            "duplicate ids"
        );
        assert!(scan_header(&[0, 10, 2, 1, 0, 2, 0, 0, 63, 0]));
    }
}
