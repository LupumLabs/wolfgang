use std::{
    fmt,
    num::NonZeroU32,
    sync::atomic::{AtomicBool, Ordering},
};

use crate::Extent;

pub const MAX_ENCODED_BYTES: usize = 8 * 1024 * 1024;

/// Encodings classified from their leading bytes alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Format {
    Jpeg,
    Png,
    Gif,
    Pdf,
    Mp4,
}

impl Format {
    /// Signatures must start at offset zero; leading junk is not tolerated.
    #[must_use]
    pub const fn sniff(head: &[u8]) -> Option<Self> {
        match head {
            [0xFF, 0xD8, 0xFF, ..] => Some(Self::Jpeg),
            [0x89, b'P', b'N', b'G', b'\r', b'\n', 0x1A, b'\n', ..] => Some(Self::Png),
            [b'G', b'I', b'F', b'8', b'7' | b'9', b'a', ..] => Some(Self::Gif),
            [b'%', b'P', b'D', b'F', b'-', ..] => Some(Self::Pdf),
            [b0, b1, b2, b3, b'f', b't', b'y', b'p', ..]
                if Self::valid_mp4_ftyp(head, [*b0, *b1, *b2, *b3]) =>
            {
                Some(Self::Mp4)
            }
            _ => None,
        }
    }

    const fn valid_mp4_ftyp(head: &[u8], size_bytes: [u8; 4]) -> bool {
        let size = u32::from_be_bytes(size_bytes);
        if size == 1 {
            if head.len() < 20 {
                return false;
            }
            let large = u64::from_be_bytes([
                head[8], head[9], head[10], head[11], head[12], head[13], head[14], head[15],
            ]);
            large >= 24
                && large <= MAX_ENCODED_BYTES as u64
                && large.is_multiple_of(4)
                && Self::printable_fourcc([head[16], head[17], head[18], head[19]])
        } else {
            if head.len() < 12 {
                return false;
            }
            size >= 16
                && (size as u64) <= MAX_ENCODED_BYTES as u64
                && size.is_multiple_of(4)
                && Self::printable_fourcc([head[8], head[9], head[10], head[11]])
        }
    }

    const fn printable_fourcc(brand: [u8; 4]) -> bool {
        brand[0] >= 0x20
            && brand[0] <= 0x7E
            && brand[1] >= 0x20
            && brand[1] <= 0x7E
            && brand[2] >= 0x20
            && brand[2] <= 0x7E
            && brand[3] >= 0x20
            && brand[3] <= 0x7E
    }

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Jpeg => "jpeg",
            Self::Png => "png",
            Self::Gif => "gif",
            Self::Pdf => "pdf",
            Self::Mp4 => "mp4",
        }
    }

    #[must_use]
    pub const fn medium(self) -> Medium {
        match self {
            Self::Jpeg | Self::Png => Medium::Still,
            Self::Gif => Medium::Animated,
            Self::Pdf => Medium::Paged,
            Self::Mp4 => Medium::Video,
        }
    }
}

/// Lets a host choose controls before any decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Medium {
    Still,
    Paged,
    /// Timed frames within the encoded-size cap; one frame never changes.
    Animated,
    Video,
}

/// Caller-authorized bytes within `MAX_ENCODED_BYTES` whose leading bytes carry a
/// recognized signature. Admission validates nothing else.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    format: Format,
    bytes: &'a [u8],
}

impl<'a> Source<'a> {
    /// # Errors
    /// Refuses oversized input before classifying it, then unrecognized input.
    pub const fn admit(bytes: &'a [u8]) -> Result<Self, Refusal> {
        if bytes.len() > MAX_ENCODED_BYTES {
            return Err(Refusal::EncodedSize);
        }
        match Format::sniff(bytes) {
            Some(format) => Ok(Self { format, bytes }),
            None => Err(Refusal::Format),
        }
    }

    #[must_use]
    pub const fn format(self) -> Format {
        self.format
    }

    #[must_use]
    pub const fn bytes(self) -> &'a [u8] {
        self.bytes
    }
}

impl fmt::Debug for Source<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Source")
            .field("format", &self.format)
            .field("len", &self.bytes.len())
            .finish_non_exhaustive()
    }
}

/// A document's nonzero page count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pages {
    count: NonZeroU32,
}

impl Pages {
    /// The single page of a still.
    pub const ONE: Self = Self {
        count: NonZeroU32::MIN,
    };

    /// # Errors
    /// Refuses a document without pages.
    pub const fn new(count: u32) -> Result<Self, Refusal> {
        match NonZeroU32::new(count) {
            Some(count) => Ok(Self { count }),
            None => Err(Refusal::Page),
        }
    }

    #[must_use]
    pub const fn count(self) -> u32 {
        self.count.get()
    }

    #[must_use]
    pub const fn first(self) -> Page {
        Page {
            pages: self,
            index: 0,
        }
    }

    /// `None` unless `index` (0-based) is within the count.
    #[must_use]
    pub const fn get(self, index: u32) -> Option<Page> {
        if index < self.count.get() {
            Some(Page { pages: self, index })
        } else {
            None
        }
    }
}

/// A page within its count. Only `Pages` mints one.
///
/// It proves range, not document identity; the host correlates documents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Page {
    pages: Pages,
    index: u32,
}

impl Page {
    /// 0-based.
    #[must_use]
    pub const fn index(self) -> u32 {
        self.index
    }

    /// 1-based, for display. Cannot overflow: `index < count`.
    #[must_use]
    pub const fn number(self) -> u32 {
        self.index + 1
    }

    #[must_use]
    pub const fn pages(self) -> Pages {
        self.pages
    }

    /// `None` at the last page: a no-op that must not restart rendering.
    #[must_use]
    pub const fn next(self) -> Option<Self> {
        self.pages.get(self.number())
    }

    /// `None` at the first page: a no-op that must not restart rendering.
    #[must_use]
    pub const fn previous(self) -> Option<Self> {
        match self.index.checked_sub(1) {
            Some(index) => self.pages.get(index),
            None => None,
        }
    }
}

/// Nonzero source dimensions. Unlike `Extent`, an axis may exceed 2048.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NaturalSize {
    width: u32,
    height: u32,
}

impl NaturalSize {
    /// One 8-bit RGBA buffer of this many pixels is 64 MiB.
    pub const MAX_PIXELS: u32 = 1 << 24;

    /// # Errors
    /// Refuses an empty axis or more than `MAX_PIXELS` pixels, including overflow.
    pub const fn new(width: u32, height: u32) -> Result<Self, Refusal> {
        match width.checked_mul(height) {
            Some(pixels) if pixels != 0 && pixels <= Self::MAX_PIXELS => Ok(Self { width, height }),
            _ => Err(Refusal::Dimensions),
        }
    }

    #[must_use]
    pub const fn width(self) -> u32 {
        self.width
    }

    #[must_use]
    pub const fn height(self) -> u32 {
        self.height
    }
}

impl From<Extent> for NaturalSize {
    /// Every extent is within `MAX_PIXELS`.
    fn from(extent: Extent) -> Self {
        Self {
            width: extent.width(),
            height: extent.height(),
        }
    }
}

/// No caller holds this flag, so it is never set.
static NEVER: AtomicBool = AtomicBool::new(false);

/// Cooperative cancellation. The host sets the flag for supersession and for
/// its own deadline; the library reads no clock.
#[derive(Clone, Copy, Debug)]
pub struct Cancel<'a>(&'a AtomicBool);

impl<'a> Cancel<'a> {
    #[must_use]
    pub const fn new(flag: &'a AtomicBool) -> Self {
        Self(flag)
    }

    /// The flag carries no data, so relaxed ordering suffices.
    #[must_use]
    pub fn is_cancelled(self) -> bool {
        self.0.load(Ordering::Relaxed)
    }

    #[cfg(any(feature = "decode", feature = "gif", feature = "apng"))]
    pub(crate) fn check(self) -> Result<(), Refusal> {
        #[cfg(test)]
        if trip::poll() {
            return Err(Refusal::Cancelled);
        }
        if self.is_cancelled() {
            Err(Refusal::Cancelled)
        } else {
            Ok(())
        }
    }
}

/// Test-only, per thread: count every poll, and refuse once a set number of
/// polls have passed, so a test can cancel at each poll in turn.
#[cfg(all(test, any(feature = "decode", feature = "gif", feature = "apng")))]
pub mod trip {
    use std::cell::Cell;

    thread_local! {
        static LEFT: Cell<Option<u64>> = const { Cell::new(None) };
        static POLLS: Cell<u64> = const { Cell::new(0) };
    }

    /// Refuse after `polls` more polls pass; `None` never refuses.
    #[cfg(any(feature = "gif", feature = "apng"))]
    pub fn arm(polls: Option<u64>) {
        LEFT.with(|left| left.set(polls));
    }

    /// Polls since the last call.
    #[cfg(any(feature = "gif", feature = "apng"))]
    pub fn take() -> u64 {
        POLLS.with(|polls| polls.replace(0))
    }

    pub(super) fn poll() -> bool {
        POLLS.with(|polls| polls.set(polls.get() + 1));
        LEFT.with(|left| match left.get() {
            Some(0) => true,
            Some(polls) => {
                left.set(Some(polls - 1));
                false
            }
            None => false,
        })
    }
}

impl Cancel<'static> {
    #[must_use]
    pub const fn never() -> Self {
        Self(&NEVER)
    }
}

/// Closed refusal taxonomy shared by every format. Messages carry no source data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Refusal {
    EncodedSize,
    /// Unrecognized signature.
    Format,
    /// Recognized, but no renderer on this path or outside the supported subset.
    Unsupported,
    Encrypted,
    /// Malformed content.
    Invalid,
    /// An axis or pixel count beyond the limits, or an empty `NaturalSize`
    /// requested directly. Codecs refuse an empty axis in a header as `Invalid`.
    Dimensions,
    /// A page or frame not of this source, or a document without pages.
    Page,
    /// A decoder or renderer resource limit.
    Exhausted,
    Cancelled,
    /// The backend failed or broke its own output contract.
    Backend,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::EncodedSize => "encoded source exceeds 8 MiB",
            Self::Format => "source format is not recognized",
            Self::Unsupported => "source format or content is not supported here",
            Self::Encrypted => "encrypted sources are not supported",
            Self::Invalid => "source content is malformed",
            Self::Dimensions => "source dimensions are empty or exceed the decoding limits",
            Self::Page => "the page or frame is not part of this source",
            Self::Exhausted => "a decoding or rendering resource limit was reached",
            Self::Cancelled => "rendering was cancelled",
            Self::Backend => "the rendering backend failed",
        })
    }
}
impl std::error::Error for Refusal {}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// `Pages` and `Page` mint only in-range pages and `next`/`previous` are
    /// exact inverses over the full `u32` domain.
    #[kani::proof]
    fn pages_navigation_invariants() {
        let count: u32 = kani::any();
        let index: u32 = kani::any();
        match Pages::new(count) {
            Err(err) => {
                assert_eq!(count, 0);
                assert_eq!(err, Refusal::Page);
            }
            Ok(pages) => {
                assert!(count >= 1);
                assert_eq!(pages.first().index(), 0);
                assert_eq!(pages.first().number(), 1);
                assert_eq!(pages.first().previous(), None);
                assert_eq!(pages.get(count - 1).unwrap().next(), None);
                match pages.get(index) {
                    Some(page) => {
                        assert!(index < count);
                        assert_eq!(page.index(), index);
                        assert_eq!(page.number(), index + 1);
                        match page.next() {
                            Some(next) => {
                                assert_eq!(next.index(), index + 1);
                                assert_eq!(next.previous(), Some(page));
                            }
                            None => assert_eq!(index + 1, count),
                        }
                        match page.previous() {
                            Some(prev) => {
                                assert_eq!(prev.index() + 1, index);
                                assert_eq!(prev.next(), Some(page));
                            }
                            None => assert_eq!(index, 0),
                        }
                    }
                    None => assert!(index >= count),
                }
            }
        }
    }

    /// Over arbitrary inputs of length `0..=21`, `Format::sniff` matches exact
    /// offset-zero headers for JPEG, PNG, GIF, PDF, and MP4 (both 32-bit and
    /// 64-bit `largesize` `ftyp` boxes) and is invariant to trailing bytes
    /// past the 20-byte prefix.
    #[kani::proof]
    fn format_sniff_head_and_signatures() {
        let buf: [u8; 21] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let slice = &buf[..len];
        let kind = Format::sniff(slice);
        if len < 3 {
            assert_eq!(kind, None);
        }
        let is_jpeg = len >= 3 && buf[0] == 0xFF && buf[1] == 0xD8 && buf[2] == 0xFF;
        let is_png = len >= 8
            && buf[0] == 0x89
            && buf[1] == b'P'
            && buf[2] == b'N'
            && buf[3] == b'G'
            && buf[4] == b'\r'
            && buf[5] == b'\n'
            && buf[6] == 0x1A
            && buf[7] == b'\n';
        let is_gif = len >= 6
            && buf[0] == b'G'
            && buf[1] == b'I'
            && buf[2] == b'F'
            && buf[3] == b'8'
            && (buf[4] == b'7' || buf[4] == b'9')
            && buf[5] == b'a';
        let is_pdf = len >= 5
            && buf[0] == b'%'
            && buf[1] == b'P'
            && buf[2] == b'D'
            && buf[3] == b'F'
            && buf[4] == b'-';
        let is_printable = |b: [u8; 4]| {
            (0x20..=0x7E).contains(&b[0])
                && (0x20..=0x7E).contains(&b[1])
                && (0x20..=0x7E).contains(&b[2])
                && (0x20..=0x7E).contains(&b[3])
        };
        let is_mp4_large = len >= 20
            && buf[4] == b'f'
            && buf[5] == b't'
            && buf[6] == b'y'
            && buf[7] == b'p'
            && u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]) == 1
            && {
                let large = u64::from_be_bytes([
                    buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
                ]);
                large >= 24
                    && large <= MAX_ENCODED_BYTES as u64
                    && large % 4 == 0
                    && is_printable([buf[16], buf[17], buf[18], buf[19]])
            };
        let is_mp4_std =
            len >= 12 && buf[4] == b'f' && buf[5] == b't' && buf[6] == b'y' && buf[7] == b'p' && {
                let size = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]);
                size >= 16
                    && u64::from(size) <= MAX_ENCODED_BYTES as u64
                    && size % 4 == 0
                    && is_printable([buf[8], buf[9], buf[10], buf[11]])
            };
        let is_mp4 = is_mp4_std || is_mp4_large;
        // Bounding `ftyp` size by `MAX_ENCODED_BYTES` makes all five offset-zero signatures
        // mutually disjoint by construction (`0xFFD8FF00 > 8 MiB`).
        assert!(!(is_jpeg && is_mp4));
        assert_eq!(kind == Some(Format::Jpeg), is_jpeg);
        assert_eq!(kind == Some(Format::Png), is_png);
        assert_eq!(kind == Some(Format::Gif), is_gif);
        assert_eq!(kind == Some(Format::Pdf), is_pdf);
        assert_eq!(kind == Some(Format::Mp4), is_mp4);
        assert_eq!(
            kind.is_some(),
            is_jpeg || is_png || is_gif || is_pdf || is_mp4
        );
        if len >= 20 {
            assert_eq!(Format::sniff(&buf[..20]), kind);
        }
        kani::cover!(kind == Some(Format::Jpeg));
        kani::cover!(kind == Some(Format::Png));
        kani::cover!(kind == Some(Format::Gif));
        kani::cover!(kind == Some(Format::Pdf));
        kani::cover!(is_mp4_std);
        kani::cover!(is_mp4_large);
        kani::cover!(kind.is_none());
    }
}
