//! Bounded ISO BMFF (MP4) container and track inspection.
//!
//! Operates strictly on an already-admitted [`Source`] slice with zero external
//! dependencies, no unsafe code, bounded box count, and bounded nesting depth.

use std::fmt;

use crate::{Format, NaturalSize, Refusal, Source};

/// Maximum number of ISO BMFF boxes visited across one MP4 inspection.
pub const MAX_MP4_BOXES: usize = 512;

/// Maximum container nesting depth permitted during MP4 inspection.
pub const MAX_MP4_DEPTH: usize = 12;

/// Maximum compatible brands retained from `ftyp`.
pub const MAX_COMPATIBLE_BRANDS: usize = 32;

/// Maximum tracks retained from `moov`.
pub const MAX_MP4_TRACKS: usize = 32;

/// Four-character ISO BMFF code (box type, brand, handler, or sample entry).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FourCc(pub [u8; 4]);

impl FourCc {
    /// Returns the raw four bytes.
    #[must_use]
    pub const fn bytes(self) -> [u8; 4] {
        self.0
    }

    /// Formats as printable ASCII, substituting `?` for non-printable bytes.
    #[must_use]
    pub fn display_ascii(self) -> String {
        self.0
            .iter()
            .map(|&b| {
                if (0x20..=0x7E).contains(&b) {
                    char::from(b)
                } else {
                    '?'
                }
            })
            .collect()
    }
}

impl fmt::Debug for FourCc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FourCc({:?})", self.display_ascii())
    }
}

impl fmt::Display for FourCc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.display_ascii())
    }
}

/// Summary of one top-level ISO BMFF box.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mp4BoxSummary {
    /// Box `FourCC` type (for example `ftyp`, `moov`, `mdat`, `free`).
    pub kind: FourCc,
    /// Byte offset from the start of the container.
    pub offset: u64,
    /// Total byte length including the box header.
    pub size: u64,
}

/// High-level track media kind derived from `hdlr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Mp4TrackKind {
    Video,
    Audio,
    Subtitle,
    Hint,
    Meta,
    Other(FourCc),
}

impl Mp4TrackKind {
    #[must_use]
    pub const fn from_handler(handler: FourCc) -> Self {
        match &handler.0 {
            b"vide" => Self::Video,
            b"soun" => Self::Audio,
            b"subt" | b"text" | b"sbtl" => Self::Subtitle,
            b"hint" => Self::Hint,
            b"meta" => Self::Meta,
            _ => Self::Other(handler),
        }
    }

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Video => "video",
            Self::Audio => "audio",
            Self::Subtitle => "subtitle",
            Self::Hint => "hint",
            Self::Meta => "meta",
            Self::Other(_) => "other",
        }
    }
}

/// Parsed summary of a single `trak` box inside `moov`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mp4TrackSummary {
    /// Track identifier from `tkhd`.
    pub track_id: u32,
    /// Media handler kind from `mdia/hdlr`.
    pub kind: Mp4TrackKind,
    /// First sample-entry `FourCC` from `stsd` (for example `avc1`, `hvc1`, `av01`, `mp4a`, `Opus`).
    pub codec: Option<FourCc>,
    /// Validated pixel dimensions for video tracks (from `tkhd` or `stsd`).
    pub dimensions: Option<NaturalSize>,
    /// Media timescale from `mdhd` (ticks per second).
    pub timescale: Option<u32>,
    /// Track duration in milliseconds derived from `mdhd`.
    pub duration_ms: Option<u64>,
    /// Total sample count from `stsz`.
    pub sample_count: u32,
    /// Sync/keyframe count from `stss` (`None` when no `stss` box is present).
    pub keyframe_count: Option<u32>,
    /// Estimated frame rate in milli-FPS (`sample_count * 1_000_000 / duration_ms`).
    pub estimated_fps_milli: Option<u32>,
}

/// Complete bounded summary of an inspected MP4 container.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mp4Summary {
    /// Major brand from the leading `ftyp` box.
    pub major_brand: FourCc,
    /// Minor version integer from `ftyp`.
    pub minor_version: u32,
    /// Compatible brands listed in `ftyp`.
    pub compatible_brands: Vec<FourCc>,
    /// Container timescale from `mvhd`.
    pub timescale: Option<u32>,
    /// Container duration in milliseconds derived from `mvhd`.
    pub duration_ms: Option<u64>,
    /// True when `moov` appears before the first `mdat` (progressive streaming / fast-start).
    pub fast_start: bool,
    /// True when any `moof` fragment box is present.
    pub fragmented: bool,
    /// Total encoded container bytes inspected.
    pub byte_len: usize,
    /// Top-level boxes encountered in file order.
    pub top_level_boxes: Vec<Mp4BoxSummary>,
    /// Parsed tracks from `moov`.
    pub tracks: Vec<Mp4TrackSummary>,
}

impl Mp4Summary {
    /// Returns the first video track, if any.
    #[must_use]
    pub fn primary_video_track(&self) -> Option<&Mp4TrackSummary> {
        self.tracks
            .iter()
            .find(|track| track.kind == Mp4TrackKind::Video)
    }

    /// Returns the first audio track, if any.
    #[must_use]
    pub fn primary_audio_track(&self) -> Option<&Mp4TrackSummary> {
        self.tracks
            .iter()
            .find(|track| track.kind == Mp4TrackKind::Audio)
    }
}

#[derive(Clone, Copy)]
struct BoxSlice<'a> {
    kind: FourCc,
    offset: usize,
    total_size: usize,
    payload: &'a [u8],
}

struct Budget {
    boxes_seen: usize,
}

impl Budget {
    const fn new() -> Self {
        Self { boxes_seen: 0 }
    }

    const fn tick(&mut self) -> Result<(), Refusal> {
        self.boxes_seen += 1;
        if self.boxes_seen > MAX_MP4_BOXES {
            Err(Refusal::Exhausted)
        } else {
            Ok(())
        }
    }
}

/// Inspects an admitted MP4 [`Source`] without decoding video frames.
///
/// ```
/// use kalos_display::{FourCc, Source, inspect_mp4};
///
/// let mut bytes = Vec::new();
/// bytes.extend_from_slice(&16_u32.to_be_bytes());
/// bytes.extend_from_slice(b"ftyp");
/// bytes.extend_from_slice(b"isom");
/// bytes.extend_from_slice(&0_u32.to_be_bytes());
///
/// let source = Source::admit(&bytes)?;
/// let summary = inspect_mp4(source)?;
/// assert_eq!(summary.major_brand, FourCc(*b"isom"));
/// assert_eq!(summary.top_level_boxes.len(), 1);
/// # Ok::<(), kalos_display::Refusal>(())
/// ```
///
/// # Errors
/// Refuses non-MP4 sources as [`Refusal::Unsupported`], truncated or malformed
/// box headers as [`Refusal::Invalid`], and containers exceeding
/// [`MAX_MP4_BOXES`], [`MAX_MP4_DEPTH`], or [`MAX_MP4_TRACKS`] as
/// [`Refusal::Exhausted`].
pub fn inspect_mp4(source: Source<'_>) -> Result<Mp4Summary, Refusal> {
    if source.format() != Format::Mp4 {
        return Err(Refusal::Unsupported);
    }
    let bytes = source.bytes();
    let mut budget = Budget::new();
    let top_boxes = parse_box_children(bytes, 0, 0, &mut budget)?;
    let Some(first) = top_boxes.first() else {
        return Err(Refusal::Invalid);
    };
    if first.kind.0 != *b"ftyp" {
        return Err(Refusal::Invalid);
    }
    let (major_brand, minor_version, compatible_brands) = parse_ftyp(first.payload)?;

    let mut moov_offset: Option<usize> = None;
    let mut first_mdat_offset: Option<usize> = None;
    let mut fragmented = false;
    let mut timescale: Option<u32> = None;
    let mut duration_ms: Option<u64> = None;
    let mut tracks = Vec::new();
    let mut top_level_boxes = Vec::with_capacity(top_boxes.len());

    for bx in top_boxes {
        top_level_boxes.push(Mp4BoxSummary {
            kind: bx.kind,
            offset: u64::try_from(bx.offset).map_err(|_| Refusal::Invalid)?,
            size: u64::try_from(bx.total_size).map_err(|_| Refusal::Invalid)?,
        });
        match &bx.kind.0 {
            b"moov" => {
                if moov_offset.is_some() {
                    return Err(Refusal::Invalid);
                }
                moov_offset = Some(bx.offset);
                parse_moov(
                    bx.payload,
                    1,
                    &mut budget,
                    &mut timescale,
                    &mut duration_ms,
                    &mut tracks,
                )?;
            }
            b"mdat" => {
                if first_mdat_offset.is_none() {
                    first_mdat_offset = Some(bx.offset);
                }
            }
            b"moof" => {
                fragmented = true;
            }
            _ => {}
        }
    }

    let fast_start = match (moov_offset, first_mdat_offset) {
        (Some(moov), Some(mdat)) => moov < mdat,
        (Some(_), None) => true,
        _ => false,
    };

    Ok(Mp4Summary {
        major_brand,
        minor_version,
        compatible_brands,
        timescale,
        duration_ms,
        fast_start,
        fragmented,
        byte_len: bytes.len(),
        top_level_boxes,
        tracks,
    })
}

fn parse_box_children<'a>(
    slice: &'a [u8],
    base_offset: usize,
    depth: usize,
    budget: &mut Budget,
) -> Result<Vec<BoxSlice<'a>>, Refusal> {
    if depth > MAX_MP4_DEPTH {
        return Err(Refusal::Exhausted);
    }
    let mut out = Vec::new();
    let mut cursor = 0usize;
    while cursor < slice.len() {
        budget.tick()?;
        let remaining = slice.len() - cursor;
        if remaining < 8 {
            return Err(Refusal::Invalid);
        }
        let size32 = read_be_u32(slice, cursor)?;
        let kind = FourCc([
            slice[cursor + 4],
            slice[cursor + 5],
            slice[cursor + 6],
            slice[cursor + 7],
        ]);
        let (header_len, box_size) = match size32 {
            0 => (8usize, remaining),
            1 => {
                if remaining < 16 {
                    return Err(Refusal::Invalid);
                }
                let size64 = read_be_u64(slice, cursor + 8)?;
                let sz = usize::try_from(size64).map_err(|_| Refusal::Invalid)?;
                if sz < 16 {
                    return Err(Refusal::Invalid);
                }
                (16usize, sz)
            }
            n => {
                let sz = usize::try_from(n).map_err(|_| Refusal::Invalid)?;
                if sz < 8 {
                    return Err(Refusal::Invalid);
                }
                (8usize, sz)
            }
        };
        let end = cursor.checked_add(box_size).ok_or(Refusal::Invalid)?;
        if end > slice.len() {
            return Err(Refusal::Invalid);
        }
        let payload = &slice[cursor + header_len..end];
        let abs_offset = base_offset.checked_add(cursor).ok_or(Refusal::Invalid)?;
        out.push(BoxSlice {
            kind,
            offset: abs_offset,
            total_size: box_size,
            payload,
        });
        cursor = end;
    }
    Ok(out)
}

fn parse_ftyp(payload: &[u8]) -> Result<(FourCc, u32, Vec<FourCc>), Refusal> {
    if payload.len() < 8 || !payload.len().is_multiple_of(4) {
        return Err(Refusal::Invalid);
    }
    let major = FourCc([payload[0], payload[1], payload[2], payload[3]]);
    let minor = read_be_u32(payload, 4)?;
    let mut compat = Vec::new();
    let mut offset = 8usize;
    while offset + 4 <= payload.len() && compat.len() < MAX_COMPATIBLE_BRANDS {
        compat.push(FourCc([
            payload[offset],
            payload[offset + 1],
            payload[offset + 2],
            payload[offset + 3],
        ]));
        offset += 4;
    }
    Ok((major, minor, compat))
}

fn parse_moov(
    payload: &[u8],
    depth: usize,
    budget: &mut Budget,
    out_timescale: &mut Option<u32>,
    out_duration_ms: &mut Option<u64>,
    tracks: &mut Vec<Mp4TrackSummary>,
) -> Result<(), Refusal> {
    let children = parse_box_children(payload, 0, depth, budget)?;
    for bx in children {
        match &bx.kind.0 {
            b"mvhd" => {
                if let Some((ts, dur_ms)) = parse_mvhd(bx.payload)? {
                    *out_timescale = Some(ts);
                    *out_duration_ms = Some(dur_ms);
                }
            }
            b"trak" => {
                if tracks.len() >= MAX_MP4_TRACKS {
                    return Err(Refusal::Exhausted);
                }
                if let Some(track) = parse_trak(bx.payload, depth + 1, budget)? {
                    tracks.push(track);
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn parse_mvhd(payload: &[u8]) -> Result<Option<(u32, u64)>, Refusal> {
    if payload.len() < 4 {
        return Err(Refusal::Invalid);
    }
    let version = payload[0];
    let (timescale, duration) = match version {
        0 => {
            if payload.len() < 20 {
                return Err(Refusal::Invalid);
            }
            (
                read_be_u32(payload, 12)?,
                u64::from(read_be_u32(payload, 16)?),
            )
        }
        1 => {
            if payload.len() < 32 {
                return Err(Refusal::Invalid);
            }
            (read_be_u32(payload, 20)?, read_be_u64(payload, 24)?)
        }
        _ => return Ok(None),
    };
    Ok(duration_millis(duration, timescale).map(|ms| (timescale, ms)))
}

fn parse_trak(
    payload: &[u8],
    depth: usize,
    budget: &mut Budget,
) -> Result<Option<Mp4TrackSummary>, Refusal> {
    let children = parse_box_children(payload, 0, depth, budget)?;
    let mut track_id: Option<u32> = None;
    let mut tkhd_dims: Option<NaturalSize> = None;
    let mut handler: Option<FourCc> = None;
    let mut mdhd_timescale: Option<u32> = None;
    let mut mdhd_duration_ms: Option<u64> = None;
    let mut codec: Option<FourCc> = None;
    let mut stsd_dims: Option<NaturalSize> = None;
    let mut sample_count: u32 = 0;
    let mut keyframe_count: Option<u32> = None;

    for bx in children {
        match &bx.kind.0 {
            b"tkhd" => {
                let (id, dims) = parse_tkhd(bx.payload)?;
                track_id = Some(id);
                tkhd_dims = dims;
            }
            b"mdia" => {
                for mdia_child in parse_box_children(bx.payload, 0, depth + 1, budget)? {
                    match &mdia_child.kind.0 {
                        b"mdhd" => {
                            if let Some((ts, dur_ms)) = parse_mdhd(mdia_child.payload)? {
                                mdhd_timescale = Some(ts);
                                mdhd_duration_ms = Some(dur_ms);
                            }
                        }
                        b"hdlr" => {
                            handler = parse_hdlr(mdia_child.payload)?;
                        }
                        b"minf" => {
                            for minf_child in
                                parse_box_children(mdia_child.payload, 0, depth + 2, budget)?
                            {
                                if &minf_child.kind.0 == b"stbl" {
                                    for stbl_child in parse_box_children(
                                        minf_child.payload,
                                        0,
                                        depth + 3,
                                        budget,
                                    )? {
                                        match &stbl_child.kind.0 {
                                            b"stsd" => {
                                                let (c, d) = parse_stsd(stbl_child.payload)?;
                                                codec = c;
                                                stsd_dims = d;
                                            }
                                            b"stsz" => {
                                                sample_count = parse_stsz(stbl_child.payload)?;
                                            }
                                            b"stss" => {
                                                keyframe_count =
                                                    Some(parse_stss(stbl_child.payload)?);
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let Some(id) = track_id else {
        return Ok(None);
    };
    let kind = handler.map_or(
        Mp4TrackKind::Other(FourCc(*b"unkn")),
        Mp4TrackKind::from_handler,
    );
    let dimensions = if kind == Mp4TrackKind::Video {
        stsd_dims.or(tkhd_dims)
    } else {
        None
    };
    let estimated_fps_milli = match (kind, mdhd_duration_ms) {
        (Mp4TrackKind::Video, Some(ms)) if ms > 0 && sample_count > 0 => {
            let num = u128::from(sample_count) * 1_000_000u128;
            let val = num / u128::from(ms);
            u32::try_from(val).ok()
        }
        _ => None,
    };

    Ok(Some(Mp4TrackSummary {
        track_id: id,
        kind,
        codec,
        dimensions,
        timescale: mdhd_timescale,
        duration_ms: mdhd_duration_ms,
        sample_count,
        keyframe_count,
        estimated_fps_milli,
    }))
}

fn parse_tkhd(payload: &[u8]) -> Result<(u32, Option<NaturalSize>), Refusal> {
    if payload.len() < 4 {
        return Err(Refusal::Invalid);
    }
    let version = payload[0];
    let (track_id, width_off) = match version {
        0 => {
            if payload.len() < 84 {
                return Err(Refusal::Invalid);
            }
            (read_be_u32(payload, 12)?, 76usize)
        }
        1 => {
            if payload.len() < 96 {
                return Err(Refusal::Invalid);
            }
            (read_be_u32(payload, 20)?, 88usize)
        }
        _ => return Err(Refusal::Invalid),
    };
    // Fixed-point 16.16 pixel dimensions in tkhd.
    let width = read_be_u32(payload, width_off)? >> 16;
    let height = read_be_u32(payload, width_off + 4)? >> 16;
    let dims = if width > 0 && height > 0 {
        NaturalSize::new(width, height).ok()
    } else {
        None
    };
    Ok((track_id, dims))
}

fn parse_mdhd(payload: &[u8]) -> Result<Option<(u32, u64)>, Refusal> {
    if payload.len() < 4 {
        return Err(Refusal::Invalid);
    }
    let version = payload[0];
    let (timescale, duration) = match version {
        0 => {
            if payload.len() < 20 {
                return Err(Refusal::Invalid);
            }
            (
                read_be_u32(payload, 12)?,
                u64::from(read_be_u32(payload, 16)?),
            )
        }
        1 => {
            if payload.len() < 32 {
                return Err(Refusal::Invalid);
            }
            (read_be_u32(payload, 20)?, read_be_u64(payload, 24)?)
        }
        _ => return Ok(None),
    };
    Ok(duration_millis(duration, timescale).map(|ms| (timescale, ms)))
}

const fn parse_hdlr(payload: &[u8]) -> Result<Option<FourCc>, Refusal> {
    // ISO/IEC 14496-12 HandlerBox: FullBox(4) + pre_defined(4) + handler_type(4) + reserved(12) = 24 bytes minimum.
    if payload.len() < 24 || payload[0] != 0 {
        return Err(Refusal::Invalid);
    }
    Ok(Some(FourCc([
        payload[8],
        payload[9],
        payload[10],
        payload[11],
    ])))
}

fn parse_stsd(payload: &[u8]) -> Result<(Option<FourCc>, Option<NaturalSize>), Refusal> {
    if payload.len() < 8 || payload[0] != 0 {
        return Err(Refusal::Invalid);
    }
    let entry_count = read_be_u32(payload, 4)?;
    if entry_count == 0 {
        return Ok((None, None));
    }
    if payload.len() < 16 {
        return Err(Refusal::Invalid);
    }
    let entry_size = usize::try_from(read_be_u32(payload, 8)?).map_err(|_| Refusal::Invalid)?;
    let entry_end = 8usize.checked_add(entry_size).ok_or(Refusal::Invalid)?;
    if entry_size < 16 || entry_end > payload.len() {
        return Err(Refusal::Invalid);
    }
    let entry = &payload[8..entry_end];
    let codec = FourCc([entry[4], entry[5], entry[6], entry[7]]);
    // VisualSampleEntry carries width/height as u16 at offsets 32 and 34 from the entry box start.
    let dims = if entry.len() >= 36 {
        let width = u32::from(u16::from_be_bytes([entry[32], entry[33]]));
        let height = u32::from(u16::from_be_bytes([entry[34], entry[35]]));
        if width > 0 && height > 0 {
            NaturalSize::new(width, height).ok()
        } else {
            None
        }
    } else {
        None
    };
    Ok((Some(codec), dims))
}

fn parse_stsz(payload: &[u8]) -> Result<u32, Refusal> {
    if payload.len() < 12 || payload[0] != 0 {
        return Err(Refusal::Invalid);
    }
    let sample_size = read_be_u32(payload, 4)?;
    let sample_count = read_be_u32(payload, 8)?;
    if sample_size == 0 {
        let required = u64::from(sample_count)
            .checked_mul(4)
            .and_then(|bytes| bytes.checked_add(12))
            .ok_or(Refusal::Invalid)?;
        if required > payload.len() as u64 {
            return Err(Refusal::Invalid);
        }
    }
    Ok(sample_count)
}

fn parse_stss(payload: &[u8]) -> Result<u32, Refusal> {
    if payload.len() < 8 || payload[0] != 0 {
        return Err(Refusal::Invalid);
    }
    let entry_count = read_be_u32(payload, 4)?;
    let required = u64::from(entry_count)
        .checked_mul(4)
        .and_then(|bytes| bytes.checked_add(8))
        .ok_or(Refusal::Invalid)?;
    if required > payload.len() as u64 {
        return Err(Refusal::Invalid);
    }
    Ok(entry_count)
}

fn duration_millis(duration: u64, timescale: u32) -> Option<u64> {
    if timescale == 0 {
        return None;
    }
    let millis = (u128::from(duration) * 1_000u128) / u128::from(timescale);
    u64::try_from(millis).ok()
}

fn read_be_u32(bytes: &[u8], offset: usize) -> Result<u32, Refusal> {
    let end = offset.checked_add(4).ok_or(Refusal::Invalid)?;
    let slice = bytes.get(offset..end).ok_or(Refusal::Invalid)?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| Refusal::Invalid)?;
    Ok(u32::from_be_bytes(arr))
}

fn read_be_u64(bytes: &[u8], offset: usize) -> Result<u64, Refusal> {
    let end = offset.checked_add(8).ok_or(Refusal::Invalid)?;
    let slice = bytes.get(offset..end).ok_or(Refusal::Invalid)?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| Refusal::Invalid)?;
    Ok(u64::from_be_bytes(arr))
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::Medium;

    fn make_box(kind: [u8; 4], payload: &[u8]) -> Vec<u8> {
        let total = u32::try_from(8 + payload.len()).expect("fixture box fits u32");
        let mut out = Vec::with_capacity(8 + payload.len());
        out.extend_from_slice(&total.to_be_bytes());
        out.extend_from_slice(&kind);
        out.extend_from_slice(payload);
        out
    }

    fn build_sample_mp4(width: u16, height: u16, duration_secs: u32, samples: u32) -> Vec<u8> {
        let mut ftyp_payload = Vec::new();
        ftyp_payload.extend_from_slice(b"isom");
        ftyp_payload.extend_from_slice(&512u32.to_be_bytes());
        ftyp_payload.extend_from_slice(b"isom");
        ftyp_payload.extend_from_slice(b"iso2");
        ftyp_payload.extend_from_slice(b"avc1");
        ftyp_payload.extend_from_slice(b"mp41");
        let ftyp_box = make_box(*b"ftyp", &ftyp_payload);

        let timescale: u32 = 1000;
        let duration = timescale * duration_secs;
        let mut movie_hdr_payload = vec![0u8; 100];
        movie_hdr_payload[12..16].copy_from_slice(&timescale.to_be_bytes());
        movie_hdr_payload[16..20].copy_from_slice(&duration.to_be_bytes());
        let movie_hdr_box = make_box(*b"mvhd", &movie_hdr_payload);

        let mut track_hdr_payload = vec![0u8; 84];
        track_hdr_payload[12..16].copy_from_slice(&1u32.to_be_bytes());
        track_hdr_payload[76..80].copy_from_slice(&(u32::from(width) << 16).to_be_bytes());
        track_hdr_payload[80..84].copy_from_slice(&(u32::from(height) << 16).to_be_bytes());
        let track_hdr_box = make_box(*b"tkhd", &track_hdr_payload);

        let mut media_hdr_payload = vec![0u8; 24];
        media_hdr_payload[12..16].copy_from_slice(&timescale.to_be_bytes());
        media_hdr_payload[16..20].copy_from_slice(&duration.to_be_bytes());
        let media_hdr_box = make_box(*b"mdhd", &media_hdr_payload);

        let mut handler_payload = vec![0u8; 24];
        handler_payload[8..12].copy_from_slice(b"vide");
        let handler_box = make_box(*b"hdlr", &handler_payload);

        let mut avc1_payload = vec![0u8; 78];
        avc1_payload[24..26].copy_from_slice(&width.to_be_bytes());
        avc1_payload[26..28].copy_from_slice(&height.to_be_bytes());
        let avc1_entry = make_box(*b"avc1", &avc1_payload);
        let mut sample_desc_payload = vec![0u8; 8];
        sample_desc_payload[4..8].copy_from_slice(&1u32.to_be_bytes());
        sample_desc_payload.extend_from_slice(&avc1_entry);
        let sample_desc_box = make_box(*b"stsd", &sample_desc_payload);

        let mut sample_sizes_payload = vec![0u8; 12];
        sample_sizes_payload[4..8].copy_from_slice(&1024u32.to_be_bytes());
        sample_sizes_payload[8..12].copy_from_slice(&samples.to_be_bytes());
        let sample_sizes_box = make_box(*b"stsz", &sample_sizes_payload);

        let mut sync_samples_payload = vec![0u8; 12];
        sync_samples_payload[4..8].copy_from_slice(&1u32.to_be_bytes());
        sync_samples_payload[8..12].copy_from_slice(&1u32.to_be_bytes());
        let sync_samples_box = make_box(*b"stss", &sync_samples_payload);

        let mut stbl_payload = Vec::new();
        stbl_payload.extend_from_slice(&sample_desc_box);
        stbl_payload.extend_from_slice(&sample_sizes_box);
        stbl_payload.extend_from_slice(&sync_samples_box);
        let stbl_box = make_box(*b"stbl", &stbl_payload);
        let minf_box = make_box(*b"minf", &stbl_box);

        let mut mdia_payload = Vec::new();
        mdia_payload.extend_from_slice(&media_hdr_box);
        mdia_payload.extend_from_slice(&handler_box);
        mdia_payload.extend_from_slice(&minf_box);
        let mdia_box = make_box(*b"mdia", &mdia_payload);

        let mut trak_payload = Vec::new();
        trak_payload.extend_from_slice(&track_hdr_box);
        trak_payload.extend_from_slice(&mdia_box);
        let trak_box = make_box(*b"trak", &trak_payload);

        let mut moov_payload = Vec::new();
        moov_payload.extend_from_slice(&movie_hdr_box);
        moov_payload.extend_from_slice(&trak_box);
        let moov_box = make_box(*b"moov", &moov_payload);

        let mdat_box = make_box(*b"mdat", &[0x00, 0x00, 0x00, 0x01, 0x67, 0x42, 0x00, 0x1E]);

        let mut file = Vec::new();
        file.extend_from_slice(&ftyp_box);
        file.extend_from_slice(&moov_box);
        file.extend_from_slice(&mdat_box);
        file
    }

    #[test]
    fn admits_and_inspects_valid_fast_start_mp4() {
        let bytes = build_sample_mp4(1280, 720, 4, 120);
        let source = Source::admit(&bytes).expect("valid mp4 must admit");
        assert_eq!(source.format(), Format::Mp4);
        assert_eq!(source.format().name(), "mp4");
        assert_eq!(source.format().medium(), Medium::Video);

        let summary = inspect_mp4(source).expect("sample mp4 must parse");
        assert_eq!(summary.major_brand, FourCc(*b"isom"));
        assert_eq!(summary.minor_version, 512);
        assert_eq!(summary.compatible_brands.len(), 4);
        assert_eq!(summary.duration_ms, Some(4_000));
        assert!(summary.fast_start);
        assert!(!summary.fragmented);
        assert_eq!(summary.top_level_boxes.len(), 3);

        let video = summary.primary_video_track().expect("video track");
        assert_eq!(video.track_id, 1);
        assert_eq!(video.codec, Some(FourCc(*b"avc1")));
        assert_eq!(video.dimensions, Some(NaturalSize::new(1280, 720).unwrap()));
        assert_eq!(video.sample_count, 120);
        assert_eq!(video.keyframe_count, Some(1));
        assert_eq!(video.estimated_fps_milli, Some(30_000));
    }

    #[test]
    fn refuses_non_mp4_source_and_truncated_box() {
        let pdf = Source::admit(b"%PDF-1.7").expect("pdf admits");
        assert_eq!(inspect_mp4(pdf), Err(Refusal::Unsupported));

        let mut truncated = build_sample_mp4(640, 360, 2, 60);
        truncated.truncate(truncated.len() - 3);
        let src = Source::admit(&truncated).expect("ftyp header still valid");
        assert_eq!(inspect_mp4(src), Err(Refusal::Invalid));
    }

    #[test]
    fn enforces_box_budget() {
        let mut ftyp_payload = Vec::new();
        ftyp_payload.extend_from_slice(b"isom");
        ftyp_payload.extend_from_slice(&0u32.to_be_bytes());
        let mut bytes = make_box(*b"ftyp", &ftyp_payload);
        let free_box = make_box(*b"free", &[]);
        for _ in 0..=MAX_MP4_BOXES {
            bytes.extend_from_slice(&free_box);
        }
        let src = Source::admit(&bytes).expect("admits under 8 MiB");
        assert_eq!(inspect_mp4(src), Err(Refusal::Exhausted));
    }

    proptest! {
        #[test]
        fn mp4_inspector_never_panics_on_arbitrary_bytes(data in proptest::collection::vec(any::<u8>(), 0..2048)) {
            if let Ok(source) = Source::admit(&data)
                && source.format() == Format::Mp4
            {
                let _ = inspect_mp4(source);
            }
        }
    }

    #[test]
    fn parse_stsd_refuses_u32_max_entry_size_and_truncated_nonzero_count() {
        // Nonzero entry_count with payload < 16 must refuse as Invalid (not silent Ok(None, None)).
        let mut truncated = vec![0u8; 12];
        truncated[4..8].copy_from_slice(&1u32.to_be_bytes());
        assert_eq!(parse_stsd(&truncated), Err(Refusal::Invalid));

        // entry_size near u32::MAX must refuse cleanly without 32-bit usize wrap.
        let mut wrap_attack = vec![0u8; 24];
        wrap_attack[4..8].copy_from_slice(&1u32.to_be_bytes());
        wrap_attack[8..12].copy_from_slice(&u32::MAX.to_be_bytes());
        wrap_attack[12..16].copy_from_slice(b"avc1");
        assert_eq!(parse_stsd(&wrap_attack), Err(Refusal::Invalid));

        // entry_count == 0 with valid version 0 is allowed.
        let empty = vec![0u8; 8];
        assert_eq!(parse_stsd(&empty), Ok((None, None)));

        // Nonzero FullBox version refuses as Invalid.
        let mut bad_version = vec![0u8; 8];
        bad_version[0] = 1;
        assert_eq!(parse_stsd(&bad_version), Err(Refusal::Invalid));
    }

    #[test]
    fn parse_stsz_and_stss_refuse_truncated_tables_and_allow_constant_sample_size() {
        // Variable-size stsz (sample_size == 0) claiming u32::MAX samples in 12 bytes refuses.
        let mut bad_sizes = vec![0u8; 12];
        bad_sizes[8..12].copy_from_slice(&u32::MAX.to_be_bytes());
        assert_eq!(parse_stsz(&bad_sizes), Err(Refusal::Invalid));

        // Variable-size stsz with 2 samples requires 12 + 8 = 20 bytes.
        let mut short_sizes = vec![0u8; 16];
        short_sizes[8..12].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(parse_stsz(&short_sizes), Err(Refusal::Invalid));
        let mut ok_var_sizes = vec![0u8; 20];
        ok_var_sizes[8..12].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(parse_stsz(&ok_var_sizes), Ok(2));

        // Constant-size stsz (sample_size > 0) needs only 12 bytes regardless of sample_count.
        let mut ok_const_sizes = vec![0u8; 12];
        ok_const_sizes[4..8].copy_from_slice(&512u32.to_be_bytes());
        ok_const_sizes[8..12].copy_from_slice(&1000u32.to_be_bytes());
        assert_eq!(parse_stsz(&ok_const_sizes), Ok(1000));

        // stss claiming u32::MAX keyframes in 8 bytes refuses.
        let mut bad_sync = vec![0u8; 8];
        bad_sync[4..8].copy_from_slice(&u32::MAX.to_be_bytes());
        assert_eq!(parse_stss(&bad_sync), Err(Refusal::Invalid));

        // stss with 2 keyframes requires 8 + 8 = 16 bytes.
        let mut short_sync = vec![0u8; 12];
        short_sync[4..8].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(parse_stss(&short_sync), Err(Refusal::Invalid));
        let mut ok_sync = vec![0u8; 16];
        ok_sync[4..8].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(parse_stss(&ok_sync), Ok(2));
    }

    #[test]
    fn refuses_duplicate_moov_boxes() {
        let mut ftyp_payload = Vec::new();
        ftyp_payload.extend_from_slice(b"isom");
        ftyp_payload.extend_from_slice(&0u32.to_be_bytes());
        let ftyp_box = make_box(*b"ftyp", &ftyp_payload);
        let moov_box = make_box(*b"moov", &[]);

        let mut dup = Vec::new();
        dup.extend_from_slice(&ftyp_box);
        dup.extend_from_slice(&moov_box);
        dup.extend_from_slice(&moov_box);
        let src = Source::admit(&dup).expect("valid ftyp admits");
        assert_eq!(inspect_mp4(src), Err(Refusal::Invalid));
    }

    #[test]
    fn admits_and_inspects_largesize_ftyp_box() {
        // 64-bit largesize ftyp: size32=1, kind="ftyp", size64=24, major="isom", minor=0.
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&1u32.to_be_bytes());
        bytes.extend_from_slice(b"ftyp");
        bytes.extend_from_slice(&24u64.to_be_bytes());
        bytes.extend_from_slice(b"isom");
        bytes.extend_from_slice(&0u32.to_be_bytes());
        let src = Source::admit(&bytes).expect("valid 64-bit largesize ftyp must admit");
        assert_eq!(src.format(), Format::Mp4);
        let summary = inspect_mp4(src).expect("valid largesize ftyp must parse");
        assert_eq!(summary.major_brand, FourCc(*b"isom"));
        assert_eq!(summary.top_level_boxes.len(), 1);
        assert_eq!(summary.top_level_boxes[0].size, 24);
    }

    #[test]
    fn parse_hdlr_enforces_version_zero_and_24_byte_minimum() {
        // Truncated hdlr payloads below the 24-byte ISO/IEC 14496-12 minimum refuse.
        let mut len12 = vec![0u8; 12];
        len12[8..12].copy_from_slice(b"vide");
        assert_eq!(parse_hdlr(&len12), Err(Refusal::Invalid));

        let mut len23 = vec![0u8; 23];
        len23[8..12].copy_from_slice(b"vide");
        assert_eq!(parse_hdlr(&len23), Err(Refusal::Invalid));

        // Nonzero FullBox version refuses even with >= 24 bytes.
        let mut bad_version = vec![0u8; 24];
        bad_version[0] = 1;
        bad_version[8..12].copy_from_slice(b"vide");
        assert_eq!(parse_hdlr(&bad_version), Err(Refusal::Invalid));

        // Valid version 0 and >= 24 bytes parses the handler FourCC.
        let mut ok = vec![0u8; 24];
        ok[8..12].copy_from_slice(b"vide");
        assert_eq!(parse_hdlr(&ok), Ok(Some(FourCc(*b"vide"))));
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Across arbitrary slices up to 44 bytes (reaching `VisualSampleEntry`
    /// width/height at offsets 32..36 inside the sample entry), `parse_stsd`
    /// never panics or overflows (including near-`u32::MAX` `entry_size` on
    /// 32-bit targets), rejects nonzero `entry_count` with fewer than 16 bytes,
    /// and admits only version 0 with in-bounds entries.
    #[kani::proof]
    fn mp4_parse_stsd_bounds_no_overflow() {
        let buf: [u8; 44] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let payload = &buf[..len];
        let result = parse_stsd(payload);
        match result {
            Ok((codec, dims)) => {
                assert!(len >= 8);
                assert_eq!(buf[0], 0);
                let count = u32::from_be_bytes([buf[4], buf[5], buf[6], buf[7]]);
                if count == 0 {
                    assert_eq!(codec, None);
                    assert_eq!(dims, None);
                } else {
                    assert!(len >= 16);
                    let entry_size = u32::from_be_bytes([buf[8], buf[9], buf[10], buf[11]]);
                    assert!(entry_size >= 16);
                    assert!(u64::from(entry_size) + 8 <= len as u64);
                    assert!(codec.is_some());
                }
            }
            Err(err) => assert_eq!(err, Refusal::Invalid),
        }
        kani::cover!(matches!(result, Ok((None, None))));
        kani::cover!(matches!(result, Ok((Some(_), None))));
        kani::cover!(matches!(result, Ok((Some(_), Some(_)))));
        kani::cover!(result == Err(Refusal::Invalid));
    }

    /// Across arbitrary slices up to 24 bytes, `parse_stsz` and `parse_stss`
    /// never panic or overflow and enforce exact table-length bounds against
    /// `payload.len()`.
    #[kani::proof]
    fn mp4_parse_stsz_and_stss_table_bounds() {
        let buf: [u8; 24] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let payload = &buf[..len];

        let stsz_res = parse_stsz(payload);
        match stsz_res {
            Ok(sample_count) => {
                assert!(len >= 12);
                assert_eq!(buf[0], 0);
                let sample_size = u32::from_be_bytes([buf[4], buf[5], buf[6], buf[7]]);
                if sample_size == 0 {
                    assert!(u64::from(sample_count) * 4 + 12 <= len as u64);
                }
            }
            Err(err) => assert_eq!(err, Refusal::Invalid),
        }
        kani::cover!(
            stsz_res.is_ok()
                && len >= 12
                && u32::from_be_bytes([buf[4], buf[5], buf[6], buf[7]]) == 0
        );
        kani::cover!(
            stsz_res.is_ok()
                && len >= 12
                && u32::from_be_bytes([buf[4], buf[5], buf[6], buf[7]]) > 0
        );
        kani::cover!(stsz_res == Err(Refusal::Invalid));

        let stss_res = parse_stss(payload);
        match stss_res {
            Ok(entry_count) => {
                assert!(len >= 8);
                assert_eq!(buf[0], 0);
                assert!(u64::from(entry_count) * 4 + 8 <= len as u64);
            }
            Err(err) => assert_eq!(err, Refusal::Invalid),
        }
        kani::cover!(matches!(stss_res, Ok(count) if count > 0));
        kani::cover!(stss_res == Err(Refusal::Invalid));
    }

    /// Across arbitrary slices up to 32 bytes and depths `0..=MAX_MP4_DEPTH + 1`,
    /// `parse_box_children` terminates without panic or overflow, partitions
    /// `0..len` contiguously on `Ok`, and covers `size == 0`, `size == 1`
    /// (`largesize`), `size < 8`, `size > len`, multi-box iteration, and depth
    /// exhaustion.
    #[kani::proof]
    #[kani::unwind(6)]
    fn mp4_parse_box_children_bounds() {
        let buf: [u8; 32] = kani::any();
        let len: usize = kani::any();
        let depth: usize = kani::any();
        kani::assume(len <= buf.len());
        kani::assume(depth <= MAX_MP4_DEPTH + 1);

        let mut budget = Budget::new();
        let result = parse_box_children(&buf[..len], 0, depth, &mut budget);
        match &result {
            Ok(boxes) => {
                assert!(depth <= MAX_MP4_DEPTH);
                assert_eq!(boxes.len(), budget.boxes_seen);
                let mut cursor = 0usize;
                for bx in boxes {
                    assert_eq!(bx.offset, cursor);
                    assert!(bx.total_size >= 8);
                    assert!(bx.payload.len() <= bx.total_size - 8);
                    cursor += bx.total_size;
                }
                assert_eq!(cursor, len);
            }
            Err(err) => {
                if depth > MAX_MP4_DEPTH {
                    assert_eq!(*err, Refusal::Exhausted);
                } else {
                    assert!(*err == Refusal::Invalid || *err == Refusal::Exhausted);
                }
            }
        }
        let first_size = if len >= 8 {
            Some(u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]))
        } else {
            None
        };
        kani::cover!(result.is_ok() && first_size == Some(0));
        kani::cover!(result.is_ok() && first_size == Some(1));
        kani::cover!(
            matches!(result, Err(Refusal::Invalid))
                && matches!(first_size, Some(size) if (2..8).contains(&size))
        );
        kani::cover!(
            matches!(result, Err(Refusal::Invalid))
                && matches!(first_size, Some(size) if (size as usize) > len)
        );
        kani::cover!(matches!(&result, Ok(boxes) if boxes.len() >= 2));
        kani::cover!(matches!(result, Err(Refusal::Exhausted)));
    }

    /// Across arbitrary `ftyp` payloads up to 28 bytes (covering 0..=5
    /// compatible brands, including `len >= 24`), `parse_ftyp` never panics or
    /// overflows and extracts exact major brand, minor version, and compatible
    /// brand entries.
    #[kani::proof]
    #[kani::unwind(8)]
    fn mp4_parse_ftyp_compatible_brands() {
        let buf: [u8; 28] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());

        let result = parse_ftyp(&buf[..len]);
        match &result {
            Ok((major, minor, compat)) => {
                assert!(len >= 8 && len % 4 == 0);
                assert_eq!(major.0, [buf[0], buf[1], buf[2], buf[3]]);
                assert_eq!(*minor, u32::from_be_bytes([buf[4], buf[5], buf[6], buf[7]]));
                let expected = (len - 8) / 4;
                assert_eq!(compat.len(), expected.min(MAX_COMPATIBLE_BRANDS));
                for (i, brand) in compat.iter().enumerate() {
                    let off = 8 + 4 * i;
                    assert_eq!(
                        brand.0,
                        [buf[off], buf[off + 1], buf[off + 2], buf[off + 3]]
                    );
                }
            }
            Err(err) => {
                assert_eq!(*err, Refusal::Invalid);
                assert!(len < 8 || len % 4 != 0);
            }
        }
        kani::cover!(matches!(&result, Ok((_, _, compat)) if compat.is_empty()));
        kani::cover!(matches!(&result, Ok((_, _, compat)) if compat.len() >= 2 && len >= 24));
        kani::cover!(result.is_err() && len < 8);
        kani::cover!(result.is_err() && len >= 8 && len % 4 != 0);
    }
}
