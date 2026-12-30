use std::{
    io::Cursor,
    panic::{AssertUnwindSafe, catch_unwind},
};

use image::{
    ColorType, DynamicImage, ImageDecoder, ImageFormat, ImageReader, Limits, RgbaImage,
    metadata::Orientation,
};

use crate::{
    Cancel, Extent, Format, Light, NaturalSize, Raster, Refusal, Source, jpeg,
    resample::{self, Layout},
};

/// Budget for the decoded buffer, one 8-bit RGBA image of
/// `NaturalSize::MAX_PIXELS`, plus any whole-image JPEG coefficient planes.
const MAX_DECODE_ALLOC: u64 = 64 * 1024 * 1024;

/// Per-axis cap for stills, independent of any one codec's arithmetic.
/// zune-jpeg 0.5.15 rounds subsampled grayscale MCU counts as `(width + 7) / 8`
/// in `u16` (`src/mcu.rs:134`), which overflows near `u16::MAX`. The cap also
/// fits `i16`, and 16384 x 1024 still spans `NaturalSize::MAX_PIXELS`.
const MAX_AXIS: u32 = 1 << 14;

/// Oriented axis limits for `measure` and `decode`.
const STILL_LIMIT: (u32, u32) = (MAX_AXIS, MAX_AXIS);

/// A decoded still fitted to its bound, with the dimensions it was fitted from.
#[derive(Debug)]
pub struct Fitted {
    raster: Raster,
    natural: NaturalSize,
}

impl Fitted {
    #[must_use]
    pub const fn raster(&self) -> &Raster {
        &self.raster
    }

    /// Transfers the validated pixel allocation to a host image asset.
    #[must_use]
    pub fn into_raster(self) -> Raster {
        self.raster
    }

    /// Source dimensions after orientation, before fitting.
    #[must_use]
    pub const fn natural(&self) -> NaturalSize {
        self.natural
    }
}

/// Returns a still's size after orientation without decoding pixels. A
/// JPEG's preflight reads the whole input once, counting scan markers.
///
/// # Errors
/// Refuses exactly what `decode` refuses before pixel decoding: paged formats,
/// malformed headers, more than 1024 JPEG header segments or 100 JPEG scans,
/// an axis beyond 16384, sources beyond `NaturalSize::MAX_PIXELS`, a decoded
/// buffer plus any whole-image JPEG coefficient planes beyond 64 MiB, and a
/// codec panic as `Backend`.
pub fn measure(source: Source<'_>) -> Result<NaturalSize, Refusal> {
    header(source, STILL_LIMIT).map(|header| header.natural)
}

/// Decodes a still no larger than `bound` without resampling.
///
/// The bound holds for the oriented size, the size of the returned raster, and
/// is checked from headers before the pixel and memory budgets. Stored axes
/// are first held to the bound's longer axis, the most either can reach after
/// a quarter turn; a source whose stored size fits but whose oriented size
/// does not refuses as `Dimensions`, and one whose stored size does not fit
/// but whose oriented size does decodes. Within the bound, the output equals
/// `decode` with the same bound.
///
/// Precedence: a stored axis beyond the longer bound axis refuses as
/// `Dimensions` as soon as the JPEG frame header or PNG `IHDR` shows it,
/// whatever damage follows. Where only orientation decides, the codec must
/// first parse the remaining headers, so a damaged stream there refuses as
/// `Invalid`.
///
/// # Errors
/// Refuses a source beyond `bound` as `Dimensions`, and otherwise what
/// `decode` refuses.
pub fn decode_exact(
    source: Source<'_>,
    bound: Extent,
    cancel: Cancel<'_>,
) -> Result<Raster, Refusal> {
    cancel.check()?;
    let header = header(source, (bound.width(), bound.height()))?;
    let natural = header.natural;
    let exact = Extent::new(natural.width(), natural.height()).map_err(|_| Refusal::Backend)?;
    cancel.check()?;
    let decoder = header.decoder;
    let image = guarded(|| DynamicImage::from_decoder(decoder).map_err(|error| classify(&error)))?;
    cancel.check()?;
    finish(image, header.orientation, exact, natural, cancel).map(Fitted::into_raster)
}

/// Decodes a still and fits it within `bound`, never upscaling.
///
/// EXIF orientation is applied first; ICC conversion and animation are not
/// supported. A source within `bound` decodes exactly as without fitting.
///
/// `cancel` is checked between stages, before each source row a reduction
/// reads, and immediately before the result is built. The third-party pixel
/// decode itself is not preemptible. A flag set after the last check still
/// returns success; the host drops late results by its own correlation.
///
/// Every `measure` refusal precedes pixel decoding; a JPEG is scanned by our
/// own header walk before the codec sees it. The 64 MiB budget covers the
/// decoded buffer and, for a progressive or multi-scan JPEG, an upper bound on
/// the decoder's whole-image coefficient planes; other codec internals remain
/// outside it. Library-owned memory peaks, on a reduction, at the decoded
/// buffer plus the fitted raster (16 MiB) and one row of sums (64 KiB: 2048
/// columns of four `u64`); within the bound, at the typed decode (at most
/// 32 MiB) plus its RGBA8 conversion. A quarter turn then holds two RGBA8
/// rasters, the larger buffers already freed.
///
/// `Invalid` covers what the codec rejects. The image crate runs zune-jpeg
/// non-strict, so a JPEG it recovers from, such as a baseline stream cut short,
/// yields a raster with the missing remainder filled. A codec panic refuses as
/// `Backend` (see `guarded`).
///
/// # Errors
/// Refuses what `measure` refuses, pixel data the codec rejects, resource
/// limits, a codec panic, and cancellation.
pub fn decode(source: Source<'_>, bound: Extent, cancel: Cancel<'_>) -> Result<Fitted, Refusal> {
    decode_with_light(source, bound, Light::Encoded, cancel)
}

/// Like [`decode`], choosing the downscaling light space.
///
/// Averages premultiplied encoded sRGB (`Light::Encoded`) or exact 16-bit
/// linear light (`Light::Linear`). Sources already within `bound` are never
/// resampled, so both modes produce identical output there.
///
/// # Errors
/// Same as [`decode`].
pub fn decode_with_light(
    source: Source<'_>,
    bound: Extent,
    light: Light,
    cancel: Cancel<'_>,
) -> Result<Fitted, Refusal> {
    cancel.check()?;
    let Header {
        decoder,
        color,
        total,
        stored,
        natural,
        orientation,
        turned,
    } = header(source, STILL_LIMIT)?;
    let fit = bound.fit(natural);
    cancel.check()?;
    let image = if NaturalSize::from(fit) == natural {
        guarded(|| DynamicImage::from_decoder(decoder).map_err(|error| classify(&error)))?
    } else {
        // Reducing before orienting avoids a full-size copy and equals
        // orient-then-reduce, since area weights are exact.
        let layout = layout(color).ok_or(Refusal::Unsupported)?;
        let target = if turned {
            Extent::new(fit.height(), fit.width()).map_err(|_| Refusal::Backend)?
        } else {
            fit
        };
        let rgba = {
            let len = usize::try_from(total).map_err(|_| Refusal::Exhausted)?;
            let mut samples = vec![0; len];
            guarded(|| {
                decoder
                    .read_image(&mut samples)
                    .map_err(|error| classify(&error))
            })?;
            resample::reduce(&samples, layout, stored, target, light, || cancel.check())?
        };
        let reduced = RgbaImage::from_raw(target.width(), target.height(), rgba);
        DynamicImage::ImageRgba8(reduced.ok_or(Refusal::Backend)?)
    };
    cancel.check()?;
    finish(image, orientation, fit, natural, cancel)
}

/// Header facts shared by `measure`, `decode`, and `decode_exact`.
struct Header<D> {
    decoder: D,
    color: ColorType,
    total: u64,
    stored: NaturalSize,
    natural: NaturalSize,
    orientation: Orientation,
    turned: bool,
}

/// Every refusal that precedes pixel decoding, checked from headers alone.
/// `limit` bounds the oriented axes; stored axes are first held to its longer
/// axis, which no quarter turn can exceed. Orientation is read before the
/// memory budget, so an oversized source refuses as `Dimensions`.
fn header(
    source: Source<'_>,
    limit: (u32, u32),
) -> Result<Header<impl ImageDecoder + '_>, Refusal> {
    let longest = limit.0.max(limit.1);
    let (format, frame) = match source.format() {
        // Our structural limits precede the codec and bound its work; an
        // oversized frame refuses before anything after it is required.
        Format::Jpeg => match jpeg::preflight(source.bytes(), longest) {
            jpeg::Walk::Admitted(frame) => (ImageFormat::Jpeg, Some(frame)),
            jpeg::Walk::Oversized => return Err(Refusal::Dimensions),
            jpeg::Walk::NoFrame => return Err(Refusal::Invalid),
            jpeg::Walk::TooManySegments | jpeg::Walk::TooManyScans => {
                return Err(Refusal::Exhausted);
            }
        },
        Format::Png => (ImageFormat::Png, None),
        Format::Gif | Format::Pdf | Format::Mp4 => return Err(Refusal::Unsupported),
    };
    let mut reader = ImageReader::with_format(Cursor::new(source.bytes()), format);
    let mut limits = Limits::default();
    limits.max_image_width = Some(longest);
    limits.max_image_height = Some(longest);
    limits.max_alloc = Some(MAX_DECODE_ALLOC);
    reader.limits(limits);
    let (mut decoder, (width, height), color, total) = guarded(|| {
        let decoder = reader.into_decoder().map_err(|error| classify(&error))?;
        let (dimensions, color, total) = (
            decoder.dimensions(),
            decoder.color_type(),
            decoder.total_bytes(),
        );
        Ok((decoder, dimensions, color, total))
    })?;
    // Explicit, so the cap holds whether or not a codec honors `Limits`.
    if width > longest || height > longest {
        return Err(Refusal::Dimensions);
    }
    let stored = NaturalSize::new(width, height)?;
    let orientation = guarded(|| decoder.orientation().map_err(|error| classify(&error)))?;
    let turned = matches!(
        orientation,
        Orientation::Rotate90
            | Orientation::Rotate270
            | Orientation::Rotate90FlipH
            | Orientation::Rotate270FlipH
    );
    let natural = if turned {
        NaturalSize::new(height, width)?
    } else {
        stored
    };
    if natural.width() > limit.0 || natural.height() > limit.1 {
        return Err(Refusal::Dimensions);
    }
    let planes = frame.map_or(0, |frame| coefficient_planes(frame, width, height));
    if total.saturating_add(planes) > MAX_DECODE_ALLOC {
        return Err(Refusal::Exhausted);
    }
    Ok(Header {
        decoder,
        color,
        total,
        stored,
        natural,
        orientation,
        turned,
    })
}

/// Upper bound on the whole-image coefficient planes zune-jpeg 0.5.15 holds
/// beside its output: `i16` per sample (`mcu_prog.rs:101-106`; multi-scan
/// sequential, `mcu.rs:176-185`), counted as every component at full
/// resolution, each axis padded to the MCU grid. Sequential streams with every
/// component in the first scan hold one MCU row per component and an upsampler
/// row only (`mcu.rs:161-164`, `189-191`). The image crate never requests
/// single-channel output from multi-component input, so zune's taller variant
/// (`mcu_prog.rs:80-96`) does not arise.
fn coefficient_planes(frame: jpeg::Frame, width: u32, height: u32) -> u64 {
    if frame.sequential {
        return 0;
    }
    let padded =
        |axis: u32, factor: u8| u64::from(axis).next_multiple_of(8 * u64::from(factor.max(1)));
    2 * u64::from(frame.components.min(4))
        * padded(width, frame.h_max)
        * padded(height, frame.v_max)
}

/// Runs third-party codec code, refusing a panic that unwinds out of it as
/// `Backend`; the decoder and its buffers are dropped with the closure.
/// Only unwinding is contained: under `panic = "abort"` a codec panic still
/// aborts the process, and the panic hook still runs with the codec's message.
fn guarded<T>(codec: impl FnOnce() -> Result<T, Refusal>) -> Result<T, Refusal> {
    catch_unwind(AssertUnwindSafe(codec)).unwrap_or(Err(Refusal::Backend))
}

/// Converts to RGBA8, then orients, so the typed buffer is freed before a
/// quarter turn copies; orientation is a permutation, so the bytes match
/// orient-then-convert. Checks `cancel` immediately before building the
/// result, so a flag observed during finalization refuses it.
fn finish(
    image: DynamicImage,
    orientation: Orientation,
    fit: Extent,
    natural: NaturalSize,
    cancel: Cancel<'_>,
) -> Result<Fitted, Refusal> {
    let mut image = DynamicImage::ImageRgba8(image.into_rgba8());
    image.apply_orientation(orientation);
    let rgba = image.into_rgba8().into_raw();
    cancel.check()?;
    let raster = Raster::new(fit, rgba).map_err(|_| Refusal::Backend)?;
    Ok(Fitted { raster, natural })
}

const fn layout(color: ColorType) -> Option<Layout> {
    let (channels, wide) = match color {
        ColorType::L8 => (1, false),
        ColorType::La8 => (2, false),
        ColorType::Rgb8 => (3, false),
        ColorType::Rgba8 => (4, false),
        ColorType::L16 => (1, true),
        ColorType::La16 => (2, true),
        ColorType::Rgb16 => (3, true),
        ColorType::Rgba16 => (4, true),
        _ => return None,
    };
    Some(Layout { channels, wide })
}

fn classify(error: &image::ImageError) -> Refusal {
    match error {
        image::ImageError::Limits(limit) => match limit.kind() {
            image::error::LimitErrorKind::DimensionError => Refusal::Dimensions,
            _ => Refusal::Exhausted,
        },
        image::ImageError::Unsupported(_) => Refusal::Unsupported,
        _ => Refusal::Invalid,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicBool;

    use super::*;

    #[test]
    fn guard_refuses_a_codec_panic_as_backend() {
        assert_eq!(guarded(|| Ok(7)), Ok(7));
        assert_eq!(
            guarded(|| Err::<(), _>(Refusal::Invalid)),
            Err(Refusal::Invalid)
        );
        let panicked = guarded::<()>(|| panic!("codec"));
        assert_eq!(panicked, Err(Refusal::Backend));
    }

    #[test]
    fn finalization_checks_cancellation_last() {
        let image = DynamicImage::ImageRgba8(RgbaImage::new(2, 1));
        let extent = Extent::new(1, 2).unwrap();
        let natural = NaturalSize::from(extent);
        let flag = AtomicBool::new(true);
        let cancelled = finish(
            image.clone(),
            Orientation::Rotate90,
            extent,
            natural,
            Cancel::new(&flag),
        );
        assert_eq!(cancelled.unwrap_err(), Refusal::Cancelled);
        let fitted = finish(
            image,
            Orientation::Rotate90,
            extent,
            natural,
            Cancel::never(),
        );
        assert_eq!(fitted.unwrap().raster().extent(), extent);
    }
}
