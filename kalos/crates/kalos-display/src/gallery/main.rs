use std::{
    error::Error,
    ffi::OsString,
    fs::{self, File},
    io::{Read as _, Write as _},
    path::{Path, PathBuf},
    process::ExitCode,
};

use kalos_display::{
    Cancel, Extent, MAX_ENCODED_BYTES, Mode, RasterError, Refusal, Renderer, Source, decode_exact,
};

mod publication;

const USAGE: &str = "usage: kalos-gallery IMAGE NEW_OUTPUT_DIRECTORY [--crop X,Y,WIDTH,HEIGHT] ...\n\
Renders eight trusted GPU modes and an offline comparison gallery.\n\
JPEG/PNG only, at most 8 MiB and 2048 pixels per axis. At most three crops.\n\
The output directory must not exist. Partial failures leave evidence without an index.html.";
const INDEX: &str = include_str!("index.html");
const MAX_CROPS: usize = 3;
/// Longest side of every render.
const RENDER_EDGE: u32 = 720;
/// Contact-sheet cell edge and width in cells; rows follow `Mode::ALL`, so no mode is clipped.
const TILE: u32 = 360;
const COLUMNS: u32 = 4;

struct Crop {
    x: u32,
    y: u32,
    extent: Extent,
}
struct Invocation {
    input: PathBuf,
    output: PathBuf,
    crops: Vec<Crop>,
}

fn main() -> ExitCode {
    match run(std::env::args_os().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("kalos-gallery: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: Vec<OsString>) -> Result<(), Box<dyn Error>> {
    if args.is_empty() || args == [OsString::from("--help")] {
        println!("{USAGE}");
        return Ok(());
    }
    let invocation = parse(args)?;
    let mut encoded = Vec::new();
    let _ = open_regular(&invocation.input)?
        .take((MAX_ENCODED_BYTES + 1) as u64)
        .read_to_end(&mut encoded)?;
    // The gallery renders the complete source, never a reduction of it, so
    // larger sources are refused from headers before any pixel decode.
    let bound = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS)?;
    let raster = match decode_exact(Source::admit(&encoded)?, bound, Cancel::never()) {
        Err(Refusal::Dimensions) => return Err("input exceeds 2048 pixels per axis".into()),
        decoded => decoded?,
    };
    let mut views = vec![raster.view()];
    for crop in invocation.crops {
        views.push(raster.view().crop(crop.x, crop.y, crop.extent)?);
    }
    let mut gpu = futures_lite::future::block_on(Renderer::new())?;
    fs::create_dir(&invocation.output)?;
    let rows = u32::try_from(Mode::ALL.len())?.div_ceil(COLUMNS);
    let mut sheet = image::RgbaImage::new(COLUMNS * TILE, rows * TILE);
    for (study, view) in views.iter().copied().enumerate() {
        let extent = fitted(view.extent(), RENDER_EDGE)?;
        let tile = fitted(view.extent(), TILE)?;
        for (index, mode) in (0_u32..).zip(Mode::ALL) {
            let frame = image::RgbaImage::from_raw(
                extent.width(),
                extent.height(),
                gpu.render(view, extent, mode)?.into_rgba(),
            )
            .ok_or("render does not match its extent")?;
            let path = invocation
                .output
                .join(format!("{study}-{}.png", mode.name()));
            write_png(&path, &frame)?;
            if study == 0 {
                let column = (index % COLUMNS) * TILE + (TILE - tile.width()) / 2;
                let row = (index / COLUMNS) * TILE + (TILE - tile.height()) / 2;
                let thumbnail = contact_tile(frame, tile);
                image::imageops::replace(&mut sheet, &thumbnail, column.into(), row.into());
            }
            println!("rendered study {study}: {}", mode.name());
        }
    }
    write_png(&invocation.output.join("contact-sheet.png"), &sheet)?;
    // The index is the completion marker; filenames contain only host vocabulary.
    let html = INDEX.replace("__STUDY_COUNT__", &views.len().to_string());
    publication::publish_index(&invocation.output, html.as_bytes())?;
    println!(
        "gallery: {}",
        invocation.output.join("index.html").display()
    );
    Ok(())
}

/// Opens only a regular file. Unix opens are nonblocking, so a FIFO, even one
/// swapped in for the path, is rejected by its descriptor instead of waiting for
/// a writer. Nonblocking mode does not affect reads of regular files.
fn open_regular(path: &Path) -> Result<File, Box<dyn Error>> {
    let mut options = File::options();
    #[cfg(unix)]
    let _ = std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, libc::O_NONBLOCK);
    let file = options.read(true).open(path)?;
    if !file.metadata()?.is_file() {
        return Err("input must be a regular file".into());
    }
    Ok(file)
}

/// Encodes in memory, so the trailer is complete before an exclusively created
/// file receives the bytes; the file is synced before the index can publish.
fn write_png(path: &Path, frame: &image::RgbaImage) -> Result<(), Box<dyn Error>> {
    let mut png = Vec::new();
    image::ImageEncoder::write_image(
        image::codecs::png::PngEncoder::new(&mut png),
        frame,
        frame.width(),
        frame.height(),
        image::ExtendedColorType::Rgba8,
    )?;
    let mut file = File::create_new(path)?;
    file.write_all(&png)?;
    file.sync_all()?;
    Ok(())
}

/// Downscales straight-alpha pixels through premultiplied alpha, so transparent
/// texels cannot darken or tint visible edges.
fn contact_tile(mut frame: image::RgbaImage, tile: Extent) -> image::RgbaImage {
    for image::Rgba([r, g, b, a]) in frame.pixels_mut() {
        for channel in [r, g, b] {
            *channel = scale(*channel, *a, u8::MAX);
        }
    }
    let mut thumbnail = image::imageops::thumbnail(&frame, tile.width(), tile.height());
    for image::Rgba([r, g, b, a]) in thumbnail.pixels_mut() {
        for channel in [r, g, b] {
            *channel = if *a == 0 {
                0
            } else {
                scale(*channel, u8::MAX, *a)
            };
        }
    }
    thumbnail
}

/// `channel * numerator / denominator`, rounded and saturated. `denominator` is nonzero.
fn scale(channel: u8, numerator: u8, denominator: u8) -> u8 {
    let scaled = (u32::from(channel) * u32::from(numerator) + u32::from(denominator / 2))
        / u32::from(denominator);
    u8::try_from(scaled).unwrap_or(u8::MAX)
}

/// Scales `source` so its longest side is `edge`, preserving orientation and
/// aspect to within one pixel.
fn fitted(source: Extent, edge: u32) -> Result<Extent, RasterError> {
    let longest = source.width().max(source.height());
    Extent::new(
        (source.width() * edge / longest).max(1),
        (source.height() * edge / longest).max(1),
    )
}

fn parse(args: Vec<OsString>) -> Result<Invocation, Box<dyn Error>> {
    let mut args = args.into_iter();
    let input = PathBuf::from(args.next().ok_or(USAGE)?);
    let output = PathBuf::from(args.next().ok_or(USAGE)?);
    let mut crops = Vec::new();
    while let Some(option) = args.next() {
        if option != "--crop" {
            return Err(USAGE.into());
        }
        if crops.len() == MAX_CROPS {
            return Err(format!("at most {MAX_CROPS} crops").into());
        }
        let raw = args.next().ok_or("--crop requires X,Y,WIDTH,HEIGHT")?;
        let values = raw
            .to_str()
            .ok_or("crop must be ASCII integers")?
            .split(',')
            .map(str::parse::<u32>)
            .collect::<Result<Vec<_>, _>>()?;
        let [x, y, width, height] = values.as_slice() else {
            return Err("crop requires four integers".into());
        };
        crops.push(Crop {
            x: *x,
            y: *y,
            extent: Extent::new(*width, *height)?,
        });
    }
    Ok(Invocation {
        input,
        output,
        crops,
    })
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn args(values: &[&str]) -> Vec<OsString> {
        values.iter().map(OsString::from).collect()
    }

    #[test]
    fn accepts_at_most_three_crops() {
        let mut values = vec!["in.png", "out"];
        for _ in 0..MAX_CROPS {
            values.extend(["--crop", "1,2,3,4"]);
        }
        let invocation = parse(args(&values)).unwrap();
        assert_eq!(invocation.crops.len(), MAX_CROPS);
        let crop = &invocation.crops[0];
        assert_eq!((crop.x, crop.y), (1, 2));
        assert_eq!(crop.extent, Extent::new(3, 4).unwrap());
        values.extend(["--crop", "1,2,3,4"]);
        assert!(parse(args(&values)).is_err());
    }

    #[test]
    fn rejects_malformed_invocations() {
        for invalid in [
            &["in.png"][..],
            &["in.png", "out", "--crop"],
            &["in.png", "out", "--crop", "1,2,3"],
            &["in.png", "out", "--crop", "1,2,3,4,5"],
            &["in.png", "out", "--crop", "1,2,x,4"],
            &["in.png", "out", "--crop", "-1,2,3,4"],
            &["in.png", "out", "--crop", "1,2,0,4"],
            &["in.png", "out", "--crop", "1,2,2049,4"],
            &["in.png", "out", "--scale", "2"],
        ] {
            assert!(parse(args(invalid)).is_err(), "{invalid:?}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn paths_may_be_opaque_but_crops_must_be_text() {
        use std::os::unix::ffi::OsStringExt as _;

        let opaque = OsString::from_vec(vec![b'i', 0xff]);
        let invocation = parse(vec![opaque.clone(), opaque.clone()]).unwrap();
        assert_eq!(invocation.input.as_os_str(), opaque);
        assert_eq!(invocation.output.as_os_str(), opaque);
        let mut crop = args(&["in.png", "out", "--crop"]);
        crop.push(OsString::from_vec(vec![b'1', 0xff]));
        assert!(parse(crop).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn rejects_irregular_input_without_blocking() {
        let directory = tempfile::tempdir().unwrap();
        let fifo = directory.path().join("input");
        let made = std::process::Command::new("mkfifo").arg(&fifo).status();
        assert!(made.unwrap().success());
        let (sender, receiver) = std::sync::mpsc::channel();
        let _detached = std::thread::spawn(move || sender.send(open_regular(&fifo).is_err()));
        let timeout = std::time::Duration::from_secs(5);
        assert_eq!(receiver.recv_timeout(timeout), Ok(true));
        assert!(open_regular(directory.path()).is_err());
    }

    #[test]
    fn refuses_inputs_that_would_need_fitting() {
        let directory = tempfile::tempdir().unwrap();
        let input = directory.path().join("wide.png");
        let mut png = Vec::new();
        image::ImageEncoder::write_image(
            image::codecs::png::PngEncoder::new(&mut png),
            &[0; 2049 * 3],
            2049,
            1,
            image::ExtendedColorType::Rgb8,
        )
        .unwrap();
        // Truncated pixel data: a pixel decode would refuse it as malformed.
        let data = png.windows(4).position(|kind| kind == b"IDAT").unwrap() + 6;
        let damaged = png[..data].to_vec();
        let bound = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();
        let refusal =
            kalos_display::decode(Source::admit(&damaged).unwrap(), bound, Cancel::never());
        assert_eq!(refusal.unwrap_err(), Refusal::Invalid);
        // A 4096 x 4096 RGBA16 header: beyond the decode budget and the gallery's
        // axis limit; the axis limit is reported.
        let mut wide = Vec::new();
        image::ImageEncoder::write_image(
            image::codecs::png::PngEncoder::new(&mut wide),
            &[0; 8],
            1,
            1,
            image::ExtendedColorType::Rgba16,
        )
        .unwrap();
        wide[16..24].copy_from_slice(&[0, 0, 0x10, 0, 0, 0, 0x10, 0]);
        let crc = crc32(&wide[12..29]);
        wide[29..33].copy_from_slice(&crc.to_be_bytes());
        let budget = kalos_display::decode(Source::admit(&wide).unwrap(), bound, Cancel::never());
        assert_eq!(budget.unwrap_err(), Refusal::Exhausted);
        // A 4096-wide JPEG frame whose scan header is cut short.
        let mut jpeg = Vec::new();
        image::codecs::jpeg::JpegEncoder::new(&mut jpeg)
            .encode(&[90; 8 * 8 * 3], 8, 8, image::ExtendedColorType::Rgb8)
            .unwrap();
        let frame = jpeg
            .windows(2)
            .position(|pair| pair == [0xFF, 0xC0])
            .unwrap();
        jpeg[frame + 7..frame + 9].copy_from_slice(&4096_u16.to_be_bytes());
        let scan = jpeg
            .windows(2)
            .position(|pair| pair == [0xFF, 0xDA])
            .unwrap();
        jpeg.truncate(scan + 3);
        for (index, encoded) in [png, damaged, wide, jpeg].into_iter().enumerate() {
            fs::write(&input, encoded).unwrap();
            let output = directory.path().join(format!("gallery-{index}"));
            let error = run(vec![
                input.clone().into_os_string(),
                output.clone().into_os_string(),
            ]);
            assert_eq!(
                error.unwrap_err().to_string(),
                "input exceeds 2048 pixels per axis"
            );
            assert!(!output.exists());
        }
    }

    fn crc32(bytes: &[u8]) -> u32 {
        !bytes.iter().fold(u32::MAX, |crc, byte| {
            (0..8).fold(crc ^ u32::from(*byte), |crc, _| {
                (crc >> 1) ^ (0xEDB8_8320 & (crc & 1).wrapping_neg())
            })
        })
    }

    #[test]
    fn contact_tiles_neither_darken_nor_tint_translucent_edges() {
        let frame =
            image::RgbaImage::from_raw(2, 1, vec![255, 255, 255, 255, 255, 0, 0, 0]).unwrap();
        let image::Rgba([r, g, b, a]) =
            *contact_tile(frame, Extent::new(1, 1).unwrap()).get_pixel(0, 0);
        assert_eq!([r, g, b], [255; 3]);
        assert!((127..=128).contains(&a), "{a}");
    }

    #[test]
    fn index_lists_the_catalogue_in_order() {
        let mut rest = INDEX;
        for mode in Mode::ALL {
            let entry = format!("\"{}\",", mode.name());
            let at = rest
                .find(&entry)
                .unwrap_or_else(|| panic!("index.html lacks {entry}"));
            rest = &rest[at + entry.len()..];
        }
    }

    proptest! {
        #[test]
        fn fitting_preserves_aspect_within_bounds(
            width in 1..=Extent::MAX_AXIS,
            height in 1..=Extent::MAX_AXIS,
            edge in prop::sample::select(vec![TILE, RENDER_EDGE]),
        ) {
            let fit = fitted(Extent::new(width, height).unwrap(), edge).unwrap();
            prop_assert_eq!(fit.width().max(fit.height()), edge);
            prop_assert_eq!(fit.width() >= fit.height(), width >= height);
            let skew = (u64::from(fit.width()) * u64::from(height))
                .abs_diff(u64::from(fit.height()) * u64::from(width));
            prop_assert!(skew < u64::from(width.max(height)));
        }
    }
}
