#![cfg(feature = "decode")]

use std::{io::Cursor, sync::atomic::AtomicBool};

use image::{
    DynamicImage, ExtendedColorType, ImageDecoder as _, ImageEncoder as _, RgbaImage,
    metadata::Orientation,
};
use kalos_display::{
    Cancel, Extent, Fitted, Format, MAX_ENCODED_BYTES, Medium, NaturalSize, Raster, Refusal,
    Source, decode, decode_exact, measure,
};
use proptest::prelude::*;

fn max_bound() -> Extent {
    Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap()
}

fn fitted(encoded: &[u8], bound: Extent) -> Result<Fitted, Refusal> {
    decode(Source::admit(encoded)?, bound, Cancel::never())
}

fn decoded(encoded: &[u8]) -> Result<Raster, Refusal> {
    fitted(encoded, max_bound()).map(Fitted::into_raster)
}

fn measured(encoded: &[u8]) -> Result<NaturalSize, Refusal> {
    measure(Source::admit(encoded)?)
}

fn exact(encoded: &[u8], bound: Extent) -> Result<Raster, Refusal> {
    decode_exact(Source::admit(encoded)?, bound, Cancel::never())
}

fn encode_png(
    width: u32,
    height: u32,
    color: ExtendedColorType,
    pixels: &[u8],
    exif: Option<Vec<u8>>,
) -> Vec<u8> {
    let mut png = Vec::new();
    let mut encoder = image::codecs::png::PngEncoder::new(&mut png);
    if let Some(exif) = exif {
        encoder.set_exif_metadata(exif).unwrap();
    }
    encoder.write_image(pixels, width, height, color).unwrap();
    png
}

fn png(width: u32, height: u32, rgba: &[u8]) -> Vec<u8> {
    encode_png(width, height, ExtendedColorType::Rgba8, rgba, None)
}

/// A little-endian TIFF chunk holding only an orientation entry.
fn exif(orientation: u8) -> Vec<u8> {
    let mut chunk = b"II*\0\x08\0\0\0\x01\0\x12\x01\x03\0\x01\0\0\0".to_vec();
    chunk.extend([orientation, 0, 0, 0, 0, 0, 0, 0]);
    chunk
}

/// The decode pipeline before fitting existed.
fn unfitted_reference(encoded: &[u8]) -> Vec<u8> {
    let reader = image::ImageReader::new(Cursor::new(encoded))
        .with_guessed_format()
        .unwrap();
    let mut decoder = reader.into_decoder().unwrap();
    let orientation = decoder.orientation().unwrap();
    let mut image = DynamicImage::from_decoder(decoder).unwrap();
    image.apply_orientation(orientation);
    image.into_rgba8().into_raw()
}

/// A PNG header for `width` x `height` gray pixels whose image data is not zlib.
fn png_header(width: u32, height: u32) -> Vec<u8> {
    typed_png_header(width, height, 8, 0)
}

/// As `png_header`, with a PNG bit depth and color type.
fn typed_png_header(width: u32, height: u32, depth: u8, color: u8) -> Vec<u8> {
    let mut header = width.to_be_bytes().to_vec();
    header.extend(height.to_be_bytes());
    header.extend([depth, color, 0, 0, 0]);
    let mut encoded = b"\x89PNG\r\n\x1a\n".to_vec();
    for (kind, data) in [
        (b"IHDR", &header[..]),
        (b"IDAT", &[0xff; 2]),
        (b"IEND", &[]),
    ] {
        encoded.extend(u32::try_from(data.len()).unwrap().to_be_bytes());
        let start = encoded.len();
        encoded.extend(kind.iter().chain(data));
        let crc = crc32(&encoded[start..]);
        encoded.extend(crc.to_be_bytes());
    }
    encoded
}

fn baseline_jpeg(width: u32, height: u32, color: ExtendedColorType) -> Vec<u8> {
    let channels = u32::from(color.channel_count());
    let samples: Vec<u8> = (0..width * height * channels)
        .map(|index| u8::try_from(index * 37 % 251).unwrap())
        .collect();
    let mut jpeg = Vec::new();
    image::codecs::jpeg::JpegEncoder::new(&mut jpeg)
        .encode(&samples, width, height, color)
        .unwrap();
    jpeg
}

/// Rewrites an encoder-written frame header: its SOF marker, dimensions, and
/// every component's sampling factors.
fn patch_frame(jpeg: &mut [u8], marker: u8, (width, height): (u16, u16), sampling: u8) {
    let mut at = 2;
    while !(0xC0..=0xC2).contains(&jpeg[at + 1]) {
        at += 2 + usize::from(u16::from_be_bytes([jpeg[at + 2], jpeg[at + 3]]));
    }
    // Marker, length, precision, height, width, component count, then
    // (id, sampling, table) per component.
    jpeg[at + 1] = marker;
    jpeg[at + 5..at + 7].copy_from_slice(&height.to_be_bytes());
    jpeg[at + 7..at + 9].copy_from_slice(&width.to_be_bytes());
    for component in 0..usize::from(jpeg[at + 9]) {
        jpeg[at + 11 + 3 * component] = sampling;
    }
}

/// Header segments of an encoder-written JPEG before its first scan.
fn header_segments(jpeg: &[u8]) -> u32 {
    let (mut at, mut segments) = (2, 0);
    while jpeg[at + 1] != 0xDA {
        at += 2 + usize::from(u16::from_be_bytes([jpeg[at + 2], jpeg[at + 3]]));
        segments += 1;
    }
    segments
}

/// `jpeg` with `segments` extra marker segments of `payload` after its SOI.
fn padded_jpeg(jpeg: &[u8], marker: u8, payload: &[u8], segments: u32) -> Vec<u8> {
    let mut segment = vec![0xFF, marker];
    segment.extend(u16::try_from(payload.len() + 2).unwrap().to_be_bytes());
    segment.extend(payload);
    [&jpeg[..2], &segment.repeat(segments as usize), &jpeg[2..]].concat()
}

/// A progressive one-component frame with Adobe YCCK metadata: zune-jpeg
/// 0.5.15 accepts its headers, then switches it to three-component YCbCr
/// (`misc.rs:299-309`) and indexes the one component (`mcu_prog.rs:101-102`).
fn progressive_ycck(width: u16, height: u16) -> Vec<u8> {
    let mut jpeg = baseline_jpeg(8, 8, ExtendedColorType::L8);
    patch_frame(&mut jpeg, 0xC2, (width, height), 0x11);
    let scan = jpeg
        .windows(2)
        .position(|pair| pair == [0xFF, 0xDA])
        .unwrap();
    let adobe = b"\xFF\xEE\x00\x0EAdobe\x00\x64\x00\x00\x00\x00\x02";
    [&jpeg[..scan], &adobe[..], &jpeg[scan..]].concat()
}

fn scan_markers(bytes: &[u8]) -> usize {
    bytes
        .windows(2)
        .filter(|pair| *pair == [0xFF, 0xDA])
        .count()
}

/// The headers of an 8 x 8 RGB baseline stream before its first scan, as
/// `marker` at `width` x `height`, then `scans` and EOI.
fn scanned(marker: u8, (width, height): (u16, u16), scans: &[Vec<u8>]) -> Vec<u8> {
    let mut jpeg = baseline_jpeg(8, 8, ExtendedColorType::Rgb8);
    patch_frame(&mut jpeg, marker, (width, height), 0x11);
    let first = jpeg
        .windows(2)
        .position(|pair| pair == [0xFF, 0xDA])
        .unwrap();
    [&jpeg[..first], &scans.concat(), &b"\xFF\xD9"[..]].concat()
}

/// A scan header over `components` (id, table pair) with spectral band `band`.
fn scan_header(components: &[(u8, u8)], band: (u8, u8)) -> Vec<u8> {
    let count = u8::try_from(components.len()).unwrap();
    let mut header = vec![0xFF, 0xDA, 0, 6 + 2 * count, count];
    for (id, tables) in components {
        header.extend([*id, *tables]);
    }
    header.extend([band.0, band.1, 0]);
    header
}

fn crc32(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(u32::MAX, |crc, byte| {
        (0..8).fold(crc ^ u32::from(*byte), |crc, _| {
            (crc >> 1) ^ (0xEDB8_8320 & (crc & 1).wrapping_neg())
        })
    })
}

#[test]
fn png_preserves_rgba_and_jpeg_decodes() {
    let pixels = [12, 34, 56, 78, 90, 12, 34, 255];
    assert_eq!(decoded(&png(2, 1, &pixels)).unwrap().rgba(), pixels);
    let mut jpeg = Vec::new();
    image::codecs::jpeg::JpegEncoder::new(&mut jpeg)
        .encode(&[180, 120, 60], 1, 1, image::ExtendedColorType::Rgb8)
        .unwrap();
    let decoded = decoded(&jpeg).unwrap();
    assert_eq!(decoded.extent().width(), 1);
    assert_eq!(decoded.rgba()[3], 255);
}

#[test]
fn rejects_size_format_dimensions_and_truncation() {
    assert_eq!(
        decoded(&vec![0; MAX_ENCODED_BYTES + 1]).unwrap_err(),
        Refusal::EncodedSize
    );
    assert_eq!(decoded(b"BM6\0\0\0").unwrap_err(), Refusal::Format);
    // Recognized, but animated: `Animation` renders it, not `decode`.
    assert_eq!(decoded(b"GIF89a").unwrap_err(), Refusal::Unsupported);
    // Beyond 2048 pixels per axis now fits instead of refusing.
    let wide = fitted(&png(2049, 1, &vec![0; 2049 * 4]), max_bound()).unwrap();
    assert_eq!(wide.natural(), NaturalSize::new(2049, 1).unwrap());
    assert_eq!(wide.raster().extent(), Extent::new(2048, 1).unwrap());
    let valid = png(2, 2, &[255; 16]);
    assert_eq!(
        decoded(&valid[..valid.len() / 2]).unwrap_err(),
        Refusal::Invalid
    );
}

#[test]
fn photo_beyond_the_bound_decodes_and_fits() {
    let (width, height) = (4032, 3024);
    let row: Vec<u8> = (0..width)
        .flat_map(|x| {
            if x < width / 2 {
                [200, 0, 0]
            } else {
                [0, 0, 200]
            }
        })
        .collect();
    let encoded = encode_png(
        width,
        height,
        ExtendedColorType::Rgb8,
        &row.repeat(height as usize),
        None,
    );
    assert!(encoded.len() <= MAX_ENCODED_BYTES);
    let fitted = fitted(&encoded, max_bound()).unwrap();
    let natural = NaturalSize::new(width, height).unwrap();
    assert_eq!(fitted.natural(), natural);
    let extent = fitted.raster().extent();
    assert_eq!(extent, max_bound().fit(natural));
    assert_eq!(extent, Extent::new(2048, 1536).unwrap());
    // The color edge falls exactly on an output column edge.
    for (index, pixel) in fitted.raster().rgba().as_chunks::<4>().0.iter().enumerate() {
        let left = index % 2048 < 1024;
        assert_eq!(
            *pixel,
            if left {
                [200, 0, 0, 255]
            } else {
                [0, 0, 200, 255]
            }
        );
    }
}

#[test]
fn within_bound_jpeg_matches_the_unfitted_pipeline() {
    let rgb: Vec<u8> = (0..37 * 23 * 3_u32)
        .map(|index| u8::try_from(index * 7 % 251).unwrap())
        .collect();
    let mut jpeg = Vec::new();
    let mut encoder = image::codecs::jpeg::JpegEncoder::new(&mut jpeg);
    encoder.set_exif_metadata(exif(6)).unwrap();
    encoder
        .write_image(&rgb, 37, 23, ExtendedColorType::Rgb8)
        .unwrap();
    let fitted = fitted(&jpeg, Extent::new(23, 37).unwrap()).unwrap();
    assert_eq!(fitted.natural(), NaturalSize::new(23, 37).unwrap());
    assert_eq!(fitted.raster().rgba(), unfitted_reference(&jpeg));
}

#[test]
fn sources_beyond_max_pixels_refuse_before_decoding() {
    // The same undecodable image data is reached only within the pixel cap.
    assert_eq!(
        fitted(&png_header(4096, 4096), max_bound()).unwrap_err(),
        Refusal::Invalid
    );
    assert_eq!(
        fitted(&png_header(4097, 4096), max_bound()).unwrap_err(),
        Refusal::Dimensions
    );
    let axis = NaturalSize::MAX_PIXELS + 1;
    assert_eq!(
        fitted(&png_header(axis, 1), max_bound()).unwrap_err(),
        Refusal::Dimensions
    );
}

#[test]
fn axis_cap_refuses_from_the_header() {
    let admitted = NaturalSize::new(16384, 1024).unwrap();
    assert_eq!(measured(&png_header(16384, 1024)), Ok(admitted));
    for header in [png_header(16385, 1), png_header(1, 16385)] {
        assert_eq!(measured(&header), Err(Refusal::Dimensions));
        assert_eq!(
            fitted(&header, max_bound()).unwrap_err(),
            Refusal::Dimensions
        );
    }
    let mut jpeg = baseline_jpeg(8, 8, ExtendedColorType::L8);
    patch_frame(&mut jpeg, 0xC0, (16384, 8), 0x11);
    assert_eq!(measured(&jpeg), Ok(NaturalSize::new(16384, 8).unwrap()));
    patch_frame(&mut jpeg, 0xC0, (16385, 8), 0x11);
    assert_eq!(measured(&jpeg), Err(Refusal::Dimensions));
    assert_eq!(fitted(&jpeg, max_bound()).unwrap_err(), Refusal::Dimensions);
}

#[test]
fn subsampled_grayscale_jpeg_decodes_at_the_cap_and_refuses_beyond_it() {
    // zune-jpeg rounds this layout's MCU counts in `u16`; at 65535 pixels wide
    // its pixel decode overflowed. The header is now refused first.
    let mut wide = baseline_jpeg(8, 8, ExtendedColorType::L8);
    patch_frame(&mut wide, 0xC0, (u16::MAX, 8), 0x22);
    assert_eq!(fitted(&wide, max_bound()).unwrap_err(), Refusal::Dimensions);
    let mut capped = baseline_jpeg(16384, 8, ExtendedColorType::L8);
    patch_frame(&mut capped, 0xC0, (16384, 8), 0x22);
    let fitted = fitted(&capped, max_bound()).unwrap();
    assert_eq!(fitted.natural(), NaturalSize::new(16384, 8).unwrap());
    assert_eq!(fitted.raster().extent(), Extent::new(2048, 1).unwrap());
}

#[test]
fn whole_image_jpeg_coefficients_count_against_the_budget() {
    // Valid header, invalid scan data: every refusal precedes pixel decoding.
    let rgb = ExtendedColorType::Rgb8;
    let mut header = baseline_jpeg(8, 8, rgb);
    patch_frame(&mut header, 0xC2, (4096, 4096), 0x11);
    assert_eq!(measured(&header), Err(Refusal::Exhausted));
    assert_eq!(
        fitted(&header, max_bound()).unwrap_err(),
        Refusal::Exhausted
    );
    patch_frame(&mut header, 0xC0, (4096, 4096), 0x11);
    assert_eq!(measured(&header), Ok(NaturalSize::new(4096, 4096).unwrap()));
    // Progressive 4:4:4 RGB costs 3 output bytes per pixel and 6 coefficient
    // bytes per padded pixel; 1817 rows pad to 1824.
    patch_frame(&mut header, 0xC2, (4096, 1816), 0x11);
    assert_eq!(measured(&header), Ok(NaturalSize::new(4096, 1816).unwrap()));
    patch_frame(&mut header, 0xC2, (4096, 1817), 0x11);
    assert_eq!(measured(&header), Err(Refusal::Exhausted));
    let mut small = baseline_jpeg(64, 64, rgb);
    patch_frame(&mut small, 0xC2, (64, 64), 0x11);
    assert_eq!(measured(&small), Ok(NaturalSize::new(64, 64).unwrap()));
    assert_ne!(fitted(&small, max_bound()).err(), Some(Refusal::Exhausted));
}

#[test]
fn app0_length_quirk_matches_the_codec() {
    // The codec consumes 5 bytes of an APP0 longer than 5, swallowing the
    // frame marker's 0xFF here; the budget scan mirrors that.
    let jpeg = baseline_jpeg(8, 8, ExtendedColorType::Rgb8);
    let frame = jpeg
        .windows(2)
        .position(|pair| pair == [0xFF, 0xC0])
        .unwrap();
    let short = [&b"\xFF\xD8\xFF\xE0\x00\x06abcd"[..], &jpeg[frame..]].concat();
    assert_eq!(measured(&short), Err(Refusal::Invalid));
    let padded = [&b"\xFF\xD8\xFF\xE0\x00\x07abcde"[..], &jpeg[frame..]].concat();
    assert_eq!(measured(&padded), Ok(NaturalSize::new(8, 8).unwrap()));
}

#[test]
fn decoded_buffer_cap_is_exact() {
    // 16-bit RGBA: 4096 x 2048 is exactly 64 MiB.
    assert_eq!(
        measured(&typed_png_header(4096, 2048, 16, 6)),
        Ok(NaturalSize::new(4096, 2048).unwrap())
    );
    let over = typed_png_header(4096, 2049, 16, 6);
    assert_eq!(measured(&over), Err(Refusal::Exhausted));
    assert_eq!(fitted(&over, max_bound()).unwrap_err(), Refusal::Exhausted);
}

#[test]
fn exact_decoding_refuses_oversized_headers_as_dimensions() {
    // 4096 x 4096 RGBA16 overruns the decode budget too; the bound comes first.
    let header = typed_png_header(4096, 4096, 16, 6);
    assert_eq!(
        exact(&header, max_bound()).unwrap_err(),
        Refusal::Dimensions
    );
    assert_eq!(measured(&header), Err(Refusal::Exhausted));
    assert_eq!(
        fitted(&header, max_bound()).unwrap_err(),
        Refusal::Exhausted
    );
    assert_eq!(
        exact(&png_header(2049, 1), max_bound()).unwrap_err(),
        Refusal::Dimensions
    );
}

#[test]
fn exact_decoding_bounds_the_oriented_size() {
    // Orientation 6 turns the stored size a quarter.
    let bound = Extent::new(40, 20).unwrap();
    let stored = |width: u32, height: u32| {
        let pixels = vec![9; (width * height * 4) as usize];
        encode_png(
            width,
            height,
            ExtendedColorType::Rgba8,
            &pixels,
            Some(exif(6)),
        )
    };
    let turned_in = exact(&stored(20, 40), bound).unwrap();
    assert_eq!(turned_in.extent(), Extent::new(40, 20).unwrap());
    assert_eq!(
        exact(&stored(40, 20), bound).unwrap_err(),
        Refusal::Dimensions
    );
    assert_eq!(
        exact(&png_header(41, 10), bound).unwrap_err(),
        Refusal::Dimensions
    );
}

#[test]
fn zero_axis_sources_are_invalid() {
    // Both codecs reject an empty axis while reading headers, before an
    // oversized other axis could refuse for dimensions.
    let mut sources = vec![png_header(0, 4), png_header(4, 0)];
    sources.extend([png_header(0, 16385), png_header(16385, 0)]);
    for dimensions in [(0, 8), (8, 0), (0, 16385), (16385, 0)] {
        let mut jpeg = baseline_jpeg(8, 8, ExtendedColorType::L8);
        patch_frame(&mut jpeg, 0xC0, dimensions, 0x11);
        sources.push(jpeg);
    }
    for source in sources {
        assert_eq!(measured(&source), Err(Refusal::Invalid));
        assert_eq!(fitted(&source, max_bound()).unwrap_err(), Refusal::Invalid);
        assert_eq!(exact(&source, max_bound()).unwrap_err(), Refusal::Invalid);
    }
}

#[test]
fn truncated_baseline_jpeg_decodes_with_its_remainder_filled() {
    // Policy: `Invalid` covers what the codec rejects. zune-jpeg runs
    // non-strict, so a baseline stream cut short decodes at full extent with
    // the missing MCU rows filled gray.
    let jpeg = baseline_jpeg(64, 64, ExtendedColorType::Rgb8);
    let fitted = fitted(&jpeg[..jpeg.len() / 2], max_bound()).unwrap();
    assert_eq!(fitted.raster().extent(), Extent::new(64, 64).unwrap());
    let last_row = &fitted.raster().rgba()[63 * 64 * 4..];
    assert!(
        last_row
            .as_chunks::<4>()
            .0
            .iter()
            .all(|pixel| *pixel == [128, 128, 128, 255])
    );
}

#[test]
fn codec_panics_refuse_as_backend() {
    // Inside the former 2048 cap and beyond it: the codec panic is contained.
    for (width, height) in [(8, 8), (4096, 1024)] {
        let jpeg = progressive_ycck(width, height);
        let natural = NaturalSize::new(width.into(), height.into()).unwrap();
        assert_eq!(measured(&jpeg), Ok(natural));
        assert_eq!(fitted(&jpeg, max_bound()).unwrap_err(), Refusal::Backend);
    }
}

#[test]
fn header_segment_cap_is_exact() {
    let jpeg = baseline_jpeg(8, 8, ExtendedColorType::Rgb8);
    let spare = 1024 - header_segments(&jpeg);
    let at_cap = padded_jpeg(&jpeg, 0xFE, b"", spare);
    assert_eq!(measured(&at_cap), Ok(NaturalSize::new(8, 8).unwrap()));
    assert!(fitted(&at_cap, max_bound()).is_ok());
    let over = padded_jpeg(&jpeg, 0xFE, b"", spare + 1);
    assert_eq!(measured(&over), Err(Refusal::Exhausted));
    assert_eq!(fitted(&over, max_bound()).unwrap_err(), Refusal::Exhausted);
}

#[test]
fn extended_xmp_floods_refuse_before_the_codec() {
    // 100,000 pending extended-XMP segments: quadratic header work in the
    // codec, refused by our walk instead. Without a frame, the walk refuses.
    let mut xmp = b"http://ns.adobe.com/xmp/extension/\0".to_vec();
    xmp.extend([7; 32]);
    xmp.extend(u32::MAX.to_be_bytes());
    xmp.extend([0; 5]);
    let jpeg = baseline_jpeg(8, 8, ExtendedColorType::L8);
    let flood = padded_jpeg(&jpeg, 0xE1, &xmp, 100_000);
    assert_eq!(measured(&flood), Err(Refusal::Exhausted));
    assert_eq!(fitted(&flood, max_bound()).unwrap_err(), Refusal::Exhausted);
    let frameless = padded_jpeg(b"\xFF\xD8\xFF\xD9", 0xE1, &xmp, 100_000);
    assert_eq!(measured(&frameless), Err(Refusal::Invalid));
}

#[test]
fn scan_marker_cap_is_exact() {
    // Acceptable scan headers count wherever they sit from the first scan on,
    // here after EOI, where the codec never reads them.
    let jpeg = baseline_jpeg(8, 8, ExtendedColorType::Rgb8);
    let header = scan_header(&[(1, 0x00)], (0, 63));
    let at_cap = [&jpeg[..], &header.repeat(99)].concat();
    assert_eq!(measured(&at_cap), Ok(NaturalSize::new(8, 8).unwrap()));
    assert!(fitted(&at_cap, max_bound()).is_ok());
    let over = [&jpeg[..], &header.repeat(100)].concat();
    assert_eq!(measured(&over), Err(Refusal::Exhausted));
    assert_eq!(fitted(&over, max_bound()).unwrap_err(), Refusal::Exhausted);
}

#[test]
fn random_trailers_after_the_image_are_admitted() {
    // A motion-photo-like trailer: 6 MiB of seeded noise with bare `FF DA`
    // pairs, which never form an acceptable scan header.
    let mut state = 0x9E37_79B9_7F4A_7C15_u64;
    let mut trailer: Vec<u8> = (0..6 << 20)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()[0]
        })
        .collect();
    for at in (0..trailer.len() - 1).step_by(16 << 10) {
        trailer[at..at + 2].copy_from_slice(&[0xFF, 0xDA]);
    }
    assert!(scan_markers(&trailer) > 300);
    let jpeg = baseline_jpeg(64, 48, ExtendedColorType::Rgb8);
    let photo = [&jpeg[..], &trailer].concat();
    assert!(photo.len() <= MAX_ENCODED_BYTES);
    assert_eq!(measured(&photo), Ok(NaturalSize::new(64, 48).unwrap()));
    assert_eq!(
        fitted(&photo, max_bound()).unwrap().raster().rgba(),
        fitted(&jpeg, max_bound()).unwrap().raster().rgba()
    );
}

#[test]
fn oversized_jpeg_frames_refuse_whatever_follows() {
    // A valid frame header and a truncated scan header: the frame decides.
    let truncated = |width: u16| {
        let mut jpeg = baseline_jpeg(8, 8, ExtendedColorType::Rgb8);
        patch_frame(&mut jpeg, 0xC0, (width, 8), 0x11);
        let scan = jpeg
            .windows(2)
            .position(|pair| pair == [0xFF, 0xDA])
            .unwrap();
        jpeg[..scan + 3].to_vec()
    };
    assert_eq!(
        exact(&truncated(2049), max_bound()).unwrap_err(),
        Refusal::Dimensions
    );
    assert_eq!(
        exact(&truncated(2048), max_bound()).unwrap_err(),
        Refusal::Invalid
    );
    assert_eq!(measured(&truncated(16385)), Err(Refusal::Dimensions));
    assert_eq!(
        fitted(&truncated(16385), max_bound()).unwrap_err(),
        Refusal::Dimensions
    );
    assert_eq!(measured(&truncated(16384)), Err(Refusal::Invalid));
}

#[test]
fn scan_markers_in_header_payloads_are_not_counted() {
    // The walk skips these payloads exactly as the codec does. Each holds
    // more complete scan headers than the cap admits, so counting from the
    // start of the file instead would refuse.
    let jpeg = baseline_jpeg(8, 8, ExtendedColorType::Rgb8);
    let headers = scan_header(&[(1, 0x00)], (0, 63)).repeat(150);
    for marker in [0xFE, 0xE1, 0xEF] {
        let padded = padded_jpeg(&jpeg, marker, &headers, 1);
        assert_eq!(measured(&padded), Ok(NaturalSize::new(8, 8).unwrap()));
        assert_eq!(
            fitted(&padded, max_bound()).unwrap().raster().rgba(),
            fitted(&jpeg, max_bound()).unwrap().raster().rgba()
        );
    }
}

#[test]
fn repeated_sequential_scans_refuse_before_the_codec() {
    // Within the budget at 16384 x 448, a first scan omitting components, then
    // scan headers with two entropy bytes each until the input cap: minutes of
    // uninterruptible codec work, refused by the scan cap.
    let repeat = [scan_header(&[(1, 0x00)], (0, 63)), vec![0x55; 2]].concat();
    let base = scanned(0xC0, (16384, 448), &[]).len();
    let scans = vec![repeat; (MAX_ENCODED_BYTES - base) / 12];
    let worst = scanned(0xC0, (16384, 448), &scans);
    assert_eq!(measured(&worst), Err(Refusal::Exhausted));
    assert_eq!(fitted(&worst, max_bound()).unwrap_err(), Refusal::Exhausted);
}

#[test]
fn photo_with_an_exif_thumbnail_is_admitted() {
    let thumbnail = baseline_jpeg(16, 12, ExtendedColorType::Rgb8);
    let mut jpeg = Vec::new();
    let mut encoder = image::codecs::jpeg::JpegEncoder::new(&mut jpeg);
    encoder
        .set_exif_metadata([exif(1), thumbnail].concat())
        .unwrap();
    encoder
        .write_image(&[90; 64 * 48 * 3], 64, 48, ExtendedColorType::Rgb8)
        .unwrap();
    assert_eq!(scan_markers(&jpeg), 2);
    assert_eq!(
        fitted(&jpeg, max_bound()).unwrap().natural(),
        NaturalSize::new(64, 48).unwrap()
    );
}

#[test]
fn progressive_scans_within_the_cap_decode() {
    // A valid all-zero progressive stream in the encoder's standard tables: a DC
    // scan coding category 0 for three blocks, then one-coefficient AC bands
    // each ending at EOB. The codec decodes 100 scans to mid-gray.
    let ac = |index: usize| {
        let component = u8::try_from(index % 3).unwrap() + 1;
        let band = u8::try_from(index / 3).unwrap() % 63 + 1;
        let (tables, eob) = if component == 1 {
            (0x00, 0xAF)
        } else {
            (0x11, 0x3F)
        };
        [scan_header(&[(component, tables)], (band, band)), vec![eob]].concat()
    };
    let progressive = |count: usize| {
        let dc = [
            scan_header(&[(1, 0x00), (2, 0x11), (3, 0x11)], (0, 0)),
            vec![0x03],
        ]
        .concat();
        let scans: Vec<_> = std::iter::once(dc).chain((1..count).map(ac)).collect();
        scanned(0xC2, (8, 8), &scans)
    };
    for count in [10, 100] {
        let fitted = fitted(&progressive(count), max_bound()).unwrap();
        assert_eq!(fitted.natural(), NaturalSize::new(8, 8).unwrap());
        let gray = fitted
            .raster()
            .rgba()
            .as_chunks::<4>()
            .0
            .iter()
            .all(|pixel| *pixel == [128, 128, 128, 255]);
        assert!(gray);
    }
    // Our count never falls below the scans parsed, so the codec's own limit
    // of 100 is unreachable: too many scans is always `Exhausted`.
    assert_eq!(measured(&progressive(101)), Err(Refusal::Exhausted));
    assert_eq!(
        fitted(&progressive(101), max_bound()).unwrap_err(),
        Refusal::Exhausted
    );
}

#[test]
fn rotated_oversized_jpeg_fits_its_oriented_dimensions() {
    let width = 4000;
    let row: Vec<u8> = (0..width)
        .flat_map(|x| {
            if x < width / 2 {
                [220, 20, 20]
            } else {
                [20, 20, 220]
            }
        })
        .collect();
    let mut jpeg = Vec::new();
    let mut encoder = image::codecs::jpeg::JpegEncoder::new(&mut jpeg);
    // Orientation 6 turns the source clockwise: its left edge becomes the top.
    encoder.set_exif_metadata(exif(6)).unwrap();
    encoder
        .write_image(&row.repeat(100), width, 100, ExtendedColorType::Rgb8)
        .unwrap();
    let fitted = fitted(&jpeg, max_bound()).unwrap();
    let natural = NaturalSize::new(100, width).unwrap();
    assert_eq!(fitted.natural(), natural);
    assert_eq!(measured(&jpeg), Ok(natural));
    assert_eq!(fitted.raster().extent(), max_bound().fit(natural));
    assert_eq!(fitted.raster().extent(), Extent::new(51, 2048).unwrap());
    let rgba = fitted.raster().rgba();
    let (top, bottom) = (&rgba[..4], &rgba[rgba.len() - 4..]);
    assert!(top[0] > 180 && top[2] < 60, "{top:?}");
    assert!(bottom[2] > 180 && bottom[0] < 60, "{bottom:?}");
}

#[test]
fn preset_cancellation_refuses() {
    let flag = AtomicBool::new(true);
    for (encoded, bound) in [
        (png(4, 4, &[9; 64]), max_bound()),
        (png(64, 64, &[9; 64 * 64 * 4]), Extent::new(8, 8).unwrap()),
        (
            png(2, 4096, &vec![9; 2 * 4096 * 4]),
            Extent::new(1, 1).unwrap(),
        ),
    ] {
        let source = Source::admit(&encoded).unwrap();
        assert_eq!(
            decode(source, bound, Cancel::new(&flag)).unwrap_err(),
            Refusal::Cancelled
        );
    }
}

#[test]
fn paged_sources_are_unsupported_and_garbage_is_unrecognized() {
    let source = Source::admit(b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n").unwrap();
    assert_eq!(source.format(), Format::Pdf);
    assert_eq!(source.format().medium(), Medium::Paged);
    assert_eq!(
        decode(source, max_bound(), Cancel::never()).unwrap_err(),
        Refusal::Unsupported
    );
    assert_eq!(measure(source), Err(Refusal::Unsupported));
    assert_eq!(decoded(b"garbage").unwrap_err(), Refusal::Format);
}

#[test]
fn area_weights_are_exact() {
    let source = png(3, 1, &[255, 0, 0, 255, 0, 0, 255, 255, 0, 255, 0, 255]);
    let fitted = fitted(&source, Extent::new(2, 1).unwrap()).unwrap();
    assert_eq!(fitted.raster().rgba(), [170, 0, 85, 255, 0, 170, 85, 255]);
}

#[test]
fn transparent_color_does_not_bleed() {
    let source = png(2, 1, &[255, 0, 0, 255, 0, 0, 255, 0]);
    let fitted = fitted(&source, Extent::new(1, 1).unwrap()).unwrap();
    assert_eq!(fitted.raster().rgba(), [255, 0, 0, 128]);
}

#[test]
fn decode_with_light_averages_linear_light_and_commutes_with_orientation() {
    use kalos_display::{Light, decode_with_light};

    // 8x8 black/white checkerboard downscaled to 2x2: 128 encoded vs 188 linear.
    let mut checker = Vec::with_capacity(8 * 8 * 4);
    for y in 0..8 {
        for x in 0..8 {
            let v = if (x + y) % 2 == 0 { 0 } else { 255 };
            checker.extend_from_slice(&[v, v, v, 255]);
        }
    }
    let encoded_png = png(8, 8, &checker);
    let src = Source::admit(&encoded_png).unwrap();
    let small = Extent::new(2, 2).unwrap();
    let enc = decode_with_light(src, small, Light::Encoded, Cancel::never()).unwrap();
    let lin = decode_with_light(src, small, Light::Linear, Cancel::never()).unwrap();
    assert_eq!(enc.raster().rgba(), [128, 128, 128, 255].repeat(4));
    assert_eq!(lin.raster().rgba(), [188, 188, 188, 255].repeat(4));

    // Within-bound sources are never resampled, so both modes match identically.
    let exact = Extent::new(8, 8).unwrap();
    assert_eq!(
        decode_with_light(src, exact, Light::Linear, Cancel::never())
            .unwrap()
            .raster()
            .rgba(),
        checker
    );

    // Transparent neighbors never bleed in linear light either.
    let trans_png = png(2, 1, &[200, 50, 10, 255, 0, 255, 255, 0]);
    let trans_lin = decode_with_light(
        Source::admit(&trans_png).unwrap(),
        Extent::new(1, 1).unwrap(),
        Light::Linear,
        Cancel::never(),
    )
    .unwrap();
    assert_eq!(trans_lin.raster().rgba(), [200, 50, 10, 128]);

    // All 8 EXIF orientations commute with linear-light downscaling.
    let grid: Vec<u8> = (0..6 * 4)
        .flat_map(|i| {
            let r = u8::try_from((i * 53) % 256).unwrap();
            let g = u8::try_from((i * 97) % 256).unwrap();
            let b = u8::try_from((i * 193) % 256).unwrap();
            let a = if i % 5 == 0 { 0 } else { 255 };
            [r, g, b, a]
        })
        .collect();
    let bound = Extent::new(3, 3).unwrap();
    for orientation in 1..=8_u8 {
        let tagged = encode_png(
            6,
            4,
            ExtendedColorType::Rgba8,
            &grid,
            Some(exif(orientation)),
        );
        let mut oriented =
            DynamicImage::ImageRgba8(RgbaImage::from_raw(6, 4, grid.clone()).unwrap());
        oriented.apply_orientation(Orientation::from_exif(orientation).unwrap());
        let plain = png(oriented.width(), oriented.height(), oriented.as_bytes());
        let a = decode_with_light(
            Source::admit(&tagged).unwrap(),
            bound,
            Light::Linear,
            Cancel::never(),
        )
        .unwrap();
        let b = decode_with_light(
            Source::admit(&plain).unwrap(),
            bound,
            Light::Linear,
            Cancel::never(),
        )
        .unwrap();
        assert_eq!(a.natural(), b.natural());
        assert_eq!(a.raster().rgba(), b.raster().rgba());
    }
}

fn pixels(width: u32, height: u32) -> impl Strategy<Value = Vec<[u8; 4]>> {
    prop::collection::vec(any::<[u8; 4]>(), (width * height) as usize)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn arbitrary_encoded_bytes_fail_without_panicking(encoded in prop::collection::vec(any::<u8>(), 0..4096)) {
        if let Ok(raster) = decoded(&encoded) {
            prop_assert_eq!(raster.rgba().len(), raster.extent().byte_len());
        }
    }

    #[test]
    fn png_round_trip_preserves_every_channel(pixels in prop::collection::vec(any::<[u8; 4]>(), 1..64)) {
        let rgba: Vec<_> = pixels.iter().flatten().copied().collect();
        let width = u32::try_from(pixels.len()).unwrap();
        let decoded = decoded(&png(width, 1, &rgba)).unwrap();
        prop_assert_eq!(decoded.rgba(), rgba);
    }

    #[test]
    fn within_bound_matches_the_unfitted_pipeline(
        (width, height, rgba) in (1..24_u32, 1..24_u32)
            .prop_flat_map(|(width, height)| (Just(width), Just(height), pixels(width, height))),
        orientation in 1..=8_u8,
        bound in (24..=Extent::MAX_AXIS, 24..=Extent::MAX_AXIS),
    ) {
        let rgba = rgba.concat();
        let encoded = encode_png(width, height, ExtendedColorType::Rgba8, &rgba, Some(exif(orientation)));
        let fitted = fitted(&encoded, Extent::new(bound.0, bound.1).unwrap()).unwrap();
        prop_assert_eq!(fitted.raster().rgba(), unfitted_reference(&encoded));
    }

    #[test]
    fn exact_decoding_matches_decode_within_the_bound(
        (width, height, rgba) in (1..24_u32, 1..24_u32)
            .prop_flat_map(|(width, height)| (Just(width), Just(height), pixels(width, height))),
        orientation in 1..=8_u8,
        bound in (24..=Extent::MAX_AXIS, 24..=Extent::MAX_AXIS),
    ) {
        let encoded = encode_png(width, height, ExtendedColorType::Rgba8, &rgba.concat(), Some(exif(orientation)));
        let bound = Extent::new(bound.0, bound.1).unwrap();
        let (exact, fitted) = (exact(&encoded, bound).unwrap(), fitted(&encoded, bound).unwrap());
        prop_assert_eq!(exact.rgba(), fitted.raster().rgba());
    }

    #[test]
    fn within_bound_typed_pngs_match_the_unfitted_pipeline(
        (width, height) in (1..24_u32, 1..24_u32),
        layout in 0..4_usize,
        samples in prop::collection::vec(any::<u8>(), 24 * 24 * 8),
        orientation in 1..=8_u8,
    ) {
        // Converting before orienting must match orient-then-convert.
        use ExtendedColorType::{L16, La16, Rgb16, Rgba16};
        let (color, bytes) = [(L16, 2), (La16, 4), (Rgb16, 6), (Rgba16, 8)][layout];
        let samples = &samples[..(width * height) as usize * bytes];
        let encoded = encode_png(width, height, color, samples, Some(exif(orientation)));
        let fitted = fitted(&encoded, max_bound()).unwrap();
        prop_assert_eq!(fitted.raster().rgba(), unfitted_reference(&encoded));
    }

    #[test]
    fn constant_color_survives_any_fit(
        (width, height) in (1..48_u32, 1..48_u32),
        (bound_width, bound_height) in (1..48_u32, 1..48_u32),
        pixel in any::<[u8; 3]>(),
        alpha in 1..=u8::MAX,
    ) {
        let pixel = [pixel[0], pixel[1], pixel[2], alpha];
        let encoded = png(width, height, &pixel.repeat((width * height) as usize));
        let bound = Extent::new(bound_width, bound_height).unwrap();
        let fitted = fitted(&encoded, bound).unwrap();
        let natural = NaturalSize::new(width, height).unwrap();
        prop_assert_eq!(fitted.natural(), natural);
        prop_assert_eq!(fitted.raster().extent(), bound.fit(natural));
        prop_assert!(fitted.raster().rgba().as_chunks::<4>().0.iter().all(|output| *output == pixel));
    }

    #[test]
    fn reduction_keeps_opacity_and_never_bleeds_transparent_color(
        (width, height, rgba) in (2..40_u32, 2..40_u32)
            .prop_flat_map(|(width, height)| (Just(width), Just(height), pixels(width, height))),
        (bound_width, bound_height) in (1..20_u32, 1..20_u32),
    ) {
        // Only a reduction canonicalizes; an unfitted decode keeps hidden color.
        prop_assume!(width > bound_width || height > bound_height);
        let bound = Extent::new(bound_width, bound_height).unwrap();
        let opaque: Vec<u8> = rgba.iter().flat_map(|[r, g, b, _]| [*r, *g, *b, 255]).collect();
        let reduced = fitted(&png(width, height, &opaque), bound).unwrap();
        prop_assert!(reduced.raster().rgba().as_chunks::<4>().0.iter().all(|pixel| pixel[3] == 255));
        // Opaque red or transparent noise: only red, at any coverage, may appear.
        let masked: Vec<u8> = rgba
            .iter()
            .flat_map(|[r, g, b, a]| if a % 2 == 0 { [255, 0, 0, 255] } else { [*r, *g, *b, 0] })
            .collect();
        let reduced = fitted(&png(width, height, &masked), bound).unwrap();
        for pixel in reduced.raster().rgba().as_chunks::<4>().0 {
            prop_assert!(*pixel == [0; 4] || pixel[..3] == [255, 0, 0], "{:?}", pixel);
        }
        let repeated = fitted(&png(width, height, &masked), bound).unwrap();
        prop_assert_eq!(repeated.raster().rgba(), reduced.raster().rgba());
    }

    #[test]
    fn every_decoder_layout_reduces_as_its_rgba8_conversion(
        (width, height) in (2..16_u32, 2..16_u32),
        layout in 0..8_usize,
        samples in prop::collection::vec(any::<u8>(), 16 * 16 * 8),
        (bound_width, bound_height) in (1..8_u32, 1..8_u32),
    ) {
        use ExtendedColorType::{L8, L16, La8, La16, Rgb8, Rgb16, Rgba8, Rgba16};
        prop_assume!(width > bound_width || height > bound_height);
        let (color, bytes) = [
            (L8, 1), (La8, 2), (Rgb8, 3), (Rgba8, 4), (L16, 2), (La16, 4), (Rgb16, 6), (Rgba16, 8),
        ][layout];
        let samples = &samples[..(width * height) as usize * bytes];
        let encoded = encode_png(width, height, color, samples, None);
        let converted = png(width, height, &unfitted_reference(&encoded));
        let bound = Extent::new(bound_width, bound_height).unwrap();
        let (direct, reference) = (fitted(&encoded, bound).unwrap(), fitted(&converted, bound).unwrap());
        prop_assert_eq!(direct.raster().rgba(), reference.raster().rgba());
    }

    #[test]
    fn measure_agrees_with_decode(
        (width, height) in (1..40_u32, 1..40_u32),
        orientation in 1..=8_u8,
        (bound_width, bound_height) in (1..48_u32, 1..48_u32),
    ) {
        let pixels = vec![7; (width * height * 4) as usize];
        let plain = png(width, height, &pixels);
        let tagged = encode_png(width, height, ExtendedColorType::Rgba8, &pixels, Some(exif(orientation)));
        let turned = if orientation >= 5 { (height, width) } else { (width, height) };
        let bound = Extent::new(bound_width, bound_height).unwrap();
        for (encoded, (width, height)) in [(plain, (width, height)), (tagged, turned)] {
            let natural = measured(&encoded).unwrap();
            prop_assert_eq!(natural, NaturalSize::new(width, height).unwrap());
            prop_assert_eq!(fitted(&encoded, bound).unwrap().natural(), natural);
        }
    }

    #[test]
    fn orientation_commutes_with_fitting(
        (width, height, rgba) in (1..24_u32, 1..24_u32)
            .prop_flat_map(|(width, height)| (Just(width), Just(height), pixels(width, height))),
        orientation in 1..=8_u8,
        (bound_width, bound_height) in (1..24_u32, 1..24_u32),
    ) {
        let rgba = rgba.concat();
        let tagged = encode_png(width, height, ExtendedColorType::Rgba8, &rgba, Some(exif(orientation)));
        let mut oriented = DynamicImage::ImageRgba8(RgbaImage::from_raw(width, height, rgba).unwrap());
        oriented.apply_orientation(Orientation::from_exif(orientation).unwrap());
        let plain = png(oriented.width(), oriented.height(), oriented.as_bytes());
        let bound = Extent::new(bound_width, bound_height).unwrap();
        let (tagged, plain) = (fitted(&tagged, bound).unwrap(), fitted(&plain, bound).unwrap());
        prop_assert_eq!(tagged.natural(), plain.natural());
        prop_assert_eq!(tagged.raster().rgba(), plain.raster().rgba());
    }
}
