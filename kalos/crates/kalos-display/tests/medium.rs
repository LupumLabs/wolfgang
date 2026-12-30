use std::sync::atomic::AtomicBool;

use kalos_display::{
    Cancel, Extent, Format, MAX_ENCODED_BYTES, Medium, NaturalSize, Pages, Refusal, Source,
};
use proptest::prelude::*;

const SIGNATURES: [(&[u8], Format); 5] = [
    (b"\xff\xd8\xff", Format::Jpeg),
    (b"\x89PNG\r\n\x1a\n", Format::Png),
    (b"GIF87a", Format::Gif),
    (b"GIF89a", Format::Gif),
    (b"%PDF-", Format::Pdf),
];

fn natural() -> impl Strategy<Value = NaturalSize> {
    let max = NaturalSize::MAX_PIXELS;
    prop_oneof![
        (1..=4096_u32, 1..=4096_u32),
        (1..=max).prop_flat_map(move |width| (Just(width), 1..=max / width)),
        (1..=max).prop_flat_map(move |height| (1..=max / height, Just(height))),
    ]
    .prop_map(|(width, height)| NaturalSize::new(width, height).unwrap())
}

proptest! {
    #[test]
    fn fit_is_the_largest_unscaled_aspect_within_bound(
        natural in natural(),
        bound_width in 1..=Extent::MAX_AXIS,
        bound_height in 1..=Extent::MAX_AXIS,
    ) {
        let bound = Extent::new(bound_width, bound_height).unwrap();
        let fit = bound.fit(natural);
        let (width, height) = (natural.width(), natural.height());
        prop_assert!(fit.width() <= bound_width && fit.height() <= bound_height);
        prop_assert!(fit.width() <= width && fit.height() <= height);
        if width <= bound_width && height <= bound_height {
            prop_assert_eq!(NaturalSize::from(fit), natural);
        } else {
            // The limiting axis meets the bound; the other is rounded to
            // nearest, then clamped to at least 1.
            let nearest = |minor: u32, bound: u32, major: u32| {
                ((2 * u64::from(minor) * u64::from(bound) + u64::from(major))
                    / (2 * u64::from(major)))
                .max(1)
            };
            let wide = u64::from(bound_width) * u64::from(height)
                <= u64::from(bound_height) * u64::from(width);
            if wide {
                prop_assert_eq!(fit.width(), bound_width);
                prop_assert_eq!(u64::from(fit.height()), nearest(height, bound_width, width));
            } else {
                prop_assert_eq!(fit.height(), bound_height);
                prop_assert_eq!(u64::from(fit.width()), nearest(width, bound_height, height));
            }
            // Unclamped, the rounded axis is within half a pixel of exact.
            let (minor, bound, major) = if wide {
                (height, bound_width, width)
            } else {
                (width, bound_height, height)
            };
            if 2 * u64::from(minor) * u64::from(bound) >= u64::from(major) {
                let skew = (u64::from(fit.width()) * u64::from(height))
                    .abs_diff(u64::from(fit.height()) * u64::from(width));
                prop_assert!(2 * skew <= u64::from(major));
            }
        }
    }

    #[test]
    fn natural_sizes_are_nonzero_and_capped(width in any::<u32>(), height in any::<u32>()) {
        let pixels = u64::from(width) * u64::from(height);
        prop_assert_eq!(
            NaturalSize::new(width, height).is_ok(),
            pixels != 0 && pixels <= u64::from(NaturalSize::MAX_PIXELS)
        );
    }

    #[test]
    fn pages_mint_only_pages_in_range(count in 1..=u32::MAX, index in any::<u32>()) {
        let pages = Pages::new(count).unwrap();
        prop_assert_eq!(pages.count(), count);
        let page = pages.get(index);
        prop_assert_eq!(page.is_some(), index < count);
        if let Some(page) = page {
            prop_assert_eq!((page.index(), page.number()), (index, index + 1));
            prop_assert_eq!(page.pages(), pages);
            prop_assert_eq!(page.next().is_none(), page.number() == count);
            prop_assert_eq!(page.previous().is_none(), index == 0);
            if let Some(next) = page.next() {
                prop_assert_eq!(next.index(), index + 1);
                prop_assert_eq!(next.previous(), Some(page));
            }
            if let Some(previous) = page.previous() {
                prop_assert_eq!(previous.next(), Some(page));
            }
        }
    }

    #[test]
    fn navigation_never_leaves_the_document(
        count in 1..64_u32,
        steps in prop::collection::vec(any::<bool>(), 0..256),
    ) {
        let pages = Pages::new(count).unwrap();
        let mut page = pages.first();
        for forward in steps {
            let moved = if forward { page.next() } else { page.previous() };
            let boundary = if forward { page.number() == count } else { page.index() == 0 };
            prop_assert_eq!(moved.is_none(), boundary);
            page = moved.unwrap_or(page);
            prop_assert!(page.index() < count);
            prop_assert_eq!(page.pages(), pages);
        }
    }

    #[test]
    fn sniff_matches_offset_zero_signatures(head in prop::collection::vec(any::<u8>(), 0..32)) {
        let expected = SIGNATURES
            .iter()
            .find(|(signature, _)| head.starts_with(signature))
            .map(|(_, format)| *format);
        prop_assert_eq!(Format::sniff(&head), expected);
    }

    #[test]
    fn signatures_classify_any_tail_but_no_prefix(tail in prop::collection::vec(any::<u8>(), 0..32)) {
        for (signature, format) in SIGNATURES {
            for len in 0..signature.len() {
                prop_assert_eq!(Format::sniff(&signature[..len]), None);
            }
            prop_assert_eq!(Format::sniff(&[signature, &tail].concat()), Some(format));
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn admission_caps_size_before_classifying(
        len in MAX_ENCODED_BYTES - 2..=MAX_ENCODED_BYTES + 2,
        which in 0..=SIGNATURES.len(),
    ) {
        let mut bytes = vec![0; len];
        let format = SIGNATURES.get(which).map(|(signature, format)| {
            bytes[..signature.len()].copy_from_slice(signature);
            *format
        });
        match (Source::admit(&bytes), format) {
            (Ok(source), Some(format)) => {
                prop_assert!(len <= MAX_ENCODED_BYTES);
                prop_assert_eq!(source.format(), format);
                prop_assert_eq!(source.bytes().len(), len);
            }
            (Err(refusal), _) if len > MAX_ENCODED_BYTES => {
                prop_assert_eq!(refusal, Refusal::EncodedSize);
            }
            (Err(refusal), None) => prop_assert_eq!(refusal, Refusal::Format),
            (admitted, _) => prop_assert!(false, "unexpected {admitted:?} for {len} bytes"),
        }
    }
}

#[test]
fn admission_boundary_is_exactly_eight_mebibytes() {
    // Stated independently of the constant, so a changed cap fails here.
    const EIGHT_MEBIBYTES: usize = 8 * 1024 * 1024;
    assert_eq!(MAX_ENCODED_BYTES, EIGHT_MEBIBYTES);
    let mut bytes = vec![0; EIGHT_MEBIBYTES + 1];
    bytes[..5].copy_from_slice(b"%PDF-");
    let source = Source::admit(&bytes[..EIGHT_MEBIBYTES]).unwrap();
    assert_eq!(source.bytes().len(), EIGHT_MEBIBYTES);
    assert_eq!(Source::admit(&bytes).unwrap_err(), Refusal::EncodedSize);
}

#[test]
fn pdf_signature_is_strict_and_paged() {
    for junk in [&b" "[..], b"\n", b"\0", b"\xef\xbb\xbf", b"%%PDF-"] {
        assert_eq!(Format::sniff(&[junk, b"%PDF-1.7"].concat()), None);
    }
    assert_eq!(Format::Pdf.medium(), Medium::Paged);
    assert_eq!(Format::Jpeg.medium(), Medium::Still);
    assert_eq!(Format::Png.medium(), Medium::Still);
    let names = [Format::Jpeg, Format::Png, Format::Pdf].map(Format::name);
    assert_eq!(names, ["jpeg", "png", "pdf"]);
}

#[test]
fn source_debug_discloses_format_and_length_only() {
    let source = Source::admit(b"%PDF-SECRET").unwrap();
    let debug = format!("{source:?}");
    assert!(debug.contains("Pdf") && debug.contains("11"), "{debug}");
    assert!(
        !debug.contains("SECRET") && !debug.contains("80"),
        "{debug}"
    );
}

#[test]
fn empty_documents_are_unrepresentable() {
    assert_eq!(Pages::new(0), Err(Refusal::Page));
    let only = Pages::ONE.first();
    assert_eq!((Pages::ONE.count(), only.number()), (1, 1));
    assert_eq!(
        (only.next(), only.previous(), Pages::ONE.get(1)),
        (None, None, None)
    );
    let last = Pages::new(u32::MAX).unwrap().get(u32::MAX - 1).unwrap();
    assert_eq!((last.number(), last.next()), (u32::MAX, None));
}

#[test]
fn cancellation_reads_only_the_host_flag() {
    assert!(!Cancel::never().is_cancelled());
    let flag = AtomicBool::new(false);
    let cancel = Cancel::new(&flag);
    assert!(!cancel.is_cancelled());
    flag.store(true, std::sync::atomic::Ordering::Relaxed);
    assert!(cancel.is_cancelled());
}

#[test]
fn refusal_messages_are_fixed_and_distinct() {
    let all = [
        Refusal::EncodedSize,
        Refusal::Format,
        Refusal::Unsupported,
        Refusal::Encrypted,
        Refusal::Invalid,
        Refusal::Dimensions,
        Refusal::Page,
        Refusal::Exhausted,
        Refusal::Cancelled,
        Refusal::Backend,
    ];
    let mut messages: Vec<_> = all.iter().map(ToString::to_string).collect();
    messages.sort_unstable();
    messages.dedup();
    assert_eq!(messages.len(), all.len());
    assert!(messages.iter().all(|message| !message.is_empty()));
}

#[test]
fn fit_rounds_the_free_axis_and_clamps_it_to_one() {
    let bound = Extent::new(2048, 2048).unwrap();
    let fit = |width, height| {
        let fitted = bound.fit(NaturalSize::new(width, height).unwrap());
        (fitted.width(), fitted.height())
    };
    assert_eq!(fit(4096, 2048), (2048, 1024));
    // 0.25 of a pixel clamps up to 1: three quarters of a pixel from exact.
    assert_eq!(fit(8192, 1), (2048, 1));
    assert_eq!(fit(1, 8192), (1, 2048));
    // Exactly half rounds up.
    assert_eq!(fit(4096, 1), (2048, 1));
    assert_eq!(fit(4096, 3), (2048, 2));
}

#[test]
fn mp4_ftyp_sniffing_handles_standard_and_largesize_headers() {
    // Standard 32-bit ftyp: size=20, brand="isom".
    let mut std_ftyp = Vec::new();
    std_ftyp.extend_from_slice(&20u32.to_be_bytes());
    std_ftyp.extend_from_slice(b"ftyp");
    std_ftyp.extend_from_slice(b"isom");
    assert_eq!(Format::sniff(&std_ftyp), Some(Format::Mp4));
    assert_eq!(Format::sniff(&std_ftyp[..11]), None);

    // Non-multiple-of-4 or <16 32-bit size is rejected.
    let mut bad_size = std_ftyp.clone();
    bad_size[..4].copy_from_slice(&18u32.to_be_bytes());
    assert_eq!(Format::sniff(&bad_size), None);
    bad_size[..4].copy_from_slice(&12u32.to_be_bytes());
    assert_eq!(Format::sniff(&bad_size), None);

    // Non-printable brand is rejected.
    let mut bad_brand = std_ftyp;
    bad_brand[8] = 0x00;
    assert_eq!(Format::sniff(&bad_brand), None);

    // 64-bit largesize ftyp: size32=1, kind="ftyp", size64=24, brand="isom".
    let mut large_ftyp = Vec::new();
    large_ftyp.extend_from_slice(&1u32.to_be_bytes());
    large_ftyp.extend_from_slice(b"ftyp");
    large_ftyp.extend_from_slice(&24u64.to_be_bytes());
    large_ftyp.extend_from_slice(b"isom");
    assert_eq!(Format::sniff(&large_ftyp), Some(Format::Mp4));
    assert_eq!(Format::sniff(&large_ftyp[..19]), None);

    // Bogus 12-byte size32=1 header with ASCII in bytes 8..12 must be rejected.
    let mut bogus_large = Vec::new();
    bogus_large.extend_from_slice(&1u32.to_be_bytes());
    bogus_large.extend_from_slice(b"ftyp");
    bogus_large.extend_from_slice(b"isom");
    assert_eq!(Format::sniff(&bogus_large), None);

    // 64-bit largesize < 24 or not multiple of 4 must be rejected.
    let mut small_large = large_ftyp.clone();
    small_large[8..16].copy_from_slice(&20u64.to_be_bytes());
    assert_eq!(Format::sniff(&small_large), None);
    small_large[8..16].copy_from_slice(&26u64.to_be_bytes());
    assert_eq!(Format::sniff(&small_large), None);

    // ftyp declared size above MAX_ENCODED_BYTES (8 MiB) must be rejected for both 32-bit
    // and 64-bit largesize headers, while exactly MAX_ENCODED_BYTES is admitted.
    let max_u32 = u32::try_from(MAX_ENCODED_BYTES).unwrap();
    let max_u64 = MAX_ENCODED_BYTES as u64;

    let mut at_cap = Vec::new();
    at_cap.extend_from_slice(&max_u32.to_be_bytes());
    at_cap.extend_from_slice(b"ftyp");
    at_cap.extend_from_slice(b"isom");
    assert_eq!(Format::sniff(&at_cap), Some(Format::Mp4));
    at_cap[..4].copy_from_slice(&(max_u32 + 4).to_be_bytes());
    assert_eq!(Format::sniff(&at_cap), None);

    let mut large_cap = large_ftyp;
    large_cap[8..16].copy_from_slice(&max_u64.to_be_bytes());
    assert_eq!(Format::sniff(&large_cap), Some(Format::Mp4));
    large_cap[8..16].copy_from_slice(&(max_u64 + 4).to_be_bytes());
    assert_eq!(Format::sniff(&large_cap), None);

    // JPEG magic `[0xFF, 0xD8, 0xFF, 0x00]` followed by `ftyp` classifies strictly as JPEG
    // because `0xFFD8FF00 > MAX_ENCODED_BYTES`.
    let jpeg_prefix = [
        0xFF, 0xD8, 0xFF, 0x00, b'f', b't', b'y', b'p', b'i', b's', b'o', b'm',
    ];
    assert_eq!(Format::sniff(&jpeg_prefix), Some(Format::Jpeg));
}
