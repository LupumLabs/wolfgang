use core::cmp::Ordering;

use super::*;
use crate::γραφή::γράφει;
use crate::κατάλογος::{Χώρα, κατὰ_τάξιν};

#[test]
fn work_catalogue_is_exhaustive() {
    κατὰ_τάξιν::<Work, 7>(Work::ALL, |work| match work {
        Work::EN => Χώρα::ἐν::<0>(),
        Work::Pol => Χώρα::ἐν::<1>(),
        Work::Rhet => Χώρα::ἐν::<2>(),
        Work::Top => Χώρα::ἐν::<3>(),
        Work::Poet => Χώρα::ἐν::<4>(),
        Work::AthPol => Χώρα::ἐν::<5>(),
        Work::Phys => Χώρα::ἐν::<6>(),
    });
}

#[test]
fn page_ranges_are_disjoint_and_resolve_round_trip() {
    for &work in Work::ALL {
        if let Some((first, last)) = work.pages() {
            assert!(first <= last);
            assert_eq!(work.first_page(), Some(first));
            assert_eq!(Work::from_page(first), Some(work));
            assert_eq!(Work::from_page(last), Some(work));
            assert!(work.contains_page(first));
            assert!(work.contains_page(last));
            assert!(!work.contains_page(first - 1));
            assert!(!work.contains_page(last + 1));
            for page in first..=last {
                assert_eq!(Work::from_page(page), Some(work));
            }
        } else {
            assert_eq!(work, Work::AthPol);
            assert_eq!(work.first_page(), None);
            assert!(!work.contains_page(1094));
        }
    }
    // Gaps between works resolve to None.
    for gap in [
        99, 165, 183, 268, 1093, 1182, 1222, 1251, 1343, 1353, 1421, 1446, 1463,
    ] {
        assert_eq!(Work::from_page(gap), None);
    }
}

#[test]
fn work_tags_round_trip_and_match_styles() {
    for &work in Work::ALL {
        for style in [Style::Greek, Style::Latin] {
            for &tag in work.tags(style) {
                assert_eq!(Work::from_tag(tag, style), Some(work));
            }
        }
    }
    assert_eq!(Work::EN.primary_tag(Style::Greek), None);
    assert_eq!(Work::EN.primary_tag(Style::Latin), Some("EN"));
    assert_eq!(Work::from_tag("Pol.", Style::Greek), None);
    assert_eq!(Work::from_tag("Πολ.", Style::Latin), None);
}

#[test]
fn bekker_bounds_and_order_match_absolute_position() {
    assert!(Bekker::new(9, Column::Left, Some(1)).is_none());
    assert!(Bekker::new(10_000, Column::Left, Some(1)).is_none());
    assert!(Bekker::new(1094, Column::Left, Some(0)).is_none());
    assert!(Bekker::new(1094, Column::Left, Some(100)).is_none());
    assert_eq!(Column::from_char('a'), Some(Column::Left));
    assert_eq!(Column::from_char('b'), Some(Column::Right));
    assert_eq!(Column::from_char('c'), None);

    let left_page = Bekker::new(1094, Column::Left, None).unwrap();
    let left_line1 = Bekker::new(1094, Column::Left, Some(1)).unwrap();
    let left_line99 = Bekker::new(1094, Column::Left, Some(99)).unwrap();
    let right_page = Bekker::new(1094, Column::Right, None).unwrap();
    let right_line1 = Bekker::new(1094, Column::Right, Some(1)).unwrap();
    let next_page = Bekker::new(1095, Column::Left, None).unwrap();

    let ordered = [
        left_page,
        left_line1,
        left_line99,
        right_page,
        right_line1,
        next_page,
    ];
    for pair in ordered.windows(2) {
        assert_eq!(pair[0].cmp(&pair[1]), Ordering::Less);
        assert!(pair[0].position() < pair[1].position());
        assert!(pair[0].offset_from(1094) < pair[1].offset_from(1094));
    }

    assert_eq!(left_page.offset_from(1094), Some(0));
    assert_eq!(left_line1.offset_from(1094), Some(1));
    assert_eq!(right_page.offset_from(1094), Some(COLUMN_SLOTS));
    assert_eq!(right_line1.offset_from(1094), Some(COLUMN_SLOTS + 1));
    assert_eq!(next_page.offset_from(1094), Some(2 * COLUMN_SLOTS));
    assert_eq!(left_page.offset_from(1095), None);
}

#[test]
fn bekker_and_range_parse_and_display() {
    let cases = [
        ("1112b25", "1112b25"),
        ("1119b", "1119b"),
        ("1112a15-17", "1112a15-17"),
        ("1112b25–26", "1112b25-26"),
        ("1178a34-b1", "1178a34-b1"),
        ("1109b30-1110b17", "1109b30-1110b17"),
        ("1119b-1122a", "1119b-1122a"),
        ("1127a-1127b", "1127a-b"),
        ("1127a-b", "1127a-b"),
        ("1127a1-1127b2", "1127a1-b2"),
        ("1103b5-5", "1103b5-5"),
        ("10a1", "10a1"),
        ("9999b99", "9999b99"),
    ];
    for (input, expected) in cases {
        let range = BekkerRange::parse(input).unwrap();
        assert!(γράφει(&range, expected), "{input} -> {expected}");
        assert_eq!(BekkerRange::parse(expected), Ok(range));
    }

    // Bad ranges (end < start).
    for bad in [
        "1103b5-1",
        "1103b1-a5",
        "1110a1-1109b30",
        "1122a-1119b",
        "1127b-a",
        "1127b-1127a",
    ] {
        assert_eq!(BekkerRange::parse(bad), Err(ParseError::BadRange), "{bad}");
    }

    // Malformed Bekker strings.
    for malformed in [
        "",
        "1a1",
        "10000a1",
        "0100a1",
        "1103a0",
        "1103a01",
        "1103a100",
        "1103c1",
        "1103a1-",
        "1103a1-0",
        "1103a1-05",
        "1103a1-100",
        "1103a1-a5",
        "1103a1-1103a5",
        "1103a-1103a",
        "1103a-a",
        "1103a1-b",
        "1103a-b1",
        "1103a-5",
        "1103a1-1104a",
        "1103a-1104a1",
        "1103a1 - 5",
        " 1103a1",
        "1103a1 ",
        "1103a1x",
    ] {
        assert_eq!(
            BekkerRange::parse(malformed),
            Err(ParseError::Malformed),
            "{malformed}"
        );
    }
}

const STYLE_CASES: &[(&str, Style, &str, &str)] = &[
    (
        "Β.1 1103b1-5",
        Style::Greek,
        "Β.1 1103b1-5",
        "II.1 1103b1-5",
    ),
    ("1112b27", Style::Greek, "1112b27", "1112b27"),
    (
        "Πολ. Γ.7 1279a22-b10",
        Style::Greek,
        "Πολ. Γ.7 1279a22-b10",
        "Pol. III.7 1279a22-b10",
    ),
    (
        "Ῥητ. Α.3 1358a36-b29",
        Style::Greek,
        "Ῥητ. Α.3 1358a36-b29",
        "Rhet. I.3 1358a36-b29",
    ),
    ("Τοπ. Α.8", Style::Greek, "Τοπ. Α.8", "Top. I.8"),
    (
        "Ποιητ. 26 1462a17-18",
        Style::Greek,
        "Ποιητ. 26 1462a17-18",
        "Poet. 26 1462a17-18",
    ),
    (
        "Ἀθ. Πολ. 43.4",
        Style::Greek,
        "Ἀθ. Πολ. 43.4",
        "Ath. Pol. 43.4",
    ),
    (
        "Ἀθ. Πολ. 42.2-3",
        Style::Greek,
        "Ἀθ. Πολ. 42.2-3",
        "Ath. Pol. 42.2-3",
    ),
    ("Φυσ. Η.2", Style::Greek, "Φυσ. Η.2", "Phys. VII.2"),
    ("Β.1-4", Style::Greek, "Β.1-4", "II.1-4"),
    (
        "Δ.1 1119b-1122a",
        Style::Greek,
        "Δ.1 1119b-1122a",
        "IV.1 1119b-1122a",
    ),
    ("Πολ. 1275a", Style::Greek, "Πολ. 1275a", "Pol. 1275a"),
    (
        "26 1462a17-18",
        Style::Greek,
        "Ποιητ. 26 1462a17-18",
        "Poet. 26 1462a17-18",
    ),
    (
        "Γ.6 1278b8-11",
        Style::Greek,
        "Πολ. Γ.6 1278b8-11",
        "Pol. III.6 1278b8-11",
    ),
    (
        "NE III.4, 1113a15-b2",
        Style::Latin,
        "Γ.4 1113a15-b2",
        "III.4 1113a15-b2",
    ),
    (
        "_Politics_ III.7, 1279a22–b10",
        Style::Latin,
        "Πολ. Γ.7 1279a22-b10",
        "Pol. III.7 1279a22-b10",
    ),
    (
        "_Athenaion Politeia_ 42.2-3",
        Style::Latin,
        "Ἀθ. Πολ. 42.2-3",
        "Ath. Pol. 42.2-3",
    ),
    // Latin style also accepts Greek book letters (docs quoting rustdoc).
    (
        "Ε.3 1131a22-29",
        Style::Latin,
        "Ε.3 1131a22-29",
        "V.3 1131a22-29",
    ),
    // Page-only EN with Latin tag round-trips in Latin.
    (
        "EN 1119b-1122a",
        Style::Latin,
        "1119b-1122a",
        "EN 1119b-1122a",
    ),
];

#[test]
fn locus_parse_and_display_both_styles() {
    for &(input, style, greek, latin) in STYLE_CASES {
        let parsed = Locus::parse(input, style).unwrap();
        assert!(γράφει(&parsed, greek), "greek: {input} -> {greek}");
        assert!(
            γράφει(&parsed.display(Style::Greek), greek),
            "greek display: {input} -> {greek}"
        );
        assert!(
            γράφει(&parsed.display(Style::Latin), latin),
            "latin display: {input} -> {latin}"
        );
        assert_eq!(Locus::parse(latin, Style::Latin), Ok(parsed), "{latin}");
        if !(parsed.work() == Work::EN
            && parsed.division().is_none()
            && parsed.bekker().is_some_and(BekkerRange::is_page_only))
        {
            assert_eq!(Locus::parse(greek, Style::Greek), Ok(parsed), "{greek}");
        }
    }
}

#[test]
fn bare_page_only_locus_requires_tag_or_division() {
    assert_eq!(
        Locus::parse("1103b", Style::Greek),
        Err(ParseError::Malformed)
    );
    assert_eq!(
        Locus::parse("1103b", Style::Latin),
        Err(ParseError::Malformed)
    );
    assert_eq!(
        Locus::parse("1119b-1122a", Style::Greek),
        Err(ParseError::Malformed)
    );
    assert_eq!(
        Locus::parse("1119b-1122a", Style::Latin),
        Err(ParseError::Malformed)
    );
    // With tag or division it succeeds.
    assert!(Locus::parse("EN 1119b-1122a", Style::Latin).is_ok());
    assert!(Locus::parse("IV.1, 1119b-1122a", Style::Latin).is_ok());
    assert!(Locus::parse("Πολ. 1275a", Style::Greek).is_ok());
    assert!(Locus::parse("Β.1 1103b", Style::Greek).is_ok());
}

#[test]
fn typed_errors_match_citations_py_classes() {
    // Tag contradicts page (and takes precedence over chapter form).
    assert_eq!(
        Locus::parse("Πολ. Α.1 1094a1", Style::Greek),
        Err(ParseError::TagContradictsPage {
            work: Work::Pol,
            page: 1094,
            page_work: Some(Work::EN),
        })
    );
    assert_eq!(
        Locus::parse("Ποιητ. Α.1 1094a1", Style::Greek),
        Err(ParseError::TagContradictsPage {
            work: Work::Poet,
            page: 1094,
            page_work: Some(Work::EN),
        })
    );
    assert_eq!(
        Locus::parse("Ἀθ. Πολ. 43.4 1094a1", Style::Greek),
        Err(ParseError::TagContradictsPage {
            work: Work::AthPol,
            page: 1094,
            page_work: Some(Work::EN),
        })
    );
    assert_eq!(
        Locus::parse("Φυσ. Α.1 1094a1", Style::Greek),
        Err(ParseError::TagContradictsPage {
            work: Work::Phys,
            page: 1094,
            page_work: Some(Work::EN),
        })
    );

    // Chapter form misfits.
}

#[test]
fn chapter_form_and_range_errors_match_citations_py() {
    let a1 = Division::BookChapter(BookChapter::new(Book::new(1).unwrap(), 1).unwrap());
    assert_eq!(
        Locus::parse("Ποιητ. Α.1 1447a1", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Poet,
            division: a1,
        })
    );
    assert_eq!(
        Locus::parse("Α.1 1447a10", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Poet,
            division: a1,
        })
    );
    assert_eq!(
        Locus::parse("Ἀθ. Πολ. Α.1", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::AthPol,
            division: a1,
        })
    );
    assert_eq!(
        Locus::parse("Πολ. 3 1275a7", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Pol,
            division: Division::Chapter(Chapter::new(3).unwrap()),
        })
    );
    assert_eq!(
        Locus::parse("Ῥητ. 2.3 1356a1", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Rhet,
            division: Division::Section(Section::new(2, 3).unwrap()),
        })
    );
    assert_eq!(
        Locus::parse("Ποιητ. 1.2", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Poet,
            division: Division::Section(Section::new(1, 2).unwrap()),
        })
    );
    assert_eq!(
        Locus::parse("Φυσ. 3", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Phys,
            division: Division::Chapter(Chapter::new(3).unwrap()),
        })
    );

    // Unknown untagged Bekker page (e.g. De Anima).
}

#[test]
fn range_bounds_and_combined_defect_precedence() {
    let a1 = Division::BookChapter(BookChapter::new(Book::new(1).unwrap(), 1).unwrap());
    assert_eq!(
        Locus::parse("Γ.3 428a1-2", Style::Greek),
        Err(ParseError::UnknownPage { page: 428 })
    );
    // Untagged range crossing into a gap or into another recognised work.
    assert_eq!(
        Locus::parse("Β.1 1181b20-1182a1", Style::Greek),
        Err(ParseError::RangeCrossesWork {
            work: Work::EN,
            end_page: 1182,
            end_work: None,
        })
    );
    assert_eq!(
        Locus::parse("1181b20-1252a1", Style::Greek),
        Err(ParseError::RangeCrossesWork {
            work: Work::EN,
            end_page: 1252,
            end_work: Some(Work::Pol),
        })
    );
    assert_eq!(
        Locus::parse("EN II.1 1181b20-1182a1", Style::Latin),
        Err(ParseError::TagContradictsPage {
            work: Work::EN,
            page: 1182,
            page_work: None,
        })
    );
    assert_eq!(
        Locus::parse("EN II.1 1181b20-1252a1", Style::Latin),
        Err(ParseError::TagContradictsPage {
            work: Work::EN,
            page: 1252,
            page_work: Some(Work::Pol),
        })
    );

    // Combined defects preserve citations.py precedence:
    // TagContradictsPage and ChapterForm beat BadRange.
    assert_eq!(
        Locus::parse("Pol. I.1 1103b5-1", Style::Latin),
        Err(ParseError::TagContradictsPage {
            work: Work::Pol,
            page: 1103,
            page_work: Some(Work::EN),
        })
    );
    assert_eq!(
        Locus::parse("Πολ. Α.1 1103b5-1", Style::Greek),
        Err(ParseError::TagContradictsPage {
            work: Work::Pol,
            page: 1103,
            page_work: Some(Work::EN),
        })
    );
    assert_eq!(
        Locus::parse("Poet. I.1 1447a5-1", Style::Latin),
        Err(ParseError::ChapterForm {
            work: Work::Poet,
            division: a1,
        })
    );
    assert_eq!(
        Locus::parse("Ποιητ. Α.1 1447a5-1", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Poet,
            division: a1,
        })
    );
    assert_eq!(
        Locus::parse("Α.1 1447a5-1", Style::Greek),
        Err(ParseError::ChapterForm {
            work: Work::Poet,
            division: a1,
        })
    );

    // Bad Bekker range (when tag, page bounds, and chapter form all hold).
    assert_eq!(
        Locus::parse("Β.1 1103b5-1", Style::Greek),
        Err(ParseError::BadRange)
    );
}

#[test]
fn malformed_loci_are_refused() {
    for (input, style) in [
        ("", Style::Greek),
        ("Πολ.", Style::Greek),
        ("Πολ. ", Style::Greek),
        ("Πολ.Γ.1", Style::Greek),
        ("Πολ., Γ.1 1275a7-8", Style::Greek),
        ("II.1 1103b1-5", Style::Greek),
        ("IΒ.1 1103b1-5", Style::Greek),
        ("Β.1.1 1103b1-5", Style::Greek),
        ("Β.0 1103b1", Style::Greek),
        ("Β.100 1103b1", Style::Greek),
        ("Β.4-2", Style::Greek),
        ("Β.4-4", Style::Greek),
        ("Β.1-4a", Style::Greek),
        ("Ἀθ. Πολ. 42.3-2", Style::Greek),
        ("Ἀθ. Πολ. 42.3-3", Style::Greek),
        ("Ἀθ. Πολ. 42.3.1", Style::Greek),
        ("26", Style::Greek),
        ("26 1103b1", Style::Greek),
        ("Β.1  1103b1", Style::Greek),
        ("Β.1\t1103b1", Style::Greek),
        (" Β.1 1103b1", Style::Greek),
        ("Β.1 1103b1 ", Style::Greek),
        ("Pol.  III.1", Style::Latin),
        ("Ath.Pol. 43.4", Style::Latin),
        ("IIII.1", Style::Latin),
        ("EN II.1.1 1103b1-5", Style::Latin),
    ] {
        assert_eq!(
            Locus::parse(input, style),
            Err(ParseError::Malformed),
            "{input:?} ({style:?})"
        );
    }
}

#[test]
fn carried_work_tag_semantics() {
    // Carried tag applies to untagged division.
    let top_i5 = Locus::parse_with_carried("I.5", Style::Latin, Some(Work::Top)).unwrap();
    assert_eq!(top_i5.work(), Work::Top);
    assert!(γράφει(&top_i5.display(Style::Latin), "Top. I.5"));

    // Carried tag yields to a Bekker page belonging to another work.
    let en_b1 = Locus::parse_with_carried("Β.1 1103b1", Style::Greek, Some(Work::Pol)).unwrap();
    assert_eq!(en_b1.work(), Work::EN);

    // Explicit tag overrides carried tag.
    let en_ne = Locus::parse_with_carried("NE I.10", Style::Latin, Some(Work::Pol)).unwrap();
    assert_eq!(en_ne.work(), Work::EN);

    // Carried bookless work admits chapter.section continuation.
    let ath = Locus::parse_with_carried("43.4", Style::Latin, Some(Work::AthPol)).unwrap();
    assert_eq!(ath.work(), Work::AthPol);
    assert!(γράφει(&ath.display(Style::Latin), "Ath. Pol. 43.4"));

    // Carried booked work does not turn a bare number into a chapter.
    assert_eq!(
        Locus::parse_with_carried("5", Style::Latin, Some(Work::Pol)),
        Err(ParseError::Malformed)
    );

    // Carried tag does not rescue a bare page-only Bekker coordinate.
    assert_eq!(
        Locus::parse_with_carried("1275a", Style::Greek, Some(Work::Pol)),
        Err(ParseError::Malformed)
    );
}

#[test]
fn locus_new_and_errors_implement_core_error() {
    fn assert_error<Err: core::error::Error>(err: Err) -> Err {
        err
    }

    assert_eq!(Locus::new(Work::EN, None, None), Err(ParseError::Malformed));

    let malformed = assert_error(ParseError::Malformed);
    assert!(γράφει(&malformed, "malformed locator component"));

    let bad_range = assert_error(ParseError::BadRange);
    assert!(γράφει(&bad_range, "range ends before it begins"));

    let chapter_form = assert_error(ParseError::ChapterForm {
        work: Work::Poet,
        division: Division::BookChapter(BookChapter::new(Book::new(1).unwrap(), 1).unwrap()),
    });
    assert!(γράφει(
        &chapter_form,
        "chapter form I.1 does not fit Poet."
    ));

    let tag_page = assert_error(ParseError::TagContradictsPage {
        work: Work::Pol,
        page: 1094,
        page_work: Some(Work::EN),
    });
    assert!(γράφει(
        &tag_page,
        "work tag Pol. contradicts Bekker page 1094 (EN)"
    ));

    let tag_unknown = assert_error(ParseError::TagContradictsPage {
        work: Work::EN,
        page: 1182,
        page_work: None,
    });
    assert!(γράφει(
        &tag_unknown,
        "work tag EN contradicts Bekker page 1182"
    ));

    let unknown_page = assert_error(ParseError::UnknownPage { page: 428 });
    assert!(γράφει(
        &unknown_page,
        "Bekker page 428 is outside the recognised works"
    ));

    let crosses_work = assert_error(ParseError::RangeCrossesWork {
        work: Work::EN,
        end_page: 1252,
        end_work: Some(Work::Pol),
    });
    assert!(γράφει(
        &crosses_work,
        "Bekker range in EN ends at page 1252 (Pol.)"
    ));

    let crosses_gap = assert_error(ParseError::RangeCrossesWork {
        work: Work::EN,
        end_page: 1182,
        end_work: None,
    });
    assert!(γράφει(
        &crosses_gap,
        "Bekker range in EN ends outside its pages at 1182"
    ));
}

#[test]
fn locus_total_order_follows_work_then_bekker_position() {
    let first = Locus::parse("Α.1 1094a1", Style::Greek).unwrap();
    let second = Locus::parse("1094a3", Style::Greek).unwrap();
    let third = Locus::parse("Β.1 1103b1-5", Style::Greek).unwrap();
    let fourth = Locus::parse("Πολ. Γ.7 1279a22-b10", Style::Greek).unwrap();
    assert!(first < second);
    assert!(second < third);
    assert!(third < fourth);
}

#[test]
fn utf8_multibyte_inputs_never_panic() {
    for weird in ["«»", "Α.1–", "—", "😀.1", "1103α1", "Πολ. 😀", "12–😀"] {
        assert!(Locus::parse(weird, Style::Greek).is_err());
        assert!(Locus::parse(weird, Style::Latin).is_err());
        assert!(Bekker::parse(weird).is_err());
        assert!(BekkerRange::parse(weird).is_err());
    }
}

#[test]
fn bekker_division_and_locus_overlap_and_containment() {
    let r_line = BekkerRange::parse("1107b28-29").unwrap();
    let r_adj = BekkerRange::parse("1107b29-31").unwrap();
    let r_disjoint = BekkerRange::parse("1107b30-31").unwrap();
    let r_col_b = BekkerRange::parse("1107b").unwrap();
    let r_col_a = BekkerRange::parse("1107a").unwrap();
    let r_cross = BekkerRange::parse("1107a33-b4").unwrap();

    assert!(r_line.overlaps(r_adj));
    assert!(!r_line.overlaps(r_disjoint));
    assert!(r_col_b.overlaps(r_line));
    assert!(r_col_b.contains(r_line));
    assert!(!r_line.contains(r_col_b));
    assert!(!r_col_a.overlaps(r_line));
    assert!(r_cross.overlaps(r_col_a));
    assert!(r_cross.overlaps(r_col_b));
    assert!(!r_col_b.contains(r_cross));

    let en_2_7 = Locus::parse("II.7", Style::Latin).unwrap();
    let en_2_7_8 = Locus::parse("II.7-8", Style::Latin).unwrap();
    let en_2_8 = Locus::parse("II.8", Style::Latin).unwrap();
    let en_2_7_line = Locus::parse("Β.7 1107b28-29", Style::Greek).unwrap();
    let en_bare_line = Locus::parse("1107b28", Style::Greek).unwrap();
    let pol_3_7 = Locus::parse("Pol. III.7", Style::Latin).unwrap();
    let ath_ch = Locus::parse("Ath. Pol. 41", Style::Latin).unwrap();
    let ath_sec = Locus::parse("Ath. Pol. 41.2", Style::Latin).unwrap();
    let ath_other = Locus::parse("Ath. Pol. 42.1", Style::Latin).unwrap();

    assert_eq!(en_2_7.overlaps(en_2_7_line), Some(true));
    assert_eq!(en_2_7_8.overlaps(en_2_8), Some(true));
    assert_eq!(en_2_8.overlaps(en_2_7_line), Some(false));
    assert_eq!(en_bare_line.overlaps(en_2_7_line), Some(true));
    assert_eq!(en_2_7.overlaps(en_bare_line), None);
    assert_eq!(pol_3_7.overlaps(en_2_7_line), Some(false));
    assert_eq!(ath_ch.overlaps(ath_sec), Some(true));
    assert_eq!(ath_ch.overlaps(ath_other), Some(false));
}

#[test]
fn const_parsing_matches_runtime_and_unicode_whitespace_is_exact() {
    const WORK: Option<Work> = Work::from_tag("Πολ.", Style::Greek);
    const BOOK: Option<Book> = Book::parse("Ζ", Style::Greek);
    const POINT: Result<Bekker, ParseError> = Bekker::parse("1139a3");
    const RANGE: Result<BekkerRange, ParseError> = BekkerRange::parse("1139a3-17");
    const LOCUS_GR: Result<Locus, ParseError> = Locus::parse("Ζ.2 1139a3-17", Style::Greek);
    const LOCUS_LA: Result<Locus, ParseError> = Locus::parse("Pol. III.7 1279a22-b10", Style::Latin);
    const CARRIED: Result<Locus, ParseError> =
        Locus::parse_with_carried("III.8 1279b34-1280a3", Style::Latin, Some(Work::Pol));

    for ch in '\0'..=char::MAX {
        assert_eq!(
            is_unicode_whitespace(ch as u32),
            ch.is_whitespace(),
            "whitespace mismatch for U+{:04X}",
            ch as u32
        );
    }

    assert_eq!(WORK, Some(Work::Pol));
    assert_eq!(BOOK, Book::new(6));
    assert!(POINT.is_ok());
    assert!(RANGE.is_ok());
    assert_eq!(LOCUS_GR, Locus::parse("Ζ.2 1139a3-17", Style::Greek));
    assert_eq!(LOCUS_LA, Locus::parse("Pol. III.7 1279a22-b10", Style::Latin));
    assert_eq!(
        CARRIED,
        Locus::parse("Pol. III.8 1279b34-1280a3", Style::Latin)
    );
}
