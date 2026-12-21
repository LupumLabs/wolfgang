use super::{
    ExchangeAssessment, ExchangePair, ExchangeQuote, ExchangeRange, ExchangeRatio, assess_exchange,
};

const fn quote(lower: (u8, u8), upper: (u8, u8)) -> ExchangeQuote {
    ExchangeQuote {
        lower_num: lower.0,
        lower_den: lower.1,
        upper_num: upper.0,
        upper_den: upper.1,
    }
}

const fn exact(numerator: u8, denominator: u8) -> ExchangeQuote {
    quote((numerator, denominator), (numerator, denominator))
}

const fn ratio(numerator: u16, denominator: u16) -> ExchangeRatio {
    ExchangeRatio {
        numerator,
        denominator,
    }
}

#[test]
fn house_and_bed_use_the_same_ten_mina_unit() {
    assert_eq!(
        assess_exchange(exact(2, 1), exact(1, 10), None),
        ExchangeAssessment::Attainable(ExchangeRange {
            lower: ratio(2, 10),
            upper: ratio(2, 10),
        }),
    );
}

#[test]
fn closed_bands_keep_touching_endpoints_and_report_both_disjoint_directions() {
    let each = quote((2, 1), (3, 1));
    assert_eq!(
        assess_exchange(each, each, Some(exact(9, 1))),
        ExchangeAssessment::Attainable(ExchangeRange {
            lower: ratio(9, 1),
            upper: ratio(9, 1),
        }),
    );
    assert_eq!(
        assess_exchange(each, each, Some(quote((2, 1), (3, 1)))),
        ExchangeAssessment::DirectBelowPath,
    );
    assert_eq!(
        assess_exchange(each, each, Some(quote((10, 1), (11, 1)))),
        ExchangeAssessment::DirectAbovePath,
    );
}

#[test]
fn rejects_zero_and_reversed_quotes_in_their_input_order() {
    let unit = exact(1, 1);
    for malformed in [
        quote((0, 1), (1, 1)),
        quote((1, 0), (1, 1)),
        quote((1, 1), (0, 1)),
        quote((1, 1), (1, 0)),
        quote((3, 2), (4, 3)),
    ] {
        assert_eq!(
            assess_exchange(malformed, malformed, Some(malformed)),
            ExchangeAssessment::Invalid(ExchangePair::FirstSecond),
        );
        assert_eq!(
            assess_exchange(unit, malformed, Some(malformed)),
            ExchangeAssessment::Invalid(ExchangePair::SecondThird),
        );
        assert_eq!(
            assess_exchange(unit, unit, Some(malformed)),
            ExchangeAssessment::Invalid(ExchangePair::FirstThird),
        );
    }
}

#[test]
fn byte_products_fit_and_equal_unreduced_ratios_compare_equal() {
    let unit = exact(u8::MAX, u8::MAX);
    assert_eq!(
        assess_exchange(unit, unit, None),
        ExchangeAssessment::Attainable(ExchangeRange {
            lower: ratio(65_025, 65_025),
            upper: ratio(65_025, 65_025),
        }),
    );
    assert_eq!(
        assess_exchange(unit, unit, Some(exact(1, 1))),
        ExchangeAssessment::Attainable(ExchangeRange {
            lower: ratio(1, 1),
            upper: ratio(1, 1),
        }),
    );
}

fn within(lower: (u64, u64), upper: (u64, u64), value: (u64, u64)) -> bool {
    value.0 * lower.1 >= lower.0 * value.1 && value.0 * upper.1 <= upper.0 * value.1
}

fn accepts(quote: ExchangeQuote, value: (u64, u64)) -> bool {
    within(
        (u64::from(quote.lower_num), u64::from(quote.lower_den)),
        (u64::from(quote.upper_num), u64::from(quote.upper_den)),
        value,
    )
}

#[test]
fn ranges_match_enumerated_middle_values_at_every_sampled_ratio() {
    let endpoints = [(1, 2), (1, 1), (3, 2), (2, 1)];
    let bands: Vec<_> = endpoints
        .iter()
        .enumerate()
        .flat_map(|(first, &lower)| {
            endpoints[first..]
                .iter()
                .map(move |&upper| quote(lower, upper))
        })
        .collect();
    for &first in &bands {
        for &second in &bands {
            for direct in std::iter::once(None).chain(bands.iter().copied().map(Some)) {
                let assessment = assess_exchange(first, second, direct);
                let mut any = false;
                // Band endpoints are represented on this grid, including the
                // product endpoints. A feasible middle value can be chosen at
                // the first lower endpoint or at the target divided by the
                // second upper endpoint. Both fit the larger grid below.
                for numerator in 1..=9 {
                    for denominator in 1..=4 {
                        let value = (numerator, denominator);
                        let admitted = direct.is_none_or(|terms| accepts(terms, value))
                            && (1..=18).any(|middle_num| {
                                (1..=12).any(|middle_den| {
                                    accepts(first, (middle_num, middle_den))
                                        && accepts(
                                            second,
                                            (numerator * middle_den, denominator * middle_num),
                                        )
                                })
                            });
                        any |= admitted;
                        let reported = match assessment {
                            ExchangeAssessment::Attainable(range) => within(
                                (
                                    u64::from(range.lower.numerator),
                                    u64::from(range.lower.denominator),
                                ),
                                (
                                    u64::from(range.upper.numerator),
                                    u64::from(range.upper.denominator),
                                ),
                                value,
                            ),
                            _ => false,
                        };
                        assert_eq!(
                            reported, admitted,
                            "{first:?}, {second:?}, {direct:?} at {value:?}"
                        );
                    }
                }
                assert_eq!(matches!(assessment, ExchangeAssessment::Attainable(_)), any);
            }
        }
    }
}
