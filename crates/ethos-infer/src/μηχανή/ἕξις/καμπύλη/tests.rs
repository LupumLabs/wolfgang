use super::{HabituationCurve, HabituationCurveError, HabituationParameter};

#[test]
fn ἡ_προκαθορισμένη_καμπύλη_ἀνακυκλεῖται_διὰ_τοῦ_οἰκοδόμου() {
    assert_eq!(
        HabituationCurve::builder().build(),
        Ok(HabituationCurve::DEFAULT)
    );
}

#[test]
fn μὴ_πεπερασμένον_ἢ_ἐκτὸς_μονάδος_μέγεθος_ἀπορρίπτεται() {
    for (parameter, builder) in [
        (
            HabituationParameter::BaseRate,
            HabituationCurve::builder().base_rate(f32::NAN),
        ),
        (
            HabituationParameter::FloorRate,
            HabituationCurve::builder().floor_rate(f32::INFINITY),
        ),
        (
            HabituationParameter::FirmnessGain,
            HabituationCurve::builder().firmness_gain(-0.1),
        ),
        (
            HabituationParameter::UnlikeFirmnessWeight,
            HabituationCurve::builder().unlike_firmness_weight(1.1),
        ),
        (
            HabituationParameter::PrimaryWeight,
            HabituationCurve::builder().primary_weight(1.1),
        ),
        (
            HabituationParameter::SupportWeight,
            HabituationCurve::builder().support_weight(-0.1),
        ),
        (
            HabituationParameter::DeadZone,
            HabituationCurve::builder().dead_zone(1.1),
        ),
    ] {
        assert!(matches!(
            builder.build(),
            Err(HabituationCurveError::OutOfRange {
                parameter: actual,
                ..
            }) if actual == parameter
        ));
    }
}

#[test]
fn αἱ_σχετικαὶ_τάξεις_φυλάττονται() {
    assert_eq!(
        HabituationCurve::builder().floor_rate(0.5).build(),
        Err(HabituationCurveError::FloorRateExceedsBaseRate)
    );
    assert_eq!(
        HabituationCurve::builder()
            .primary_weight(0.4)
            .support_weight(0.5)
            .build(),
        Err(HabituationCurveError::SupportWeightExceedsPrimaryWeight)
    );
}

#[test]
fn τὸ_τοῦ_ἀνομοίου_βάρος_προκαθορισμένως_μηδέν() {
    assert_eq!(
        HabituationCurve::DEFAULT.unlike_firmness_weight().to_bits(),
        0.0_f32.to_bits()
    );
    for value in [0.0_f32, 1.0] {
        let curve = HabituationCurve::builder()
            .unlike_firmness_weight(value)
            .build()
            .expect("κυρία καμπύλη");
        assert_eq!(curve.unlike_firmness_weight().to_bits(), value.to_bits());
        assert_eq!(curve == HabituationCurve::DEFAULT, value == 0.0);
    }
}
