use crate::{TrainConfig, TrainConfigError};

#[test]
fn μηδενικὰ_πλήθη_ἀπορρίπτονται() {
    assert_eq!(
        TrainConfig::new(0, 1e-2, 8, 7).expect_err("μηδενικὰ βήματα"),
        TrainConfigError::ZeroSteps
    );
    assert_eq!(
        TrainConfig::new(60, 1e-2, 0, 7).expect_err("μηδενικὴ ἀγέλη"),
        TrainConfigError::ZeroBatch
    );
}

#[test]
fn μὴ_θετικὸς_πεπερασμένος_λόγος_ἀπορρίπτεται() {
    for lr in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            TrainConfig::new(60, lr, 8, 7).expect_err("ἄκυρος λόγος"),
            TrainConfigError::InvalidLearningRate
        );
    }
}

#[test]
fn κυρία_διαμόρφωσις_ἀποδίδωσι_τὰ_δεδομένα() {
    let config = TrainConfig::new(60, 1e-2, 8, 7).expect("κυρία διαμόρφωσις");

    assert_eq!(config.steps().get(), 60);
    assert_eq!(config.learning_rate(), 1e-2);
    assert_eq!(config.batch().get(), 8);
    assert_eq!(config.seed(), 7);
}
