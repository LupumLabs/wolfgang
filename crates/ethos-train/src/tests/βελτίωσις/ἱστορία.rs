use std::error::Error;

use crate::{
    CheckpointModel, TrainConfig, TrainError, TrainingError, train_autoencoder, train_classifier,
};

#[test]
fn μία_βαθμὶς_ἔχει_τὸ_αὐτὸ_πρῶτον_καὶ_ἔσχατον_λάθος() {
    let config = TrainConfig::new(1, 1e-2, 1, 7).expect("κυρία διαμόρφωσις");

    let (_, losses) = train_classifier(&config).expect("πεπερασμένη ἄσκησις");

    assert_eq!(losses.iter().count(), 1);
    assert_eq!(losses.first(), losses.last());
}

#[test]
fn μὴ_πεπερασμένον_λάθος_διακρίνεται_πρὸ_τῆς_ἱστορίας() {
    let config = TrainConfig::new(2, f64::MAX, 1, 7).expect("κυρία διαμόρφωσις");

    let error = match train_autoencoder(&config) {
        Err(error) => error,
        Ok(_) => panic!("ἡ ἄσκησις ἔδει ἀποκλῖναι"),
    };

    assert!(matches!(
        error,
        TrainingError::NonFiniteLoss {
            model: CheckpointModel::Autoencoder,
            step,
        } if step.get() == 2
    ));
    assert_eq!(
        error.to_string(),
        "autoencoder loss became non-finite at step 2"
    );
    let outer = TrainError::from(error);
    assert_eq!(
        outer.to_string(),
        "training failed: autoencoder loss became non-finite at step 2"
    );
    assert!(outer.source().is_some());
}
