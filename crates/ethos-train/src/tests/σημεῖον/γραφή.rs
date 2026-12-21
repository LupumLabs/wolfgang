use burn::tensor::backend::Backend;
use burn::tensor::{Distribution, Tensor};
use std::error::Error;

use crate::μηχανή::{self, CLASSIFIER_INPUT, ΜηχανικὸνΒουλευτικόν};
use crate::{InferenceBackend, TrainError, train_and_save};

use super::super::δοκιμαστικὴ_διαμόρφωσις;
use super::temp_checkpoint;

#[test]
fn train_and_save_writes_loadable_checkpoint() {
    let config = δοκιμαστικὴ_διαμόρφωσις();
    let checkpoint = temp_checkpoint("trainsave");

    let summary = train_and_save(&config, &checkpoint).expect("ἄσκησις καὶ σφράγισις");
    assert!(summary.classifier_last() < summary.classifier_first());
    assert!(summary.autoencoder_last() < summary.autoencoder_first());

    let βουλευτικόν = ΜηχανικὸνΒουλευτικόν::from_checkpoint(&checkpoint).expect("φόρτωσις σημείου");
    let device = <InferenceBackend as Backend>::Device::default();
    let probe = Tensor::<InferenceBackend, 3>::random(
        [config.batch().get(), 1, CLASSIFIER_INPUT],
        Distribution::Normal(0.0, 1.0),
        &device,
    );
    let logits = βουλευτικόν
        .classifier()
        .forward(probe)
        .into_data()
        .to_vec::<f32>()
        .expect("logits → vec");
    assert_eq!(logits.len(), config.batch().get() * μηχανή::SPECTRUM_SIZE);
    assert!(logits.iter().all(|l| l.is_finite()));

    let _ = std::fs::remove_dir_all(checkpoint.dir());
}

#[test]
fn ἀποτυχία_καταλόγου_διακρίνεται_καὶ_φέρει_τὴν_αἰτίαν() {
    let blocker = temp_checkpoint("directory-error");
    std::fs::write(blocker.dir(), b"not a directory").expect("κωλύον ἀρχεῖον");
    let checkpoint = crate::μηχανή::Checkpoint::new(blocker.dir().join("child"));

    let error = train_and_save(&δοκιμαστικὴ_διαμόρφωσις(), &checkpoint)
        .expect_err("ἀρχεῖον ἀντὶ καταλόγου");

    assert!(matches!(error, TrainError::CreateDirectory(_)));
    assert!(error.source().is_some());
    assert_eq!(error.to_string(), "checkpoint directory creation failed");
    let _ = std::fs::remove_file(blocker.dir());
}
