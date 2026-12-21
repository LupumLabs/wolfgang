use burn::module::Module;
use burn::tensor::backend::Backend;
use burn::tensor::{Distribution, Tensor};

use crate::μηχανή::{
    self, CLASSIFIER_INPUT, Checkpoint, EMBED_DIM, ΜηχανικὸνΒουλευτικόν
};
use crate::{InferenceBackend, train_autoencoder, train_classifier};

use super::super::δοκιμαστικὴ_διαμόρφωσις;
use super::temp_checkpoint;

#[test]
fn checkpoint_round_trips_into_inference() {
    let config = δοκιμαστικὴ_διαμόρφωσις();
    let checkpoint = temp_checkpoint("roundtrip");
    let device = <InferenceBackend as Backend>::Device::default();

    let (classifier, _) = train_classifier(&config).expect("πεπερασμένη ἄσκησις");
    let (autoencoder, _) = train_autoencoder(&config).expect("πεπερασμένη ἄσκησις");

    std::fs::create_dir_all(checkpoint.dir()).expect("σημεῖον dir");
    let recorder = Checkpoint::recorder();
    classifier
        .clone()
        .save_file(checkpoint.classifier_path(), &recorder)
        .expect("σφράγισις classifier");
    autoencoder
        .clone()
        .save_file(checkpoint.autoencoder_path(), &recorder)
        .expect("σφράγισις autoencoder");

    let βουλευτικόν = ΜηχανικὸνΒουλευτικόν::from_checkpoint(&checkpoint).expect("φόρτωσις σημείου");

    let probe = Tensor::<InferenceBackend, 3>::random(
        [config.batch().get(), 1, CLASSIFIER_INPUT],
        Distribution::Normal(0.0, 1.0),
        &device,
    );
    let loaded = βουλευτικόν
        .classifier()
        .forward(probe.clone())
        .into_data()
        .to_vec::<f32>()
        .expect("logits → vec");
    let original = classifier
        .forward(probe)
        .into_data()
        .to_vec::<f32>()
        .expect("logits → vec");
    assert_eq!(loaded.len(), config.batch().get() * μηχανή::SPECTRUM_SIZE);
    for (a, b) in loaded.iter().zip(&original) {
        assert!(
            (a - b).abs() < 1e-6,
            "classifier weights drifted: {a} vs {b}"
        );
    }

    let probe = Tensor::<InferenceBackend, 2>::random(
        [config.batch().get(), EMBED_DIM],
        Distribution::Normal(0.0, 1.0),
        &device,
    );
    let loaded = βουλευτικόν
        .refiner()
        .forward(probe.clone())
        .into_data()
        .to_vec::<f32>()
        .expect("recon → vec");
    let original = autoencoder
        .forward(probe)
        .into_data()
        .to_vec::<f32>()
        .expect("recon → vec");
    for (a, b) in loaded.iter().zip(&original) {
        assert!(
            (a - b).abs() < 1e-6,
            "autoencoder weights drifted: {a} vs {b}"
        );
    }

    let _ = std::fs::remove_dir_all(checkpoint.dir());
}
