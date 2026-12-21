use core::num::NonZeroUsize;

use burn::module::AutodiffModule;
use burn::nn::loss::CrossEntropyLossConfig;
use burn::optim::{AdamConfig, GradientsParams, Optimizer};
use burn::tensor::backend::Backend;
use burn::tensor::{Distribution, ElementConversion, Tensor};

use ethos_infer::μηχανή::{
    CLASSIFIER_HIDDEN, CLASSIFIER_INPUT, CheckpointModel, EthicalClassifier,
};

use super::super::batch::synthetic_targets;
use super::super::error::TrainingError;
use super::super::types::{Loss, LossHistory, TrainConfig};
use crate::{InferenceBackend, TrainingBackend};

/// Trains the classifier by overfitting one fixed synthetic batch. Returns the
/// trained module projected onto the inference backend (ready to checkpoint),
/// together with the per-step cross-entropy losses.
///
/// # Errors
///
/// Returns [`TrainingError::NonFiniteLoss`] at the first numerically divergent
/// objective.
pub fn train_classifier(
    config: &TrainConfig,
) -> Result<(EthicalClassifier<InferenceBackend>, LossHistory), TrainingError> {
    TrainingBackend::seed(config.seed());
    let device = <TrainingBackend as Backend>::Device::default();
    let batch = config.batch().get();
    let steps = config.steps().get();

    let mut model = EthicalClassifier::<TrainingBackend>::new(CLASSIFIER_HIDDEN, &device);
    let inputs = Tensor::<TrainingBackend, 3>::random(
        [batch, 1, CLASSIFIER_INPUT],
        Distribution::Normal(0.0, 1.0),
        &device,
    );
    let targets = synthetic_targets::<TrainingBackend>(batch, &device);

    let loss_fn = CrossEntropyLossConfig::new().init(&device);
    let mut optim = AdamConfig::new().init::<TrainingBackend, EthicalClassifier<TrainingBackend>>();

    let mut losses = Vec::with_capacity(steps);
    for index in 0..steps {
        let logits = model.forward(inputs.clone());
        let loss = loss_fn.forward(logits, targets.clone());
        let step = NonZeroUsize::new(index + 1).expect("one-based step is non-zero");
        let value = loss.clone().into_scalar().elem::<f32>();
        let value = Loss::new(value).ok_or(TrainingError::NonFiniteLoss {
            model: CheckpointModel::Classifier,
            step,
        })?;
        losses.push(value);

        let grads = GradientsParams::from_grads(loss.backward(), &model);
        model = optim.step(config.learning_rate(), model, grads);
    }

    Ok((
        model.valid(),
        LossHistory::from_steps(losses, config.steps()),
    ))
}
