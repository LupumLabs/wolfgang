use core::num::NonZeroUsize;

use burn::module::AutodiffModule;
use burn::nn::loss::{MseLoss, Reduction};
use burn::optim::{AdamConfig, GradientsParams, Optimizer};
use burn::tensor::backend::Backend;
use burn::tensor::{Distribution, ElementConversion, Tensor};

use ethos_infer::μηχανή::{
    AUTOENCODER_HIDDEN, CheckpointModel, EMBED_DIM, EmbeddingAutoencoder,
};

use super::super::error::TrainingError;
use super::super::types::{Loss, LossHistory, TrainConfig};
use crate::{InferenceBackend, TrainingBackend};

/// Trains the autoencoder to reconstruct one fixed synthetic batch. Returns the
/// trained module on the inference backend, together with the per-step MSE losses.
///
/// # Errors
///
/// Returns [`TrainingError::NonFiniteLoss`] at the first numerically divergent
/// objective.
pub fn train_autoencoder(
    config: &TrainConfig,
) -> Result<(EmbeddingAutoencoder<InferenceBackend>, LossHistory), TrainingError> {
    TrainingBackend::seed(config.seed());
    let device = <TrainingBackend as Backend>::Device::default();
    let batch = config.batch().get();
    let steps = config.steps().get();

    let mut model = EmbeddingAutoencoder::<TrainingBackend>::new(AUTOENCODER_HIDDEN, &device);
    let data = Tensor::<TrainingBackend, 2>::random(
        [batch, EMBED_DIM],
        Distribution::Normal(0.0, 1.0),
        &device,
    );

    let mse = MseLoss::new();
    let mut optim =
        AdamConfig::new().init::<TrainingBackend, EmbeddingAutoencoder<TrainingBackend>>();

    let mut losses = Vec::with_capacity(steps);
    for index in 0..steps {
        let recon = model.forward(data.clone());
        let loss = mse.forward(recon, data.clone(), Reduction::Mean);
        let step = NonZeroUsize::new(index + 1).expect("one-based step is non-zero");
        let value = loss.clone().into_scalar().elem::<f32>();
        let value = Loss::new(value).ok_or(TrainingError::NonFiniteLoss {
            model: CheckpointModel::Autoencoder,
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
