use core::num::NonZeroUsize;

#[path = "accessors.rs"]
mod accessors;
#[path = "construction.rs"]
mod construction;
#[path = "learning_rate.rs"]
mod learning_rate;
use self::learning_rate::LearningRate;

/// Knobs for the synthetic training runs. Deterministic given `seed`: the backend
/// RNG is reseeded at the start of every run, so model init and the synthetic
/// batch are reproducible (the checkpoint round-trip test relies on this).
#[derive(Debug, Clone, Copy)]
pub struct TrainConfig {
    steps: NonZeroUsize,
    lr: LearningRate,
    batch: NonZeroUsize,
    seed: u64,
}
