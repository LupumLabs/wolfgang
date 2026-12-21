use core::num::NonZeroUsize;

use super::TrainConfig;

impl TrainConfig {
    /// Optimiser steps over the fixed batch.
    #[must_use]
    pub const fn steps(&self) -> NonZeroUsize {
        self.steps
    }

    /// Adam learning rate.
    #[must_use]
    pub const fn learning_rate(&self) -> f64 {
        self.lr.get()
    }

    /// Rows in the single, fixed synthetic batch.
    #[must_use]
    pub const fn batch(&self) -> NonZeroUsize {
        self.batch
    }

    /// Backend RNG seed; fixes model initialisation and the synthetic batch.
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.seed
    }
}
