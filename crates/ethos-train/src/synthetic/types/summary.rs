/// Outcome of a training run: the first and last logged losses per model, enough
/// to assert the loop reduced each objective without leaking burn tensors across
/// the API boundary.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct TrainSummary {
    classifier_first: f32,
    classifier_last: f32,
    autoencoder_first: f32,
    autoencoder_last: f32,
}

impl TrainSummary {
    pub(crate) fn new(classifier: &super::LossHistory, autoencoder: &super::LossHistory) -> Self {
        Self {
            classifier_first: classifier.first(),
            classifier_last: classifier.last(),
            autoencoder_first: autoencoder.first(),
            autoencoder_last: autoencoder.last(),
        }
    }

    /// Classifier loss before the first optimiser update.
    #[must_use]
    pub const fn classifier_first(&self) -> f32 {
        self.classifier_first
    }

    /// Classifier loss before the final optimiser update.
    #[must_use]
    pub const fn classifier_last(&self) -> f32 {
        self.classifier_last
    }

    /// Autoencoder loss before the first optimiser update.
    #[must_use]
    pub const fn autoencoder_first(&self) -> f32 {
        self.autoencoder_first
    }

    /// Autoencoder loss before the final optimiser update.
    #[must_use]
    pub const fn autoencoder_last(&self) -> f32 {
        self.autoencoder_last
    }
}
