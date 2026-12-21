use core::num::NonZeroUsize;

use burn::module::Module;
use burn::nn::{Linear, LinearConfig};
use burn::tensor::Tensor;
use burn::tensor::backend::Backend;

use super::super::EMBED_DIM;

/// Embedding autoencoder: refines an ἔνθεσις through a bottleneck.
///
/// The reconstruction objective lives in `ethos-train`; here it is just the
/// definition that inference and training share.
#[derive(Module, Debug)]
pub struct EmbeddingAutoencoder<B: Backend> {
    encoder: Linear<B>,
    decoder: Linear<B>,
}

impl<B: Backend> EmbeddingAutoencoder<B> {
    /// Initialise a fresh autoencoder on `device` with the given bottleneck width.
    #[must_use]
    pub fn new(hidden: NonZeroUsize, device: &B::Device) -> Self {
        let hidden = hidden.get();
        let encoder = LinearConfig::new(EMBED_DIM, hidden).init(device);
        let decoder = LinearConfig::new(hidden, EMBED_DIM).init(device);
        Self { encoder, decoder }
    }

    /// Forward pass: `[batch, EMBED_DIM]` → `[batch, EMBED_DIM]`.
    #[must_use]
    pub fn forward(&self, input: Tensor<B, 2>) -> Tensor<B, 2> {
        let hidden = self.encoder.forward(input);
        self.decoder.forward(hidden)
    }
}
