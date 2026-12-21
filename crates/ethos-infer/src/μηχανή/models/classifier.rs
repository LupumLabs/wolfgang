use core::num::NonZeroUsize;

use burn::module::Module;
use burn::nn::lstm::{Lstm, LstmConfig};
use burn::nn::{Linear, LinearConfig};
use burn::tensor::Tensor;
use burn::tensor::backend::Backend;

use super::super::{CLASSIFIER_INPUT, SPECTRUM_SIZE};

/// LSTM classifier: an ἦθος-tagged ἔνθεσις (`CLASSIFIER_INPUT` features) → logits
/// over the `SPECTRUM_SIZE` ἠθικὰ φάσματα.
///
/// Generic over the backend so `ethos-train` can instantiate it under an
/// autodiff backend; `ethos-infer` instantiates it over `NdArray`.
#[derive(Module, Debug)]
pub struct EthicalClassifier<B: Backend> {
    rnn: Lstm<B>,
    output: Linear<B>,
}

impl<B: Backend> EthicalClassifier<B> {
    /// Initialise a fresh classifier on `device` with the given hidden width.
    #[must_use]
    pub fn new(hidden_size: NonZeroUsize, device: &B::Device) -> Self {
        let hidden_size = hidden_size.get();
        let rnn = LstmConfig::new(CLASSIFIER_INPUT, hidden_size, true).init(device);
        let output = LinearConfig::new(hidden_size, SPECTRUM_SIZE).init(device);
        Self { rnn, output }
    }

    /// Forward pass: `[batch, seq, CLASSIFIER_INPUT]` → `[batch, SPECTRUM_SIZE]`,
    /// reading the last timestep of every batch row.
    ///
    /// Training feeds real batches, so the last timestep is taken across all rows.
    #[must_use]
    pub fn forward(&self, input: Tensor<B, 3>) -> Tensor<B, 2> {
        let (output, _) = self.rnn.forward(input, None);
        let [batch, seq, _hidden] = output.dims();
        let last = output.slice([0..batch, (seq - 1)..seq]);
        self.output.forward(last.squeeze::<2>(1))
    }
}
