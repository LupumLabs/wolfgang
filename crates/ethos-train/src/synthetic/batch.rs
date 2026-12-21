use burn::tensor::backend::Backend;
use burn::tensor::{Int, Tensor};

use ethos_infer::μηχανή::SPECTRUM_SIZE;

/// Synthetic labels: row `i` → class `i % SPECTRUM_SIZE`. Distinct input rows
/// mapped to distinct classes, so overfitting a single batch drives the
/// cross-entropy toward zero, a sharp signal that the gradient path is live.
pub(super) fn synthetic_targets<B: Backend>(batch: usize, device: &B::Device) -> Tensor<B, 1, Int> {
    let classes: Vec<i32> = (0..batch).map(|i| (i % SPECTRUM_SIZE) as i32).collect();
    Tensor::<B, 1, Int>::from_data(classes.as_slice(), device)
}
