use core::num::NonZeroUsize;

#[path = "loss.rs"]
mod loss;
pub(crate) use self::loss::Loss;

/// Per-step losses from one training run.
///
/// A history is non-empty because [`super::TrainConfig`] requires at least one
/// optimiser step, and every stored loss is finite. The first value is stored
/// separately so callers never need indexing or an optional endpoint.
#[derive(Debug, Clone, PartialEq)]
pub struct LossHistory {
    first: Loss,
    rest: Vec<Loss>,
}

impl LossHistory {
    pub(crate) fn from_steps(values: Vec<Loss>, expected: NonZeroUsize) -> Self {
        assert_eq!(
            values.len(),
            expected.get(),
            "training must record exactly one loss per configured step",
        );
        let mut values = values.into_iter();
        let first = values
            .next()
            .expect("a non-zero configured step count records a first loss");
        Self {
            first,
            rest: values.collect(),
        }
    }

    /// Loss recorded before the first optimiser update.
    #[must_use]
    pub const fn first(&self) -> f32 {
        self.first.get()
    }

    /// Loss recorded before the final optimiser update.
    #[must_use]
    pub fn last(&self) -> f32 {
        self.rest.last().copied().unwrap_or(self.first).get()
    }

    /// Losses in optimiser-step order.
    pub fn iter(&self) -> impl Iterator<Item = f32> + '_ {
        core::iter::once(self.first)
            .chain(self.rest.iter().copied())
            .map(Loss::get)
    }
}
