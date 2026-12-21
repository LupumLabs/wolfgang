use core::num::NonZeroUsize;

/// Reception knobs for a `Κοινωνός`, tunable per deployment (no Aristotelian
/// referent, hence English, like `HabituationCurve`).
///
/// Defaults are documented, not derived from the text: `max_forward_skew` is
/// interpreted in the clock's `TimeSource` physical unit (60 000 ≙ one minute
/// under a millisecond wall clock; tick-counter tests want small values), and
/// `capacity` bounds the live reception backlog (`Ideal::try_insert`), with the
/// on-full *policy* (drop, defer, retry) left to the caller.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReceptionBounds {
    /// Upper bound on how far ahead of the local clock a received stamp may
    /// run (`Clock::try_observe`); beyond it the event is rejected untouched.
    pub max_forward_skew: u64,
    /// Maximum buffered (received, not yet causally deliverable) events.
    pub capacity: NonZeroUsize,
}

impl Default for ReceptionBounds {
    fn default() -> Self {
        Self {
            max_forward_skew: 60_000,
            capacity: NonZeroUsize::new(1024).expect("nonzero literal"),
        }
    }
}
