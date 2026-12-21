use core::num::NonZeroU32;

/// Ταὐτότης σταθμοῦ, ἀεὶ μὴ μηδέν, ὡς ἀπαιτεῖ ὁ χρονιστής.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ταὐτότης(NonZeroU32);

impl Ταὐτότης {
    /// `None` ἐὰν μηδέν.
    #[must_use]
    pub const fn νέα(ταὐτότης: u32) -> Option<Self> {
        match NonZeroU32::new(ταὐτότης) {
            Some(μὴ_μηδέν) => Some(Self(μὴ_μηδέν)),
            None => None,
        }
    }

    /// Ὁ ἀριθμὸς τῆς ταὐτότητος, ἀεὶ μὴ μηδέν.
    #[must_use]
    pub const fn ἀριθμός(self) -> u32 {
        self.0.get()
    }
}
