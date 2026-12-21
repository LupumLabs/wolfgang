//! Ὃ δύναται πρῶτον εἶναι καθ᾽ ἑκάστην ὁδόν (Γ.3 1112b15-25).

use super::deliberation::Route;
use crate::{first_under, starter_masks};

#[path = "display/tests.rs"]
mod tests;

/// Ἑκάστη τάξις ἓν δείκνυσιν. Ἡ ὁδὸς αὐτὴ οὐ μένει παρὰ τῷ θεωμένῳ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FirstDisplay([u32; 8]);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FirstEvidence {
    Established,
    Excluded,
    Open,
}

impl Route {
    pub(super) fn display(&self) -> FirstDisplay {
        let masks = starter_masks();
        let mut starts = self.starters();
        let mut firsts = [starts.next().expect("ἡ ὁδὸς ἔχει ἀρχήν"); 8];
        for step in starts {
            for (first, mask) in firsts.iter_mut().zip(masks) {
                *first = first_under(mask, *first, step);
            }
        }
        FirstDisplay(firsts)
    }
}

impl FirstDisplay {
    /// Ἕκαστον τῶν φανέντων ἅπαξ, κἂν πολλάκις φαίνηται.
    pub(super) fn shown(&self) -> impl Iterator<Item = u32> + '_ {
        self.0
            .iter()
            .enumerate()
            .filter_map(|(i, &x)| (!self.0[..i].contains(&x)).then_some(x))
    }

    /// Ἄνευ ὅρου τοῦ πλήθους, ὅσα μὲν φαίνεται καὶ ὅσα ἀδύνατα, τὰ δ᾽ ἄδηλα.
    pub(super) fn evidence(&self, step: u32) -> FirstEvidence {
        if self.0.contains(&step) {
            FirstEvidence::Established
        } else if self
            .0
            .iter()
            .zip(starter_masks())
            .any(|(&first, mask)| first_under(mask, first, step) != first)
        {
            FirstEvidence::Excluded
        } else {
            FirstEvidence::Open
        }
    }
}
