extern crate alloc;

use alloc::string::String;
use alloc::sync::Arc;

use half::f16;
use ndarray::Array1;

use super::{Περί, ΠερὶΠάροχος};
use crate::ἦθος::λάθη::ΒουλεύσεωςΛάθος;

pub(super) struct ΠερὶΟἰκοδόμος<'a> {
    πάροχος: &'a ΠερὶΠάροχος,
    πρωτότυπον: Arc<str>,
    ἔνθεσις: Array1<f16>,
    σύστημα: Option<Arc<str>>,
}

impl<'a> ΠερὶΟἰκοδόμος<'a> {
    pub(super) fn new(
        πάροχος: &'a ΠερὶΠάροχος,
        πρωτότυπον: impl Into<String>,
        ἔνθεσις: Array1<f16>,
    ) -> Self {
        Self {
            πάροχος,
            πρωτότυπον: Arc::from(πρωτότυπον.into()),
            ἔνθεσις,
            σύστημα: None,
        }
    }

    pub(super) fn μετὰ_συστήματος(
        mut self, σύστημα: impl Into<String>
    ) -> Self {
        self.σύστημα = Some(Arc::from(σύστημα.into()));
        self
    }

    pub(super) fn βελτιοῦν_ἔνθεσιν(
        mut self,
    ) -> Result<Self, ΒουλεύσεωςΛάθος> {
        self.ἐλέγχειν_διάστασιν(&self.ἔνθεσις)?;
        let ἔνθεσις = self
            .πάροχος
            .βουλευτικόν
            .βελτιοῦν_ἔνθεσιν(self.πρωτότυπον.as_ref(), &self.ἔνθεσις)?;
        self.ἐλέγχειν_διάστασιν(&ἔνθεσις)?;
        self.ἔνθεσις = ἔνθεσις;
        Ok(self)
    }

    pub(super) fn οἰκοδομεῖν(self) -> Result<Περί, ΒουλεύσεωςΛάθος> {
        let σύστημα = self
            .σύστημα
            .unwrap_or_else(|| self.πάροχος.προκαθορισμένον_σύστημα.clone());
        Περί::νέον(self.πρωτότυπον, self.ἔνθεσις, σύστημα).map_err(Into::into)
    }

    fn ἐλέγχειν_διάστασιν(
        &self,
        ἔνθεσις: &Array1<f16>,
    ) -> Result<(), ΒουλεύσεωςΛάθος> {
        let ἀναμενομένη = self.πάροχος.βουλευτικόν.διάστασις_ἐνθέσεως();
        if ἔνθεσις.len() == ἀναμενομένη {
            return Ok(());
        }
        Err(ΒουλεύσεωςΛάθος::ἈσύμβατοςΔιάστασις {
            ἀναμενομένη,
            δοθεῖσα: ἔνθεσις.len(),
        })
    }
}
