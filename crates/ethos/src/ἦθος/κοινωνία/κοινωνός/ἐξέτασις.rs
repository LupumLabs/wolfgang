use minerva::metis::Event;

use crate::ἦθος::λάθη::ΚοινωνίαςΛάθος;

use super::super::{ΒεβαιωμένονΠεπραγμένον, Πεπραγμένον};
use super::Κοινωνός;

impl Κοινωνός {
    pub(super) fn ἐξετάζειν_συμβάν(
        &self,
        συμβάν: Event<Πεπραγμένον>,
    ) -> Result<Event<ΒεβαιωμένονΠεπραγμένον>, ΚοινωνίαςΛάθος> {
        let Event {
            stamp,
            deps,
            payload,
        } = συμβάν;
        let payload = ΒεβαιωμένονΠεπραγμένον::try_from(payload)
            .map_err(|_| ΚοινωνίαςΛάθος::ἌκυρονΠεπραγμένον)?;
        let πεπραγμένον = payload.as_ref();
        if let Some(πολίτευμα) = &self.πολίτευμα {
            let Some(ταὐτότης) = πολίτευμα.ταὐτότης(πεπραγμένον.σταθμός())
            else {
                return Err(ΚοινωνίαςΛάθος::ΞένοςΣταθμός);
            };
            let ἐγγεγραμμένη = ταὐτότης.ἀριθμός();
            for φερομένη in [πεπραγμένον.χρόνος().station_id(), stamp.station_id()]
            {
                if φερομένη != ἐγγεγραμμένη {
                    return Err(ΚοινωνίαςΛάθος::ἈλλοτρίαΤαὐτότης {
                        ἐγγεγραμμένη,
                        φερομένη,
                    });
                }
            }
        }
        Ok(Event {
            stamp,
            deps,
            payload,
        })
    }
}
