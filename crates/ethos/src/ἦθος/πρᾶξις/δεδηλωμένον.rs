extern crate alloc;

use alloc::string::String;

use crate::ἦθος::{Ἕλξις, ἨθικὸνΦάντασμα, ἨθικὸνΦάσμα};

// Ἡ ἕλξις τῷ τῆς τριάδος μέσῳ τέλει συνδέδεται (Β.9 1109b4-7).
// Συμφωνία τῶν δεδηλωμένων, οὐ κρίσις τοῦ ὀρθῶς πράττειν.
#[derive(Clone, PartialEq)]
pub(in crate::ἦθος) struct DeclaredAim<T> {
    aim: T,
    pull: Option<Ἕλξις>,
}

impl<T> DeclaredAim<T> {
    #[must_use]
    pub(in crate::ἦθος) const fn aim(&self) -> &T {
        &self.aim
    }

    #[must_use]
    pub(in crate::ἦθος) const fn pull(&self) -> Option<Ἕλξις> {
        self.pull
    }
}

impl<T: ἨθικὸνΦάντασμα> DeclaredAim<T> {
    pub(in crate::ἦθος) fn new(aim: T, pull: Option<Ἕλξις>) -> Option<Self> {
        let φάσμα = pull.map(|_| aim.εἰς_ἠθικὸν_φάσμα());
        if !permits_pull(φάσμα, pull) {
            return None;
        }
        Some(Self { aim, pull })
    }

    #[must_use]
    pub(in crate::ἦθος) fn erase(&self) -> DeclaredAim<String> {
        DeclaredAim {
            aim: String::from(self.aim.ὄνομα()),
            pull: self.pull,
        }
    }
}

impl DeclaredAim<String> {
    pub(in crate::ἦθος) fn from_name(aim: String, pull: Option<Ἕλξις>) -> Option<Self> {
        let φάσμα = match pull {
            None => None,
            Some(_) => ἨθικὸνΦάσμα::ἀπὸ_ὀνόματος(&aim),
        };
        if !permits_pull(φάσμα, pull) {
            return None;
        }
        Some(Self { aim, pull })
    }
}

#[must_use]
pub(in crate::ἦθος) const fn permits_pull(
    aim: Option<ἨθικὸνΦάσμα>,
    pull: Option<Ἕλξις>,
) -> bool {
    match pull {
        None => true,
        Some(_) => match aim {
            Some(aim) => Ἕλξις::ἁρμόζει(aim),
            None => false,
        },
    }
}
