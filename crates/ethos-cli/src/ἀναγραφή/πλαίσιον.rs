use std::io;

use plethos::pinax::{Event, EventPrefix};

/// Πλήρεις ἐγγραφαὶ καὶ τὸ μετ' αὐτὰ πέρας.
pub(super) struct Ἀνάκτησις {
    pub(super) ἐγγραφαί: Vec<Event>,
    pub(super) πλῆρες_μῆκος: usize,
}

/// Πλαισιοῖ μίαν [`Event`] εἰς τὴν κανονικὴν τοῦ `pinax` μορφήν.
pub(super) fn frame(ἐγγραφή: &Event) -> Vec<u8> {
    ἐγγραφή.to_bytes()
}

/// Ἀποκωδικεύει διαδοχικὰ κανονικὰ πλαίσια εἰς [`Event`].
///
/// Μόνον μελλοντελὲς κολοβὸν τελευταῖον πλαίσιον διακόπτει τὴν ἀνάγνωσιν· ὁ καλέσας
/// τὰς μετὰ τὸ `πλῆρες_μῆκος` ὀκτάδας ἀποκόπτει πρὸ νέας προσθήκης. Ἄκυρον
/// τέλος φθορά ἐστιν, οὐ τεκμήριον κολοβῆς γραφῆς.
pub(super) fn recover(mut ὀκτάδες: &[u8]) -> io::Result<Ἀνάκτησις> {
    let συνολικόν = ὀκτάδες.len();
    let mut ἐγγραφαί = Vec::new();
    while !ὀκτάδες.is_empty() {
        match Event::from_prefix(ὀκτάδες) {
            Ok(EventPrefix::Complete { event, tail }) => {
                ἐγγραφαί.push(event);
                ὀκτάδες = tail;
            }
            Ok(EventPrefix::Incomplete(_)) => break,
            Err(_) => return Err(φθορά()),
        }
    }
    Ok(Ἀνάκτησις {
        ἐγγραφαί,
        πλῆρες_μῆκος: συνολικόν - ὀκτάδες.len(),
    })
}

#[cfg(test)]
pub(super) fn unframe(ὀκτάδες: &[u8]) -> io::Result<Vec<Event>> {
    recover(ὀκτάδες).map(|ἀνάκτησις| ἀνάκτησις.ἐγγραφαί)
}

/// Σφάλμα φθαρμένης ἀναγραφῆς (πλῆρες πλαίσιον, ἀλλ' ἄκυρον περιεχόμενον).
fn φθορά() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "ethos-cli: διεφθαρμένη ἀναγραφή (ἄκυρον πλαίσιον)",
    )
}
