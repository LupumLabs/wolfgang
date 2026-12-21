use crate::{train_autoencoder, train_classifier};

use super::super::δοκιμαστικὴ_διαμόρφωσις;

#[test]
fn classifier_loss_decreases() {
    let (_, losses) = train_classifier(&δοκιμαστικὴ_διαμόρφωσις()).expect("πεπερασμένη ἄσκησις");
    assert!(
        losses.iter().all(|l| l.is_finite()),
        "λάθος μὴ πεπερασμένον"
    );
    assert!(
        losses.last() < losses.first(),
        "ἡ ἄσκησις οὐκ ἐμείωσε τὸ λάθος: {} → {}",
        losses.first(),
        losses.last(),
    );
}

#[test]
fn autoencoder_loss_decreases() {
    let (_, losses) = train_autoencoder(&δοκιμαστικὴ_διαμόρφωσις()).expect("πεπερασμένη ἄσκησις");
    assert!(
        losses.iter().all(|l| l.is_finite()),
        "λάθος μὴ πεπερασμένον"
    );
    assert!(
        losses.last() < losses.first(),
        "ἡ ἀνακατασκευὴ οὐκ ἐβελτιώθη: {} → {}",
        losses.first(),
        losses.last(),
    );
}
