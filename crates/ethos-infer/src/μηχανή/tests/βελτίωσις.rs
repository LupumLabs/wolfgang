use ethos::ἦθος::Βουλευτικόν;
use ethos::ἦθος::λάθη::{ΒουλεύσεωςΛάθος, ἘνθέσεωςΛάθος};
use half::f16;
use ndarray::Array1;

use super::super::{EMBED_DIM, ΜηχανικὸνΒουλευτικόν};

#[test]
fn βελτιοῦν_ἔνθεσιν_shapes_and_bounds() {
    let μηχ = ΜηχανικὸνΒουλευτικόν::νέον();
    let mut raw = [0.0f32; EMBED_DIM];
    raw[0] = 10.0;
    let ἔνθεσις: Array1<f16> = raw.into_iter().map(f16::from_f32).collect();
    let refined = μηχ.βελτιοῦν_ἔνθεσιν("λόγος", &ἔνθεσις).expect("refine ok");
    assert_eq!(refined.len(), EMBED_DIM);
    for x in &refined {
        let v = x.to_f32();
        assert!((-1.0..=1.0).contains(&v), "ἐκτὸς ὁρίων: {v}");
    }
}

#[test]
fn βελτιοῦν_ἔνθεσιν_ἀπορρίπτει_μὴ_πεπερασμένην_συντεταγμένην() {
    let μηχ = ΜηχανικὸνΒουλευτικόν::νέον();
    let mut ἔνθεσις = Array1::zeros(EMBED_DIM);
    ἔνθεσις[4] = f16::NEG_INFINITY;

    assert_eq!(
        μηχ.βελτιοῦν_ἔνθεσιν("λόγος", &ἔνθεσις),
        Err(ΒουλεύσεωςΛάθος::ἌκυροςἜνθεσις {
            αἰτία: ἘνθέσεωςΛάθος::ΜὴΠεπερασμένη {
                δείκτης: 4
            },
        })
    );
}
