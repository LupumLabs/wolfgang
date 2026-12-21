extern crate alloc;

use alloc::vec::Vec;

use half::f16;
use ndarray::Array1;

use ethos::ἦθος::λάθη::{ΒουλεύσεωςΛάθος, ἘνθέσεωςΛάθος};

use super::super::EMBED_DIM;

/// Ἀσφαλὴς μετασχηματισμὸς ἀπὸ `usize` εἰς `f32`.
///
/// In our use (`EMBED_DIM`) the value is tiny and exactly representable. The
/// allowance is confined to one site so the crate-wide `clippy::pedantic` stays
/// strict everywhere else.
#[inline]
#[allow(clippy::cast_precision_loss)]
const fn f32_from_usize(n: usize) -> f32 {
    n as f32
}

pub(super) fn βελτιοῦν_ἔνθεσιν(
    τρέχουσα: &Array1<f16>,
) -> Result<Array1<f16>, ΒουλεύσεωςΛάθος> {
    if τρέχουσα.len() != EMBED_DIM {
        return Err(ΒουλεύσεωςΛάθος::ἈποτυχίαΒουλευτικοῦ {
            μήνυμα: "Invalid embedding size".into(),
        });
    }
    if let Some(δείκτης) = τρέχουσα.iter().position(|τιμή| !τιμή.is_finite())
    {
        return Err(ἘνθέσεωςΛάθος::ΜὴΠεπερασμένη { δείκτης }.into());
    }

    let eps = 1e-6f32;
    let mut v: Vec<f32> = Vec::with_capacity(EMBED_DIM);
    for x in τρέχουσα {
        v.push(x.to_f32());
    }

    let denom = f32_from_usize(EMBED_DIM);
    let mean = v.iter().copied().sum::<f32>() / denom;

    let mut var = 0f32;
    for &x in &v {
        let d = x - mean;
        var = d.mul_add(d, var);
    }
    var /= denom;

    let scale = (var + eps).sqrt();
    for x in &mut v {
        // tanh κορέννυται ὁμαλῶς, ὥστε μηδεμία ἔνθεσις ὑπερβαίνῃ τὰ ὅρια·
        // ἡ προτέρα κυβικὴ (z − z³/3) προσήγγιζε τὴν tanh μόνον περὶ τὸ μηδέν
        // καὶ ἀπεικόνιζε z = ±3 εἰς ∓6, πολὺ ἔξω τοῦ (−1, 1).
        let z = (*x - mean) / scale;
        *x = z.tanh();
    }

    let refined: Vec<f16> = v.into_iter().map(f16::from_f32).collect();
    log_event!(
        "embedding.refined",
        embedding_dim = EMBED_DIM,
        fallback = "standardize_tanh"
    );
    Ok(Array1::from(refined))
}
