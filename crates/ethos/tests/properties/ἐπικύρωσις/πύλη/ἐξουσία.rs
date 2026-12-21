use ethos::ἦθος::ἐπικύρωσις::{
    Εἰσφερόμενον, ΚανὼνΚυρώσεως, ΠρόοδοςΚυρώσεως, ΠύληΚυρώσεως,
};
use minerva::metis::{Gate, check_gate_laws};
use proptest::prelude::*;

use super::super::super::support::{μετάθεσις, σφραγὶς_προτάσεως};
use super::support::{κατάλογος, ψῆφος};

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn αἱ_ψῆφοι_χωρὶς_συναριθμοῦνται(
        ψῆφοι in prop::collection::vec((0u8..8, any::<bool>(), any::<bool>()), 0..24),
        δείκτες in prop::collection::vec(any::<prop::sample::Index>(), 48),
    ) {
        let εἰσφοραί: Vec<_> = ψῆφοι.iter().map(|&(σ, κ, π)| ψῆφος(σ, κ, π)).collect();
        let προάγειν = |ψῆφοι: &[Εἰσφερόμενον]| {
            let mut πρόοδος = ΠρόοδοςΚυρώσεως::default();
            for ε in ψῆφοι { ΠύληΚυρώσεως::advance(&mut πρόοδος, 0, ε); }
            πρόοδος
        };
        let βάσις = προάγειν(&εἰσφοραί);
        let mut μικτά = εἰσφοραί.clone();
        μικτά.extend_from_slice(&εἰσφοραί);
        μετάθεσις(&mut μικτά, &δείκτες);
        prop_assert_eq!(&βάσις, &προάγειν(&μικτά));

        for ἀρχή in [false, true] {
            for ἑτέρα in [false, true] {
                let mut μερίδες = [false; 8];
                for &(σ, κ, π) in &ψῆφοι {
                    if κ == ἀρχή && π == ἑτέρα { μερίδες[usize::from(σ)] = true; }
                }
                let π = σφραγὶς_προτάσεως(if ἑτέρα { 2 } else { 1 });
                prop_assert_eq!(
                    βάσις.ἔνδοξα(&κατάλογος(ἀρχή), &π).len(),
                    μερίδες.into_iter().filter(|μ| *μ).count(),
                );
            }
        }
    }
}

#[test]
fn ἡ_ἀλλοτρία_ἐπιτέλεσις_οὐ_κωλύει() {
    let σφραγίς = σφραγὶς_προτάσεως(1);
    let κανών = ΚανὼνΚυρώσεως::νέος(1, 1, 1, 0);
    let α = Εἰσφερόμενον::Πρότασις {
        κατάλογος: κατάλογος(true),
        σφραγίς,
        κανών,
    };
    let β = Εἰσφερόμενον::Πρότασις {
        κατάλογος: κατάλογος(false),
        σφραγίς,
        κανών,
    };
    let mut πρόοδος = ΠρόοδοςΚυρώσεως::default();
    ΠύληΚυρώσεως::advance(&mut πρόοδος, 0, &ψῆφος(1, true, false));
    assert!(ΠύληΚυρώσεως::deliverable(&πρόοδος, 0, &α));
    assert!(!ΠύληΚυρώσεως::deliverable(&πρόοδος, 0, &β));
    ΠύληΚυρώσεως::advance(&mut πρόοδος, 0, &α);
    assert!(ΠύληΚυρώσεως::stale(&πρόοδος, 0, &α));
    assert!(!ΠύληΚυρώσεως::stale(&πρόοδος, 0, &β));
    let πρίν = πρόοδος.clone();
    ΠύληΚυρώσεως::advance(&mut πρόοδος, 0, &ψῆφος(1, false, false));
    assert!(ΠύληΚυρώσεως::deliverable(&πρόοδος, 0, &β));
    assert_eq!(
        check_gate_laws::<ΠύληΚυρώσεως>(&πρίν, &πρόοδος, 0, &α),
        Ok(())
    );
    assert_eq!(
        check_gate_laws::<ΠύληΚυρώσεως>(&πρίν, &πρόοδος, 0, &β),
        Ok(())
    );
}
