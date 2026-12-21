use ethos::ἦθος::ἐπικύρωσις::{
    Εἰσφερόμενον, ΚανὼνΚυρώσεως, ΠρόοδοςΚυρώσεως, ΠύληΚυρώσεως,
};
use minerva::metis::Gate;
use proptest::prelude::*;

use super::super::super::support::{μετάθεσις, σφραγὶς_προτάσεως};
use super::support::{κατάλογος, ψῆφος};

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn ψῆφοι_καὶ_ἐπιτελέσεις_ἀμετάθετοι(
        πράξεις in prop::collection::vec((0u8..8, any::<bool>(), any::<bool>(), any::<bool>()), 0..24),
        δείκτες in prop::collection::vec(any::<prop::sample::Index>(), 48),
        σταθμοί in prop::array::uniform2(any::<u32>()),
    ) {
        let κανών = ΚανὼνΚυρώσεως::νέος(1, 1, 1, 0);
        let εἰσφοραί: Vec<_> = πράξεις.iter().map(|&(σ, κ, π, τέλος)| {
            if τέλος {
                Εἰσφερόμενον::Πρότασις {
                    κατάλογος: κατάλογος(κ),
                    σφραγίς: σφραγὶς_προτάσεως(if π { 2 } else { 1 }),
                    κανών,
                }
            } else { ψῆφος(σ, κ, π) }
        }).collect();
        let mut βάσις = ΠρόοδοςΚυρώσεως::default();
        for ε in &εἰσφοραί {
            let πρίν = βάσις.clone();
            ΠύληΚυρώσεως::advance(&mut βάσις, σταθμοί[0], ε);
            prop_assert!(πρίν <= βάσις);
        }
        let mut μικτά = εἰσφοραί.clone();
        μικτά.extend_from_slice(&εἰσφοραί);
        μετάθεσις(&mut μικτά, &δείκτες);
        let mut ὕστερον = ΠρόοδοςΚυρώσεως::default();
        for ε in &μικτά { ΠύληΚυρώσεως::advance(&mut ὕστερον, σταθμοί[1], ε); }
        prop_assert_eq!(&βάσις, &ὕστερον);

        for ἀρχή in [false, true] {
            for ἑτέρα in [false, true] {
                let mut μερίδες = [false; 8];
                let mut ἐπιτέλεσις = false;
                for &(σ, κ, π, τέλος) in &πράξεις {
                    if κ == ἀρχή && π == ἑτέρα {
                        if τέλος { ἐπιτέλεσις = true; }
                        else { μερίδες[usize::from(σ)] = true; }
                    }
                }
                let κ = κατάλογος(ἀρχή);
                let π = σφραγὶς_προτάσεως(if ἑτέρα { 2 } else { 1 });
                prop_assert_eq!(βάσις.ἐπιτετελεσμένη(&κ, &π), ἐπιτέλεσις);
                prop_assert_eq!(βάσις.ἔνδοξα(&κ, &π).len(), μερίδες.into_iter().filter(|μ| *μ).count());
                for (σ, παρών) in μερίδες.into_iter().enumerate() {
                    let ψῆφος = ψῆφος(u8::try_from(σ).expect("ὀκτὼ τὸ μέγιστον"), ἀρχή, ἑτέρα);
                    prop_assert_eq!(ΠύληΚυρώσεως::stale(&βάσις, σταθμοί[0], &ψῆφος), παρών);
                }
            }
        }
    }
}
