use core::cmp::Ordering;

use ethos::ἦθος::ἐπικύρωσις::ΠρόοδοςΚυρώσεως;

use super::support::προσάγειν;

#[test]
fn ἡ_πρόοδος_τάττεται_κατὰ_πληροφορίαν() {
    let ψῆφοι = [(1, true, false), (2, false, true)];
    let mut πρώτη = ΠρόοδοςΚυρώσεως::default();
    προσάγειν(&mut πρώτη, &ψῆφοι);
    let mut δευτέρα = ΠρόοδοςΚυρώσεως::default();
    προσάγειν(&mut δευτέρα, &[ψῆφοι[1], ψῆφοι[0]]);

    assert_eq!(πρώτη, δευτέρα);

    προσάγειν(&mut δευτέρα, &[(3, true, false)]);
    assert_eq!(πρώτη.partial_cmp(&δευτέρα), Some(Ordering::Less));
}

#[test]
fn αἱ_διάφοροι_ἐξουσίαι_ἀσύγκριτοι() {
    let mut σοφοῦ = ΠρόοδοςΚυρώσεως::default();
    προσάγειν(&mut σοφοῦ, &[(1, true, false)]);
    let mut πολλοῦ = ΠρόοδοςΚυρώσεως::default();
    προσάγειν(&mut πολλοῦ, &[(1, false, false)]);

    assert_eq!(σοφοῦ.partial_cmp(&πολλοῦ), None);
}
