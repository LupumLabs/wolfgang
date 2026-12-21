use std::path::PathBuf;
use std::process::{Command, Output};

#[path = "cli/act.rs"]
mod act;
#[path = "cli/circumstances/mod.rs"]
mod circumstances;
#[path = "cli/community.rs"]
mod community;
#[path = "cli/correct.rs"]
mod correct;
#[path = "cli/enact.rs"]
mod enact;
#[path = "cli/friendship.rs"]
mod friendship;
#[path = "cli/inspect.rs"]
mod inspect;
#[path = "cli/key/mod.rs"]
mod key;
#[path = "cli/retract.rs"]
mod retract;

fn ethos(ὀρίσματα: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_ethos-cli"))
        .args(ὀρίσματα)
        .output()
        .expect("ethos-cli ἐκτελεῖται")
}

fn κείμενον(ὀκτάδες: Vec<u8>) -> String {
    String::from_utf8(ὀκτάδες).expect("UTF-8 ἔξοδος")
}

fn ὁδὸς_ἀναγραφῆς(ὄνομα: &str) -> PathBuf {
    let ὁδός = std::env::temp_dir().join(format!("ethos-cli-{ὄνομα}-{}.pinax", std::process::id()));
    let _ = std::fs::remove_file(&ὁδός);
    ὁδός
}
