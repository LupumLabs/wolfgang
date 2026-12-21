use std::io::Read;
use std::process::Stdio;
use std::thread;
use std::time::{Duration, Instant};

use super::super::*;

#[test]
fn σωλῆνα_ἀπορρίπτει_πρὸ_τοῦ_μένειν() {
    let ὁδός = ὁδὸς_ἀναγραφῆς("station-key-fifo").with_extension("fifo");
    assert!(
        Command::new("mkfifo")
            .arg(&ὁδός)
            .status()
            .expect("mkfifo")
            .success()
    );

    let mut τέκνον = Command::new(env!("CARGO_BIN_EXE_ethos-cli"))
        .args(["key", "show-public"])
        .arg(&ὁδός)
        .stderr(Stdio::piped())
        .spawn()
        .expect("ethos key show-public");
    let προθεσμία = Instant::now() + Duration::from_secs(10);
    let ἔκβασις = loop {
        if let Some(ἔκβασις) = τέκνον.try_wait().expect("ἔλεγχος τέκνου")
        {
            break ἔκβασις;
        }
        if Instant::now() >= προθεσμία {
            τέκνον.kill().expect("παῦσις τέκνου");
            τέκνον.wait().expect("συλλογὴ τέκνου");
            panic!("ἡ ἀνάγνωσις σωλῆνος ἔμεινεν");
        }
        thread::sleep(Duration::from_millis(10));
    };
    let mut σφάλμα = String::new();
    τέκνον
        .stderr
        .take()
        .expect("stderr")
        .read_to_string(&mut σφάλμα)
        .expect("stderr UTF-8");
    assert!(!ἔκβασις.success());
    assert!(σφάλμα.contains("οὐκ ἔστι τακτὸν ἀρχεῖον"));

    let _ = fs::remove_file(ὁδός);
}
