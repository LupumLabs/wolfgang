use std::fs::OpenOptions;
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

#[path = "μέγεθος.rs"]
mod μέγεθος;

#[path = "μορφή.rs"]
mod μορφή;

#[path = "προφίλ.rs"]
mod προφίλ;

fn γράψαι(ὁδός: &Path, ὀκτάδες: &[u8]) {
    let mut ἀρχεῖον = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(ὁδός)
        .expect("ἀρχείου γένεσις");
    ἀρχεῖον.write_all(ὀκτάδες).expect("γραφή");
}
