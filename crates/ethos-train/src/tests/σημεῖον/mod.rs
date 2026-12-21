use crate::μηχανή::Checkpoint;

#[path = "γραφή.rs"]
mod γραφή;
#[path = "ἀμφίδρομον.rs"]
mod ἀμφίδρομον;

fn temp_checkpoint(name: &str) -> Checkpoint {
    let dir = std::env::temp_dir().join(format!("ethos-train-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    Checkpoint::new(dir)
}
