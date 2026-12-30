use std::{
    fs::{self, File},
    io::{self, Write as _},
    path::Path,
};

/// Publishes `html` as `directory/index.html`, the gallery's completion marker.
///
/// The bytes are written and synced under an exclusively created pending name,
/// then hard-linked into place: `index.html` is never partial and never
/// replaced. Durability of the directory entries themselves is not claimed.
///
/// # Errors
/// Fails if the pending name or `index.html` already exists, or if writing,
/// syncing, or linking fails. A pending name this call did not create is kept.
pub fn publish_index(directory: &Path, html: &[u8]) -> io::Result<()> {
    let pending = directory.join(".index.pending");
    let mut file = File::create_new(&pending)?;
    let result = (|| {
        file.write_all(html)?;
        file.sync_all()?;
        drop(file);
        // A hard link publishes complete bytes atomically without replacement.
        fs::hard_link(&pending, directory.join("index.html"))
    })();
    // Best-effort: after success the pending name only aliases the published
    // bytes, and after failure `result` already carries the cause.
    drop(fs::remove_file(&pending));
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publishes_complete_index_without_replacement() {
        let directory = tempfile::tempdir().unwrap();
        publish_index(directory.path(), b"complete gallery").unwrap();
        assert!(publish_index(directory.path(), b"replacement").is_err());
        assert_eq!(
            fs::read(directory.path().join("index.html")).unwrap(),
            b"complete gallery"
        );
        assert!(!directory.path().join(".index.pending").exists());
    }

    #[test]
    fn refuses_an_unowned_pending_file_without_removing_it() {
        let directory = tempfile::tempdir().unwrap();
        let pending = directory.path().join(".index.pending");
        fs::write(&pending, b"other work").unwrap();
        assert!(publish_index(directory.path(), b"gallery").is_err());
        assert_eq!(fs::read(pending).unwrap(), b"other work");
        assert!(!directory.path().join("index.html").exists());
    }
}
