use std::fs;
use std::io;
use std::path::Path;

#[cfg(unix)]
use std::fs::File;

#[cfg(unix)]
use crate::temp_file::TempFile;

/// Replace a file without exposing partially written contents.
#[cfg(unix)]
pub fn replace(path: &Path, contents: &[u8]) -> io::Result<()> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let permissions = match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.file_type().is_symlink() => None,
        Ok(metadata) => Some(metadata.permissions()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => return Err(error),
    };

    let temporary = TempFile::create_synced_in(parent, "replace", "tmp", contents, permissions)?;
    temporary.persist(path)?;
    File::open(parent)?.sync_all()
}

/// `std` does not expose replace-if-exists atomics on every platform.
#[cfg(not(unix))]
pub fn replace(path: &Path, contents: &[u8]) -> io::Result<()> {
    fs::write(path, contents)
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    static NEXT_DIRECTORY: AtomicU64 = AtomicU64::new(0);

    fn test_directory() -> std::path::PathBuf {
        let id = NEXT_DIRECTORY.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "kalos-atomic-file-test-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).expect("create test directory");
        path
    }

    #[test]
    fn replacement_publishes_complete_contents() {
        let directory = test_directory();
        let path = directory.join("note.adoc");
        fs::write(&path, "old").expect("write original");

        replace(&path, b"new body").expect("replace file");

        assert_eq!(fs::read(&path).expect("read replacement"), b"new body");
        fs::remove_dir_all(directory).expect("remove test directory");
    }

    #[cfg(unix)]
    #[test]
    fn replacement_preserves_existing_permissions() {
        use std::os::unix::fs::PermissionsExt as _;

        let directory = test_directory();
        let path = directory.join("note.adoc");
        fs::write(&path, "old").expect("write original");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o640)).expect("set permissions");

        replace(&path, b"new").expect("replace file");

        let mode = fs::metadata(&path).expect("metadata").permissions().mode() & 0o777;
        assert_eq!(mode, 0o640);
        fs::remove_dir_all(directory).expect("remove test directory");
    }

    #[cfg(unix)]
    #[test]
    fn replacement_syncs_write_only_destinations() {
        use std::os::unix::fs::PermissionsExt as _;

        let directory = test_directory();
        let path = directory.join("write-only.adoc");
        fs::write(&path, "old").expect("write original");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o200)).expect("set write-only mode");

        replace(&path, b"new").expect("replace write-only file");

        let mode = fs::metadata(&path).expect("metadata").permissions().mode() & 0o777;
        assert_eq!(mode, 0o200);
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).expect("restore readable");
        assert_eq!(fs::read(&path).expect("read replacement"), b"new");
        fs::remove_dir_all(directory).expect("remove test directory");
    }

    #[cfg(unix)]
    #[test]
    fn replacement_over_symlink_does_not_copy_target_permissions() {
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        let directory = test_directory();
        let target = directory.join("target.adoc");
        let link = directory.join("link.adoc");
        fs::write(&target, "target-body").expect("write target");
        fs::set_permissions(&target, fs::Permissions::from_mode(0o644)).expect("set target mode");
        symlink(&target, &link).expect("create symlink");

        replace(&link, b"replacement").expect("replace symlink");

        let meta = fs::symlink_metadata(&link).expect("symlink_metadata");
        assert!(meta.file_type().is_file());
        assert_eq!(meta.permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::read(&link).expect("read replacement"), b"replacement");
        assert_eq!(fs::read(&target).expect("target untouched"), b"target-body");

        // Dangling symlinks also replace cleanly without failing or following.
        let dangling = directory.join("dangling.adoc");
        symlink(directory.join("missing.adoc"), &dangling).expect("create dangling symlink");
        replace(&dangling, b"fresh").expect("replace dangling symlink");
        let dangling_meta = fs::symlink_metadata(&dangling).expect("dangling metadata");
        assert!(dangling_meta.file_type().is_file());
        assert_eq!(dangling_meta.permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::read(&dangling).expect("read fresh"), b"fresh");

        fs::remove_dir_all(directory).expect("remove test directory");
    }
}
