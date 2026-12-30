use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const MAX_CREATE_ATTEMPTS: u8 = 64;
static NEXT_ID: AtomicU64 = AtomicU64::new(0);

/// An exclusively created process temporary removed when its owner is dropped.
pub struct TempFile {
    path: Option<PathBuf>,
}

impl TempFile {
    pub fn create(label: &str, extension: &str, contents: &[u8]) -> io::Result<Self> {
        Self::create_in(&std::env::temp_dir(), label, extension, contents)
    }

    pub fn create_in(
        directory: &Path,
        label: &str,
        extension: &str,
        contents: &[u8],
    ) -> io::Result<Self> {
        Self::create_file(directory, label, extension, |file| file.write_all(contents))
    }

    #[cfg(unix)]
    pub(crate) fn create_synced_in(
        directory: &Path,
        label: &str,
        extension: &str,
        contents: &[u8],
        permissions: Option<fs::Permissions>,
    ) -> io::Result<Self> {
        Self::create_file(directory, label, extension, |file| {
            file.write_all(contents)?;
            if let Some(permissions) = permissions {
                file.set_permissions(permissions)?;
            }
            file.sync_all()
        })
    }

    fn create_file(
        directory: &Path,
        label: &str,
        extension: &str,
        write: impl FnOnce(&mut File) -> io::Result<()>,
    ) -> io::Result<Self> {
        let mut write = Some(write);
        for _ in 0..MAX_CREATE_ATTEMPTS {
            let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let name = format!("kalos-{label}-{}-{id}.{extension}", std::process::id());
            let path = directory.join(name);
            match open_new(&path) {
                Ok(mut file) => {
                    let result = write.take().expect("temp file writer runs once")(&mut file);
                    if let Err(error) = result {
                        drop(file);
                        let _ = fs::remove_file(&path);
                        return Err(error);
                    }
                    return Ok(Self { path: Some(path) });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }

        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not allocate a unique kalos temporary file",
        ))
    }

    pub fn path(&self) -> &Path {
        self.path
            .as_deref()
            .expect("a live temporary always owns its path")
    }

    pub fn persist(mut self, destination: &Path) -> io::Result<()> {
        fs::rename(self.path(), destination)?;
        self.path = None;
        Ok(())
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        if let Some(path) = &self.path {
            let _ = fs::remove_file(path);
        }
    }
}

fn open_new(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    let _options = options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let _options = options.mode(0o600);
    }
    options.open(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simultaneous_temporaries_have_distinct_owned_paths() {
        let first = TempFile::create("test", "txt", b"first").expect("create first temporary");
        let second = TempFile::create("test", "txt", b"second").expect("create second temporary");

        assert_ne!(first.path(), second.path());
        assert_eq!(fs::read(first.path()).expect("read first"), b"first");
        assert_eq!(fs::read(second.path()).expect("read second"), b"second");
    }

    #[test]
    fn dropping_the_owner_removes_the_file() {
        let path = {
            let temporary =
                TempFile::create("cleanup-test", "txt", b"body").expect("create temporary");
            temporary.path().to_path_buf()
        };

        assert!(!path.exists());
    }

    #[test]
    fn persisted_file_outlives_its_temporary_owner() {
        let destination = std::env::temp_dir().join(format!(
            "kalos-persist-test-{}-{}",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        ));
        let temporary = TempFile::create("persist-test", "txt", b"body").expect("temporary");
        temporary.persist(&destination).expect("persist temporary");

        assert_eq!(fs::read(&destination).expect("persisted content"), b"body");
        fs::remove_file(destination).expect("remove persisted test file");
    }

    #[cfg(unix)]
    #[test]
    fn temporary_is_private_to_the_current_user() {
        use std::os::unix::fs::PermissionsExt as _;

        let temporary = TempFile::create("mode-test", "txt", b"body").expect("create temporary");
        let mode = fs::metadata(temporary.path())
            .expect("temporary metadata")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600);
    }
}
