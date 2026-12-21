use std::io;
use std::path::Path;

#[cfg(unix)]
use std::fs::File;

#[cfg(unix)]
pub(super) fn βεβαιοῦν_γονέα(ὁδός: &Path) -> io::Result<()> {
    let γονεύς = ὁδός
        .parent()
        .filter(|γονεύς| !γονεύς.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    File::open(γονεύς)?.sync_all()
}

#[cfg(windows)]
pub(super) fn βεβαιοῦν_γονέα(_ὁδός: &Path) -> io::Result<()> {
    // `File::sync_all` calls `FlushFileBuffers`, which includes created-file metadata.
    Ok(())
}

#[cfg(not(any(unix, windows)))]
pub(super) fn βεβαιοῦν_γονέα(_ὁδός: &Path) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "ethos-cli: οὐκ ἔστι βεβαία κτίσις ἀναγραφῆς ἐπὶ τούτου τοῦ συστήματος",
    ))
}
