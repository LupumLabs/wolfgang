use std::fs;
use std::path::Path;
use std::path::PathBuf;

use super::PipelineError;
use super::asciidoc::AsciiDoc;
use crate::atomic_file;

pub(super) struct PreparedNote {
    path: PathBuf,
    contents: String,
}

impl PreparedNote {
    pub(super) fn publish(self) -> Result<(), PipelineError> {
        atomic_file::replace(&self.path, self.contents.as_bytes()).map_err(|source| {
            PipelineError::File {
                operation: "writing",
                path: self.path.clone(),
                source,
            }
        })?;
        println!("{}", self.path.display());
        Ok(())
    }
}

pub(super) fn prepare(note: &Path, body: &AsciiDoc) -> Result<PreparedNote, PipelineError> {
    let existing = fs::read_to_string(note).map_err(|source| PipelineError::File {
        operation: "reading",
        path: note.to_path_buf(),
        source,
    })?;
    let updated = kalos::splice_brief(&existing, body.as_str()).map_err(|source| {
        PipelineError::InvalidNote {
            path: note.to_path_buf(),
            source,
        }
    })?;
    Ok(PreparedNote {
        path: note.to_path_buf(),
        contents: updated,
    })
}
