use std::{
    fs::{self, File},
    io::Read as _,
};

use kalos::typst::{MAX_SOURCE_BYTES, TypstJob, to_latex};

use super::PipelineError;
use crate::atomic_file;

pub fn convert(job: &TypstJob) -> Result<(), PipelineError> {
    let read_error = |source| PipelineError::File {
        operation: "reading",
        path: job.input().to_owned(),
        source,
    };
    if !fs::metadata(job.input()).map_err(read_error)?.is_file() {
        return Err(PipelineError::MissingPath {
            kind: "regular file",
            path: job.input().to_owned(),
        });
    }
    let file = File::open(job.input()).map_err(read_error)?;
    let mut bytes = Vec::new();
    let _ = file
        .take((MAX_SOURCE_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(read_error)?;
    if bytes.len() > MAX_SOURCE_BYTES {
        return Err(PipelineError::TypstSourceTooLarge {
            path: job.input().to_owned(),
        });
    }
    let input = std::str::from_utf8(&bytes).map_err(|source| {
        read_error(std::io::Error::new(std::io::ErrorKind::InvalidData, source))
    })?;
    let latex = to_latex(input).map_err(|source| PipelineError::Typst {
        path: job.input().to_owned(),
        source,
    })?;
    fs::create_dir_all(job.output_dir()).map_err(|source| PipelineError::File {
        operation: "creating",
        path: job.output_dir().to_owned(),
        source,
    })?;
    let path = job.tex_path();
    atomic_file::replace(&path, latex.as_bytes()).map_err(|source| PipelineError::File {
        operation: "writing",
        path: path.clone(),
        source,
    })?;
    println!("{}", path.display());
    Ok(())
}
