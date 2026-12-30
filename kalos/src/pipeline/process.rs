use std::ffi::OsString;
use std::path::PathBuf;
use std::process::Command;

use super::PipelineError;
use crate::diagnostics::Excerpt;

pub(super) fn run_engine(
    program: &'static str,
    args: &[OsString],
) -> Result<String, PipelineError> {
    let output = Command::new(program)
        .args(args)
        .output()
        .map_err(|source| PipelineError::Spawn {
            context: format!("running {program}"),
            source,
        })?;
    let log = String::from_utf8_lossy(&output.stderr).into_owned();
    let excerpt = Excerpt::from_lines(
        log.lines()
            .filter(|line| !line.starts_with("note: downloading")),
    );
    if !excerpt.body().is_empty() {
        eprintln!("{}", excerpt.body());
    }
    if excerpt.omitted() {
        eprintln!("kalos: further {program} diagnostics omitted");
    }
    if output.status.success() {
        return Ok(log);
    }
    Err(PipelineError::EngineFailed { program })
}

pub(super) fn run_step(program: &'static str, args: &[OsString]) -> Result<(), PipelineError> {
    let status = Command::new(program)
        .args(args)
        .status()
        .map_err(|source| PipelineError::Spawn {
            context: format!("running {program}"),
            source,
        })?;
    if status.success() {
        return Ok(());
    }
    Err(PipelineError::StageFailed { program, status })
}

pub(super) fn which(program: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|dir| dir.join(program))
        .find(|candidate| candidate.is_file())
}
