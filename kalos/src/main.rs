//! Convert Typst source to LaTeX or DOCX briefs to house document targets.

mod atomic_file;
mod cli;
mod diagnostics;
mod glyph_generator;
mod pipeline;
mod temp_file;

use std::process::ExitCode;

use cli::Invocation;
use kalos::ENGINES;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("kalos: {e}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    match cli::parse(std::env::args_os().skip(1)).map_err(|error| error.to_string())? {
        Invocation::Help => {
            println!("{}    {}", cli::USAGE, ENGINES.join(", "));
            Ok(())
        }
        Invocation::RegenerateGlyphs { table } => glyph_generator::regenerate(&table),
        Invocation::ConvertTypst(job) => {
            pipeline::convert_typst(&job).map_err(|error| error.to_string())
        }
        Invocation::Convert(job) => pipeline::convert(&job).map_err(|error| error.to_string()),
    }
}
