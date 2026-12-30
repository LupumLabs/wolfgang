//! A closed Typst authoring profile with deterministic LaTeX elaboration.
//!
//! Parsing grants no evaluation, filesystem, package, or process capabilities.
//! Unsupported syntax fails before a document is returned.

mod error;
mod job;
mod render;

pub use error::{Error, ErrorKind};
pub use job::{InputError, TypstJob};

use typst_syntax::{LinkedNode, Source, SyntaxKind};

/// Maximum UTF-8 source size, enforced before parsing and by the CLI reader.
pub const MAX_SOURCE_BYTES: usize = 256 * 1024;
const MAX_TREE_DEPTH: usize = 64;
const MAX_SYNTAX_WEIGHT: usize = 512;

/// Elaborate the supported Typst profile into standalone Unicode LaTeX.
///
/// # Examples
///
/// ```
/// use kalos::typst::{ErrorKind, to_latex};
///
/// let latex = to_latex("$ sum_(i=1)^n x_i = alpha $")?;
/// assert!(latex.contains("\\sum _{i=1}^{n}"));
/// assert!(latex.contains("\\alpha "));
///
/// let err = to_latex("#let x = 1").unwrap_err();
/// assert_eq!(err.kind(), ErrorKind::UnsupportedSyntax);
/// # Ok::<(), kalos::typst::Error>(())
/// ```
///
/// # Errors
///
/// Rejects oversized, malformed, unsupported, or excessively nested input.
/// Errors carry a UTF-8 byte range; no partial LaTeX is returned.
pub fn to_latex(input: &str) -> Result<String, Error> {
    if input.len() > MAX_SOURCE_BYTES {
        return Err(Error::new(ErrorKind::SourceTooLarge, 0..input.len()));
    }
    validate_complexity(input)?;
    let source = Source::detached(input);
    validate_tree(&LinkedNode::new(source.root()), 0)?;
    render::document(&source)
}

fn validate_tree(node: &LinkedNode<'_>, depth: usize) -> Result<(), Error> {
    if depth > MAX_TREE_DEPTH {
        return Err(Error::new(ErrorKind::NestingTooDeep, node.range()));
    }
    if node.kind() == SyntaxKind::Error {
        return Err(Error::new(ErrorKind::Syntax, node.range()));
    }
    for child in node.children() {
        validate_tree(&child, depth + 1)?;
    }
    Ok(())
}

fn validate_complexity(input: &str) -> Result<(), Error> {
    // Bound every construct in pinned `typst-syntax = "=0.15.1"` that can
    // wrap a deep tree iteratively without hitting the parser's recursion
    // guard (`MAX_DEPTH = 256`), without shadow-parsing Typst modes:
    //
    // 1. Any `#` may enter `SyntaxMode::Code` (`code_expr_prec` loops); bound
    //    the suffix from the first `#` (plus prior iterative math ops) by all
    //    punctuation and word operators (`and`, `or`, `not`, `in`), while
    //    continuing the mode-independent scans across the full source.
    // 2. Outside code mode, `math_expr_prec`'s operator loop wraps on `/`
    //    (`MathFrac`), `!` (`Bang`), and `^`/`_` (`MathAttach`, which can
    //    continue wrapping in the loop after depth recovery); bound their
    //    total count to 512.
    // 3. `Lexer::math_ident_or_field` wraps iteratively on `.` between math
    //    identifier characters; bound each contiguous dotted chain to 512.
    // 4. Bound peak `(` nesting depth to 512 so deep parenthesized chains fail
    //    before parsing.
    let mut iterative_ops = 0_usize;
    let mut paren_depth = 0_usize;
    let mut in_field_ident = false;
    let mut chain_dots = 0_usize;
    let mut checked_hash = false;
    let mut chars = input.char_indices().peekable();

    while let Some((index, ch)) = chars.next() {
        match ch {
            '#' => {
                if !checked_hash {
                    checked_hash = true;
                    if iterative_ops.saturating_add(conservative_weight(&input[index..]))
                        > MAX_SYNTAX_WEIGHT
                    {
                        return Err(Error::new(ErrorKind::SourceTooComplex, index..input.len()));
                    }
                }
                in_field_ident = false;
                chain_dots = 0;
            }
            '/' | '!' | '^' | '_' => {
                iterative_ops += 1;
                if iterative_ops > MAX_SYNTAX_WEIGHT {
                    return Err(Error::new(ErrorKind::SourceTooComplex, index..input.len()));
                }
                in_field_ident = false;
                chain_dots = 0;
            }
            '(' => {
                paren_depth += 1;
                if paren_depth > MAX_SYNTAX_WEIGHT {
                    return Err(Error::new(ErrorKind::SourceTooComplex, index..input.len()));
                }
                in_field_ident = false;
                chain_dots = 0;
            }
            ')' => {
                paren_depth = paren_depth.saturating_sub(1);
                in_field_ident = false;
                chain_dots = 0;
            }
            '.' => {
                if in_field_ident
                    && chars
                        .peek()
                        .is_some_and(|&(_, next)| is_math_id_start(next))
                {
                    chain_dots += 1;
                    in_field_ident = false;
                    if chain_dots > MAX_SYNTAX_WEIGHT {
                        return Err(Error::new(ErrorKind::SourceTooComplex, index..input.len()));
                    }
                } else {
                    in_field_ident = false;
                    chain_dots = 0;
                }
            }
            ch if is_math_id_continue(ch) => {
                in_field_ident = true;
            }
            _ => {
                in_field_ident = false;
                chain_dots = 0;
            }
        }
    }
    Ok(())
}

fn conservative_weight(slice: &str) -> usize {
    let punctuation = slice
        .chars()
        .filter(|ch| !ch.is_alphanumeric() && !ch.is_whitespace())
        .count();
    let word_operators = slice
        .split(|ch: char| !ch.is_alphanumeric())
        .filter(|word| matches!(*word, "and" | "or" | "not" | "in"))
        .count();
    punctuation + word_operators
}

fn is_math_id_start(ch: char) -> bool {
    typst_syntax::is_id_start(ch) && ch != '_'
}

fn is_math_id_continue(ch: char) -> bool {
    typst_syntax::is_id_continue(ch) && ch != '_' && ch != '-'
}
