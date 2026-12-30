use crate::glyphs;

/// House additions to pandoc's preamble.
pub const HOUSE_HEADER: &str = r"% kalos house header. Appended to pandoc's own preamble, which already
% supplies amsmath, amssymb, unicode-math, longtable and hyperref.

% Briefs are dense with display mathematics and long quantifier lines.
% The default article margins leave them cramped and force breaks that
% obscure the structure being reviewed.
\usepackage[margin=1in]{geometry}

% Claim markers carry the epistemic grade of the paragraph that follows.
\usepackage{xcolor}
\newcommand{\claim}[1]{\textsc{\textcolor{black!65}{[#1]}}}

% Prefer a page break to an overfull box for long display mathematics.
\allowdisplaybreaks

% Mathematical characters sometimes occur in prose. Latin Modern silently
% drops unsupported glyphs, so map them to the math font explicitly.
\usepackage{newunicodechar}
";

/// Characters `unicode-math` does not name.
///
/// Add entries only after the engine reports the character missing. Named
/// upstream characters live in [`glyphs::GENERATED`].
pub const RESIDUE: &[(char, &str)] = &[
    ('₀', r"_0"),
    ('₁', r"_1"),
    ('₂', r"_2"),
    ('₃', r"_3"),
    ('₄', r"_4"),
    ('₅', r"_5"),
    ('₆', r"_6"),
    ('₇', r"_7"),
    ('₈', r"_8"),
    ('₉', r"_9"),
    ('⁰', r"^0"),
    ('¹', r"^1"),
    ('²', r"^2"),
    ('³', r"^3"),
    ('⁴', r"^4"),
    ('⁵', r"^5"),
    ('⁶', r"^6"),
    ('⁷', r"^7"),
    ('⁸', r"^8"),
    ('⁹', r"^9"),
];

/// Every character the house preamble can map into the math font.
#[must_use]
pub fn glyph_map() -> Vec<(char, &'static str)> {
    let mut all: Vec<(char, &str)> = glyphs::GENERATED.to_vec();
    all.extend_from_slice(RESIDUE);
    all
}

/// The `\newunicodechar` declarations for the glyph map.
#[must_use]
pub fn prose_unicode_header() -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    for (ch, macro_name) in glyph_map() {
        let _ = writeln!(
            out,
            r"\newunicodechar{{{ch}}}{{\ensuremath{{{macro_name}}}}}"
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_and_residue_glyphs_are_present() {
        let header = prose_unicode_header();
        assert!(header.contains("{ν}"));
        assert!(header.contains("{₂}"));
        for ch in ['₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉'] {
            assert!(
                header.contains(&format!("{{{ch}}}")),
                "missing subscript {ch}"
            );
        }
        for ch in ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'] {
            assert!(
                header.contains(&format!("{{{ch}}}")),
                "missing superscript {ch}"
            );
        }
    }

    #[test]
    fn residue_entries_are_unique_and_disjoint_from_generated() {
        let mut seen = std::collections::BTreeSet::new();
        for &(ch, _) in RESIDUE {
            assert!(seen.insert(ch), "duplicate RESIDUE entry {ch}");
            assert!(
                glyphs::GENERATED
                    .binary_search_by_key(&ch, |&(glyph, _)| glyph)
                    .is_err(),
                "RESIDUE duplicates generated glyph {ch}"
            );
        }
    }
}
