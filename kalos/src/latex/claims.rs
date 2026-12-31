use std::collections::{HashMap, HashSet};

/// Minimum recurrence for a bracketed bold span to form document vocabulary.
pub const GRADE_THRESHOLD: usize = 3;

/// Promote recurring bracketed bold spans to `\claim` markers.
#[must_use]
pub fn promote_claims(tex: &str) -> String {
    let grades: HashSet<String> = infer_grades(tex).into_iter().collect();
    rewrite_markers(tex, |marker| grades.contains(&marker.to_lowercase()))
}

/// The lower-cased claim vocabulary inferred from one document.
#[must_use]
pub fn infer_grades(tex: &str) -> Vec<String> {
    let mut counts: HashMap<String, usize> = HashMap::new();
    let mut order: Vec<String> = Vec::new();
    let _counted = rewrite_markers(tex, |marker| {
        let key = marker.to_lowercase();
        if let Some(count) = counts.get_mut(&key) {
            *count += 1;
        } else {
            let _ = counts.insert(key.clone(), 1);
            order.push(key);
        }
        false
    });
    order
        .into_iter()
        .filter(|marker| counts.get(marker).copied().unwrap_or(0) >= GRADE_THRESHOLD)
        .collect()
}

/// Uppercase plain text inside a LaTeX marker without corrupting control sequences
/// (for example `\emph{local}` becomes `\emph{LOCAL}`, never `\EMPH{LOCAL}`).
fn uppercase_latex_text(marker: &str) -> String {
    let mut out = String::with_capacity(marker.len());
    let mut chars = marker.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            out.push('\\');
            if let Some(&next) = chars.peek() {
                if next.is_ascii_alphabetic() {
                    while let Some(&letter) = chars.peek() {
                        if letter.is_ascii_alphabetic() {
                            out.push(letter);
                            let _ = chars.next();
                        } else {
                            break;
                        }
                    }
                } else {
                    out.push(next);
                    let _ = chars.next();
                }
            }
        } else {
            for upper in ch.to_uppercase() {
                out.push(upper);
            }
        }
    }
    out
}

/// Keep marker recognition identical between inference and rewriting.
fn rewrite_markers(tex: &str, mut keep: impl FnMut(&str) -> bool) -> String {
    const OPEN: &str = r"\textbf{{[}";
    const CLOSE: &str = r"{]}}";

    let mut out = String::with_capacity(tex.len());
    let mut rest = tex;
    while let Some(at) = rest.find(OPEN) {
        let after = &rest[at + OPEN.len()..];
        let Some(end) = after.find(CLOSE) else {
            break;
        };
        let marker = &after[..end];
        out.push_str(&rest[..at]);
        if keep(marker) {
            out.push_str(r"\claim{");
            out.push_str(&uppercase_latex_text(marker));
            out.push('}');
        } else {
            out.push_str(&rest[at..at + OPEN.len() + end + CLOSE.len()]);
        }
        rest = &after[end + CLOSE.len()..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn marked(grade: &str, times: usize) -> String {
        format!(r"\textbf{{{{[}}{grade}{{]}}}} body. ").repeat(times)
    }

    #[test]
    fn recurring_markers_form_the_grade_vocabulary() {
        let got = promote_claims(&marked("LOCAL DEDUCTION", GRADE_THRESHOLD));
        assert_eq!(
            got.matches(r"\claim{LOCAL DEDUCTION}").count(),
            GRADE_THRESHOLD
        );
    }

    #[test]
    fn rare_markers_are_not_promoted() {
        let source = format!("{}{}", marked("SOURCE THEOREM", 9), marked("sic", 2));
        let vocabulary = infer_grades(&source);
        assert!(vocabulary.iter().any(|i| i == "source theorem"));
        assert!(!vocabulary.iter().any(|i| i == "sic"));
        assert_eq!(promote_claims(&marked("sic", 1)), marked("sic", 1));
    }

    #[test]
    fn novel_and_mixed_case_grades_are_normalized() {
        assert!(
            promote_claims(&marked("WILDLY NOVEL GRADE", 4))
                .contains(r"\claim{WILDLY NOVEL GRADE}")
        );
        assert!(promote_claims(&marked("Local deduction", 5)).contains(r"\claim{LOCAL DEDUCTION}"));
    }

    #[test]
    fn promote_claims_preserves_embedded_latex_control_sequences() {
        let source = marked(r"\emph{local} \& \textsc{deduction}", GRADE_THRESHOLD);
        let got = promote_claims(&source);
        assert_eq!(
            got.matches(r"\claim{\emph{LOCAL} \& \textsc{DEDUCTION}}")
                .count(),
            GRADE_THRESHOLD
        );
        assert!(!got.contains(r"\EMPH"));
        assert!(!got.contains(r"\TEXTSC"));
    }

    #[test]
    fn infer_grades_preserves_first_seen_order_across_many_markers() {
        let mut source = String::new();
        for i in (0..200).rev() {
            let count = if i % 50 == 0 { GRADE_THRESHOLD } else { 1 };
            source.push_str(&marked(&format!("grade-{i:03}"), count));
        }
        assert_eq!(
            infer_grades(&source),
            vec!["grade-150", "grade-100", "grade-050", "grade-000"]
        );
    }
}
