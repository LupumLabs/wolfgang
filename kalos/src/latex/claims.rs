/// Minimum recurrence for a bracketed bold span to form document vocabulary.
pub const GRADE_THRESHOLD: usize = 3;

/// Promote recurring bracketed bold spans to `\claim` markers.
#[must_use]
pub fn promote_claims(tex: &str) -> String {
    let grades = infer_grades(tex);
    rewrite_markers(tex, |marker| grades.contains(&marker.to_lowercase()))
}

/// The lower-cased claim vocabulary inferred from one document.
#[must_use]
pub fn infer_grades(tex: &str) -> Vec<String> {
    let mut counts: Vec<(String, usize)> = Vec::new();
    let _counted = rewrite_markers(tex, |marker| {
        let key = marker.to_lowercase();
        if let Some((_, count)) = counts.iter_mut().find(|(candidate, _)| *candidate == key) {
            *count += 1;
        } else {
            counts.push((key, 1));
        }
        false
    });
    counts
        .into_iter()
        .filter(|(_, count)| *count >= GRADE_THRESHOLD)
        .map(|(marker, _)| marker)
        .collect()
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
            out.push_str(&marker.to_uppercase());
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
}
