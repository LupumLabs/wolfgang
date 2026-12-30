/// Rewrite pandoc's math delimiters to dollars.
///
/// Preserves backslash-escaped opening and closing delimiters such as `\\[6pt]`
/// or `\\]` inside display math.
///
/// # Examples
///
/// ```
/// assert_eq!(kalos::to_dollar_delims(r"before \[a + b\] after"), "before $$a + b$$ after");
/// assert_eq!(kalos::to_dollar_delims(r"a \\[6pt] \(x\)"), r"a \\[6pt] $x$");
/// ```
#[must_use]
pub fn to_dollar_delims(tex: &str) -> String {
    let display = replace_pairs(tex, r"\[", r"\]", "$$");
    replace_pairs(&display, r"\(", r"\)", "$")
}

fn replace_pairs(tex: &str, open: &str, close: &str, replacement: &str) -> String {
    let mut out = String::with_capacity(tex.len());
    let mut rest = tex;
    while let Some(at) = rest.find(open) {
        if escaped(&rest[..at]) {
            let step = at + open.len();
            out.push_str(&rest[..step]);
            rest = &rest[step..];
            continue;
        }
        let after = &rest[at + open.len()..];
        let Some(end) = find_unescaped(after, close) else {
            break;
        };
        out.push_str(&rest[..at]);
        out.push_str(replacement);
        out.push_str(&after[..end]);
        out.push_str(replacement);
        rest = &after[end + close.len()..];
    }
    out.push_str(rest);
    out
}

fn find_unescaped(text: &str, needle: &str) -> Option<usize> {
    let mut offset = 0;
    while let Some(found) = text[offset..].find(needle) {
        let at = offset + found;
        if !escaped(&text[..at]) {
            return Some(at);
        }
        offset = at + needle.len();
    }
    None
}

fn escaped(before: &str) -> bool {
    before.chars().rev().take_while(|&ch| ch == '\\').count() % 2 == 1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_math_becomes_double_dollars() {
        assert_eq!(
            to_dollar_delims(r"before \[a + b = c\] after"),
            "before $$a + b = c$$ after"
        );
    }

    #[test]
    fn inline_math_becomes_single_dollars() {
        assert_eq!(
            to_dollar_delims(r"cost \(c_i\) is charged"),
            "cost $c_i$ is charged"
        );
    }

    #[test]
    fn a_line_break_is_not_a_display_open() {
        assert_eq!(to_dollar_delims(r"a \\[6pt] b"), r"a \\[6pt] b");
    }

    #[test]
    fn an_unclosed_delimiter_leaves_the_text_alone() {
        assert_eq!(to_dollar_delims(r"stray \[ open"), r"stray \[ open");
    }

    #[test]
    fn nested_inline_inside_display_survives_the_display_pass() {
        assert_eq!(to_dollar_delims(r"\[x\] and \(y\)"), "$$x$$ and $y$");
    }

    #[test]
    fn escaped_closing_delimiters_do_not_terminate_math() {
        assert_eq!(to_dollar_delims(r"\[ a \\] b \]"), r"$$ a \\] b $$");
        assert_eq!(to_dollar_delims(r"\( a \\) b \)"), r"$ a \\) b $");
        assert_eq!(
            to_dollar_delims(r"\[ a \\\] after"),
            r"$$ a \\$$ after",
            "even backslashes precede an unescaped closing delimiter"
        );
        assert_eq!(
            to_dollar_delims(r"\[ a \\] unclosed"),
            r"\[ a \\] unclosed",
            "only escaped close leaves display math untouched"
        );
    }

    proptest::proptest! {
        #[test]
        fn escaped_close_inside_display_never_splits_formula(
            prefix in "[a-z0-9 +]{0,24}",
            suffix in "[a-z0-9 +]{0,24}",
            pairs in 0usize..4,
        ) {
            let slashes = r"\\".repeat(pairs);
            let inner = format!("{prefix}{slashes}\\\\] {suffix}");
            let input = format!(r"\[{inner}\]");
            proptest::prop_assert_eq!(to_dollar_delims(&input), format!("$${inner}$$"));
        }

        #[test]
        fn escaped_close_inside_inline_never_splits_formula(
            prefix in "[a-z0-9 +]{0,24}",
            suffix in "[a-z0-9 +]{0,24}",
            pairs in 0usize..4,
        ) {
            let slashes = r"\\".repeat(pairs);
            let inner = format!("{prefix}{slashes}\\\\) {suffix}");
            let input = format!(r"\({inner}\)");
            proptest::prop_assert_eq!(to_dollar_delims(&input), format!("${inner}$"));
        }
    }
}
