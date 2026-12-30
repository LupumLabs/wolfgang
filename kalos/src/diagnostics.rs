use std::borrow::Cow;

const MAX_LINES: usize = 20;
const MAX_CHARS_PER_LINE: usize = 1_000;

pub struct Excerpt {
    body: String,
    omitted: bool,
}

impl Excerpt {
    pub fn from_bytes(bytes: &[u8]) -> Self {
        let text = String::from_utf8_lossy(bytes);
        Self::from_lines(text.lines())
    }

    pub fn from_lines<T>(lines: impl IntoIterator<Item = T>) -> Self
    where
        T: AsRef<str>,
    {
        let mut lines = lines.into_iter();
        let mut rendered = Vec::new();
        let mut omitted = false;

        for line in lines.by_ref().take(MAX_LINES) {
            let (line, truncated) = truncate_line(line.as_ref());
            omitted |= truncated;
            rendered.push(line.into_owned());
        }
        omitted |= lines.next().is_some();

        Self {
            body: rendered.join("\n"),
            omitted,
        }
    }

    pub fn body(&self) -> &str {
        &self.body
    }

    pub const fn omitted(&self) -> bool {
        self.omitted
    }

    pub fn into_message(mut self) -> String {
        if self.omitted {
            if !self.body.is_empty() {
                self.body.push('\n');
            }
            self.body.push_str("[further diagnostics omitted]");
        }
        self.body
    }
}

fn truncate_line(line: &str) -> (Cow<'_, str>, bool) {
    let mut chars = line.chars();
    let prefix: String = chars.by_ref().take(MAX_CHARS_PER_LINE).collect();
    if chars.next().is_none() {
        return (Cow::Borrowed(line), false);
    }
    (Cow::Owned(format!("{prefix}...")), true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn excerpt_is_bounded_by_lines() {
        let input = (0..=MAX_LINES)
            .map(|line| line.to_string())
            .collect::<Vec<_>>()
            .join("\n");
        let excerpt = Excerpt::from_bytes(input.as_bytes());

        assert_eq!(excerpt.body().lines().count(), MAX_LINES);
        assert!(excerpt.omitted());
        assert!(
            excerpt
                .into_message()
                .ends_with("[further diagnostics omitted]")
        );
    }

    #[test]
    fn line_truncation_respects_unicode_boundaries() {
        let input = "λ".repeat(MAX_CHARS_PER_LINE + 1);
        let excerpt = Excerpt::from_bytes(input.as_bytes());

        assert!(excerpt.omitted());
        assert_eq!(excerpt.body().chars().count(), MAX_CHARS_PER_LINE + 3);
        assert!(excerpt.body().ends_with("..."));
    }

    #[test]
    fn short_diagnostics_are_unchanged() {
        let excerpt = Excerpt::from_bytes(b"first\nsecond");
        assert_eq!(excerpt.body(), "first\nsecond");
        assert!(!excerpt.omitted());
        assert_eq!(excerpt.into_message(), "first\nsecond");
    }
}
