use std::num::NonZeroU16;

/// How mathematics is delimited in the emitted LaTeX.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MathDelims {
    /// `\(inline\)` and `\[display\]`, which is what pandoc emits.
    #[default]
    Latex,
    /// `$inline$` and `$$display$$`.
    Dollars,
}

/// What the run should produce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A standalone `AsciiDoc` document.
    AsciiDoc,
    /// A standalone HTML document rendered from the house `AsciiDoc`.
    Html,
    /// LaTeX source only. No TeX engine required.
    Tex(MathDelims),
    /// LaTeX source and a rendered PDF.
    Pdf(MathDelims),
}

impl Default for Target {
    fn default() -> Self {
        Self::Pdf(MathDelims::default())
    }
}

/// A valid hard-wrap column for generated source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapColumn(NonZeroU16);

impl WrapColumn {
    /// Construct a nonzero wrap column.
    #[must_use]
    pub const fn new(columns: NonZeroU16) -> Self {
        Self(columns)
    }

    /// The column value passed to pandoc.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.0.get()
    }
}

impl Default for WrapColumn {
    fn default() -> Self {
        Self(NonZeroU16::new(80).expect("80 is nonzero"))
    }
}

impl TryFrom<u16> for WrapColumn {
    type Error = ZeroWrapColumn;

    fn try_from(value: u16) -> Result<Self, Self::Error> {
        NonZeroU16::new(value).map(Self).ok_or(ZeroWrapColumn)
    }
}

/// A zero wrap column is not accepted by pandoc.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroWrapColumn;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_is_not_a_valid_wrap_column() {
        assert_eq!(WrapColumn::try_from(0), Err(ZeroWrapColumn));
        assert_eq!(WrapColumn::try_from(1).map(WrapColumn::get), Ok(1));
    }
}
