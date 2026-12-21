//! Typed Bekker pagination and Aristotelian citation locators.
//!
//! Editorial mechanics (no Aristotelian term, hence English): works, their
//! Bekker page spans and division forms, single coordinates ([`Bekker`]),
//! ranges ([`BekkerRange`]), editorial divisions ([`Division`]), and validated
//! locators ([`Locus`]) with Greek and Latin parsing and formatting.
//!
//! No cached Greek text lives here: only the page ranges, division rules, and
//! tag tables of the seven Aristotelian works tracked by the citation checker.

use core::cmp::Ordering;
use core::fmt;
use core::num::{NonZeroU8, NonZeroU16};
use core::str::FromStr;

/// Number of line slots per Bekker column in the absolute position order.
pub const COLUMN_SLOTS: u32 = 100;

/// Maximum Bekker page accepted by the 2-to-4-digit grammar.
const MAX_PAGE: u16 = 9999;

/// Minimum Bekker page accepted by the 2-to-4-digit grammar.
const MIN_PAGE: u16 = 10;

/// Maximum chapter, section, or line number (strictly below [`COLUMN_SLOTS`]).
const MAX_UNIT: u8 = 99;

/// Greek book letters (`Α..Κ`, books 1..=10).
const GREEK_BOOKS: [char; 10] = ['Α', 'Β', 'Γ', 'Δ', 'Ε', 'Ζ', 'Η', 'Θ', 'Ι', 'Κ'];

/// Roman book numerals (`I..X`, books 1..=10).
const ROMAN_BOOKS: [&str; 10] = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X"];

/// Editorial citation style.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Style {
    /// Rust and Lean comment style: Greek book letters and Greek work tags
    /// (the *Nicomachean Ethics* is untagged).
    Greek,
    /// Documentation style: Roman book numerals (also accepting Greek book
    /// letters on input) and Latin or title work tags.
    Latin,
}

/// Aristotelian work recognised by the typed locus apparatus.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Work {
    /// *Nicomachean Ethics* (Bekker pages 1094..=1181, divided into books and chapters).
    EN,
    /// *Politics* (Bekker pages 1252..=1342, divided into books and chapters).
    Pol,
    /// *Rhetoric* (Bekker pages 1354..=1420, divided into books and chapters).
    Rhet,
    /// *Topics* (Bekker pages 100..=164, divided into books and chapters).
    Top,
    /// *Poetics* (Bekker pages 1447..=1462, bookless chapters).
    Poet,
    /// *Athenaion Politeia* (no Bekker pagination; bookless chapters and sections).
    AthPol,
    /// *Physics* (Bekker pages 184..=267, divided into books and chapters).
    Phys,
}

impl Work {
    /// Every recognised work in canonical order.
    pub const ALL: &'static [Self] = &[
        Self::EN,
        Self::Pol,
        Self::Rhet,
        Self::Top,
        Self::Poet,
        Self::AthPol,
        Self::Phys,
    ];

    /// Canonical key matching `proofs/citations.py`.
    #[must_use]
    pub const fn key(self) -> &'static str {
        match self {
            Self::EN => "EN",
            Self::Pol => "Pol.",
            Self::Rhet => "Rhet.",
            Self::Top => "Top.",
            Self::Poet => "Poet.",
            Self::AthPol => "Ath. Pol.",
            Self::Phys => "Phys.",
        }
    }

    /// Inclusive Bekker page bounds `(first, last)`, or `None` when the work
    /// has no Bekker pagination (`AthPol`).
    #[must_use]
    pub const fn pages(self) -> Option<(u16, u16)> {
        match self {
            Self::EN => Some((1094, 1181)),
            Self::Pol => Some((1252, 1342)),
            Self::Rhet => Some((1354, 1420)),
            Self::Top => Some((100, 164)),
            Self::Poet => Some((1447, 1462)),
            Self::AthPol => None,
            Self::Phys => Some((184, 267)),
        }
    }

    /// First Bekker page of the work, if Bekker-paginated.
    #[must_use]
    pub const fn first_page(self) -> Option<u16> {
        match self.pages() {
            Some((first, _)) => Some(first),
            None => None,
        }
    }

    /// Whether `page` falls within this work's Bekker page range.
    #[must_use]
    pub const fn contains_page(self, page: u16) -> bool {
        match self.pages() {
            Some((first, last)) => page >= first && page <= last,
            None => false,
        }
    }

    /// Resolve a Bekker page number to the unique work owning that page range.
    #[must_use]
    pub const fn from_page(page: u16) -> Option<Self> {
        match page {
            1094..=1181 => Some(Self::EN),
            1252..=1342 => Some(Self::Pol),
            1354..=1420 => Some(Self::Rhet),
            100..=164 => Some(Self::Top),
            1447..=1462 => Some(Self::Poet),
            184..=267 => Some(Self::Phys),
            _ => None,
        }
    }

    /// Whether the work is divided into books (`book.chapter`).
    #[must_use]
    pub const fn has_books(self) -> bool {
        matches!(
            self,
            Self::EN | Self::Pol | Self::Rhet | Self::Top | Self::Phys
        )
    }

    /// Whether the work uses `chapter.section` numbering (`AthPol`).
    #[must_use]
    pub const fn has_sections(self) -> bool {
        matches!(self, Self::AthPol)
    }

    /// Whether `division` has a legal editorial form for this work.
    #[must_use]
    pub const fn accepts_division(self, division: Division) -> bool {
        match division {
            Division::BookChapter(_) => self.has_books(),
            Division::Chapter(_) => !self.has_books(),
            Division::Section(_) => self.has_sections(),
        }
    }

    /// Accepted work tags in `style`, primary tag first.
    #[must_use]
    pub const fn tags(self, style: Style) -> &'static [&'static str] {
        match (self, style) {
            (Self::EN, Style::Greek) => &[],
            (Self::EN, Style::Latin) => &["EN", "NE", "_Nicomachean Ethics_", "_Ethics_"],
            (Self::Pol, Style::Greek) => &["Πολ."],
            (Self::Pol, Style::Latin) => &["Pol.", "_Politics_", "_Pol._"],
            (Self::Rhet, Style::Greek) => &["Ῥητ."],
            (Self::Rhet, Style::Latin) => &["Rhet.", "_Rhetoric_"],
            (Self::Top, Style::Greek) => &["Τοπ."],
            (Self::Top, Style::Latin) => &["Top.", "_Topics_"],
            (Self::Poet, Style::Greek) => &["Ποιητ."],
            (Self::Poet, Style::Latin) => &["Poet.", "_Poetics_"],
            (Self::AthPol, Style::Greek) => &["Ἀθ. Πολ."],
            (Self::AthPol, Style::Latin) => &["Ath. Pol.", "_Athenaion Politeia_"],
            (Self::Phys, Style::Greek) => &["Φυσ."],
            (Self::Phys, Style::Latin) => &["Phys.", "_Physics_"],
        }
    }

    /// Primary display tag in `style` (`None` for `EN` in [`Style::Greek`]).
    #[must_use]
    pub const fn primary_tag(self, style: Style) -> Option<&'static str> {
        let tags = self.tags(style);
        if tags.is_empty() { None } else { Some(tags[0]) }
    }

    /// Match an exact work tag in `style`.
    #[must_use]
    pub const fn from_tag(tag: &str, style: Style) -> Option<Self> {
        let tag_bytes = tag.as_bytes();
        let mut w = 0;
        while w < Self::ALL.len() {
            let work = Self::ALL[w];
            let tags = work.tags(style);
            let mut t = 0;
            while t < tags.len() {
                if bytes_eq(tag_bytes, tags[t].as_bytes()) {
                    return Some(work);
                }
                t += 1;
            }
            w += 1;
        }
        None
    }
}

/// Bekker page column (`a` = left, `b` = right).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Column {
    /// Left column (`a`).
    Left,
    /// Right column (`b`).
    Right,
}

impl Column {
    /// Column letter (`'a'` or `'b'`).
    #[must_use]
    pub const fn as_char(self) -> char {
        match self {
            Self::Left => 'a',
            Self::Right => 'b',
        }
    }

    /// Parse a column letter (`'a'` or `'b'`).
    #[must_use]
    pub const fn from_char(ch: char) -> Option<Self> {
        match ch {
            'a' => Some(Self::Left),
            'b' => Some(Self::Right),
            _ => None,
        }
    }

    const fn index(self) -> u32 {
        match self {
            Self::Left => 0,
            Self::Right => 1,
        }
    }

    const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            b'a' => Some(Self::Left),
            b'b' => Some(Self::Right),
            _ => None,
        }
    }
}

impl fmt::Display for Column {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Left => "a",
            Self::Right => "b",
        })
    }
}

/// A single Bekker coordinate: 2-to-4-digit page, column, and optional line
/// (`1..=99`).
///
/// [`Ord`] orders by [`Bekker::position`], matching `citations.py`'s absolute
/// line order: page-only coordinates occupy line slot `0` and sort before line
/// `1` of the same column.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Bekker {
    page: NonZeroU16,
    column: Column,
    line: Option<NonZeroU8>,
}

impl Bekker {
    /// Construct a Bekker coordinate when `page` is in `10..=9999` and `line`
    /// is either `None` or `Some(1..=99)`.
    #[must_use]
    pub const fn new(page: u16, column: Column, line: Option<u8>) -> Option<Self> {
        if page < MIN_PAGE || page > MAX_PAGE {
            return None;
        }
        let Some(page) = NonZeroU16::new(page) else {
            return None;
        };
        let line = match line {
            None => None,
            Some(n) if n >= 1 && n <= MAX_UNIT => NonZeroU8::new(n),
            Some(_) => return None,
        };
        Some(Self { page, column, line })
    }

    /// Bekker page (`10..=9999`).
    #[must_use]
    pub const fn page(self) -> u16 {
        self.page.get()
    }

    /// Bekker column (`a` or `b`).
    #[must_use]
    pub const fn column(self) -> Column {
        self.column
    }

    /// Bekker line (`1..=99`), or `None` for a page-and-column coordinate.
    #[must_use]
    pub const fn line(self) -> Option<u8> {
        match self.line {
            Some(line) => Some(line.get()),
            None => None,
        }
    }

    const fn line_slot(self) -> u32 {
        match self.line {
            Some(line) => line.get() as u32,
            None => 0,
        }
    }

    /// Global absolute position `((page * 2) + col) * 100 + line_or_0`.
    ///
    /// Strictly order-isomorphic to `citations.py`'s `Locus.absolute(first)`
    /// for every `first <= page`, and injective over all valid `Bekker` values.
    #[must_use]
    pub const fn position(self) -> u32 {
        ((self.page.get() as u32) * 2 + self.column.index()) * COLUMN_SLOTS + self.line_slot()
    }

    /// Position relative to `first_page`, matching `citations.py`'s
    /// `Locus.absolute(first)`. Returns `None` when `self.page() < first_page`.
    #[must_use]
    pub const fn offset_from(self, first_page: u16) -> Option<u32> {
        let Some(delta) = self.page.get().checked_sub(first_page) else {
            return None;
        };
        Some(((delta as u32) * 2 + self.column.index()) * COLUMN_SLOTS + self.line_slot())
    }

    /// The work owning this Bekker page, if any.
    #[must_use]
    pub const fn work(self) -> Option<Work> {
        Work::from_page(self.page.get())
    }

    /// Parse a single Bekker coordinate (with or without a line number).
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::Malformed`] when the input is not a valid
    /// 2-to-4-digit page, column (`a`/`b`), and optional line (`1..=99`) with
    /// no leading zeros or surrounding whitespace.
    pub const fn parse(input: &str) -> Result<Self, ParseError> {
        match parse_bekker_prefix(input.as_bytes()) {
            Ok((bekker, [])) => Ok(bekker),
            Ok(_) => Err(ParseError::Malformed),
            Err(err) => Err(err),
        }
    }
}

impl Ord for Bekker {
    fn cmp(&self, other: &Self) -> Ordering {
        self.position().cmp(&other.position())
    }
}

impl PartialOrd for Bekker {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Bekker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", self.page, self.column)?;
        if let Some(line) = self.line {
            write!(f, "{line}")?;
        }
        Ok(())
    }
}

impl FromStr for Bekker {
    type Err = ParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// A Bekker point or ascending range, with lines or page-only (same-column,
/// cross-column, cross-page, and page-only spans).
///
/// Invariants:
/// - When `end` is `Some(end)`, `start <= end` and `start.line().is_some() == end.line().is_some()`.
/// - When `end` is `Some(end)` and `start.line().is_none()`, `start < end`
///   (identical page and column endpoints are refused as redundant).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BekkerRange {
    start: Bekker,
    end: Option<Bekker>,
}

impl BekkerRange {
    /// A single Bekker point.
    #[must_use]
    pub const fn point(point: Bekker) -> Self {
        Self {
            start: point,
            end: None,
        }
    }

    /// An ascending Bekker range from `start` through `end`.
    ///
    /// # Errors
    ///
    /// - [`ParseError::Malformed`] when only one endpoint carries a line, or
    ///   when a page-only range names the same page and column at both ends.
    /// - [`ParseError::BadRange`] when `end < start`.
    pub const fn range(start: Bekker, end: Bekker) -> Result<Self, ParseError> {
        if start.line().is_some() != end.line().is_some() {
            return Err(ParseError::Malformed);
        }
        if start.line().is_none()
            && start.page() == end.page()
            && start.column().index() == end.column().index()
        {
            return Err(ParseError::Malformed);
        }
        if end.position() < start.position() {
            return Err(ParseError::BadRange);
        }
        Ok(Self {
            start,
            end: Some(end),
        })
    }

    /// Starting coordinate of the point or range.
    #[must_use]
    pub const fn start(self) -> Bekker {
        self.start
    }

    /// Ending coordinate of a range, or `None` for a single point.
    #[must_use]
    pub const fn end(self) -> Option<Bekker> {
        self.end
    }

    /// Whether this point or range carries no line numbers.
    #[must_use]
    pub const fn is_page_only(self) -> bool {
        self.start.line().is_none()
    }

    /// Inclusive slot interval `[lo, hi]` where a page-only endpoint covers
    /// lines `1..=99` of its column.
    const fn span_bounds(self) -> (u32, u32) {
        let lo = self.start.position() + if self.start.line().is_none() { 1 } else { 0 };
        let end = match self.end {
            Some(end) => end,
            None => self.start,
        };
        let hi = end.position() + if end.line().is_none() { 99 } else { 0 };
        (lo, hi)
    }

    /// Whether `self` and `other` share at least one Bekker line slot.
    ///
    /// Page-only endpoints span lines `1..=99` of their column, so `1107b`
    /// overlaps `1107b28-29` and does not overlap `1107a33`.
    #[must_use]
    pub const fn overlaps(self, other: Self) -> bool {
        let (lo_a, hi_a) = self.span_bounds();
        let (lo_b, hi_b) = other.span_bounds();
        lo_a <= hi_b && lo_b <= hi_a
    }

    /// Whether every Bekker line slot in `other` lies within `self`.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        let (lo_a, hi_a) = self.span_bounds();
        let (lo_b, hi_b) = other.span_bounds();
        lo_a <= lo_b && hi_b <= hi_a
    }

    /// Parse a Bekker point or contracted range (accepting `-` or en dash `–`).
    ///
    /// # Errors
    ///
    /// - [`ParseError::Malformed`] on malformed digits, leading zeros, lines
    ///   `>= 100`, dangling dash, mixed line/page-only ends, or a repeated
    ///   page+column or column endpoint.
    /// - [`ParseError::BadRange`] when the range ends before it begins.
    pub const fn parse(input: &str) -> Result<Self, ParseError> {
        match parse_bekker_endpoints(input.as_bytes()) {
            Ok((start, None)) => Ok(Self::point(start)),
            Ok((start, Some(end))) => Self::range(start, end),
            Err(err) => Err(err),
        }
    }
}

impl fmt::Display for BekkerRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.start)?;
        if let Some(end) = self.end {
            if end.page() == self.start.page() && end.column() == self.start.column() {
                if let Some(line) = end.line() {
                    write!(f, "-{line}")?;
                }
            } else if end.page() == self.start.page() {
                write!(f, "-{}", end.column())?;
                if let Some(line) = end.line() {
                    write!(f, "{line}")?;
                }
            } else {
                write!(f, "-{end}")?;
            }
        }
        Ok(())
    }
}

impl FromStr for BekkerRange {
    type Err = ParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// Editorial book number (`1..=10`), formatted as Greek `Α..Κ` or Roman `I..X`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Book(NonZeroU8);

impl Book {
    /// Construct a book number in `1..=10`.
    #[must_use]
    pub const fn new(number: u8) -> Option<Self> {
        if number < 1 || number > 10 {
            return None;
        }
        match NonZeroU8::new(number) {
            Some(nz) => Some(Self(nz)),
            None => None,
        }
    }

    /// 1-based book number (`1..=10`).
    #[must_use]
    pub const fn number(self) -> u8 {
        self.0.get()
    }

    /// Greek book letter (`Α..Κ`).
    #[must_use]
    pub const fn greek(self) -> char {
        GREEK_BOOKS[(self.0.get() - 1) as usize]
    }

    /// Roman book numeral (`I..X`).
    #[must_use]
    pub const fn roman(self) -> &'static str {
        ROMAN_BOOKS[(self.0.get() - 1) as usize]
    }

    /// Parse a book numeral or Greek book letter in `style`.
    ///
    /// [`Style::Greek`] accepts only Greek letters (`Α..Κ`); [`Style::Latin`]
    /// accepts Roman numerals (`I..X`) and Greek letters (`Α..Κ`).
    #[must_use]
    pub const fn parse(text: &str, style: Style) -> Option<Self> {
        let bytes = text.as_bytes();
        if let Some(book) = parse_greek_book(bytes) {
            return Some(book);
        }
        match style {
            Style::Greek => None,
            Style::Latin => parse_roman_book(bytes),
        }
    }
}

impl fmt::Display for Book {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.greek())
    }
}

/// Book and chapter (or ascending chapter range within one book).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BookChapter {
    book: Book,
    chapter: NonZeroU8,
    through: Option<NonZeroU8>,
}

impl BookChapter {
    /// A single `book.chapter` with `chapter` in `1..=99`.
    #[must_use]
    pub const fn new(book: Book, chapter: u8) -> Option<Self> {
        let Some(chapter) = unit_nz(chapter) else {
            return None;
        };
        Some(Self {
            book,
            chapter,
            through: None,
        })
    }

    /// An ascending chapter range `book.chapter-through` with `1 <= chapter < through <= 99`.
    #[must_use]
    pub const fn range(book: Book, chapter: u8, through: u8) -> Option<Self> {
        let (Some(chapter), Some(through)) = (unit_nz(chapter), unit_nz(through)) else {
            return None;
        };
        if through.get() <= chapter.get() {
            return None;
        }
        Some(Self {
            book,
            chapter,
            through: Some(through),
        })
    }

    /// Book number.
    #[must_use]
    pub const fn book(self) -> Book {
        self.book
    }

    /// Starting chapter (`1..=99`).
    #[must_use]
    pub const fn chapter(self) -> u8 {
        self.chapter.get()
    }

    /// Last chapter of an ascending chapter range, if any.
    #[must_use]
    pub const fn through(self) -> Option<u8> {
        match self.through {
            Some(last) => Some(last.get()),
            None => None,
        }
    }
}

/// Bookless chapter (or ascending chapter range), used by the *Poetics* and
/// chapter-level *Athenaion Politeia* references.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Chapter {
    chapter: NonZeroU8,
    through: Option<NonZeroU8>,
}

impl Chapter {
    /// A single chapter in `1..=99`.
    #[must_use]
    pub const fn new(chapter: u8) -> Option<Self> {
        let Some(chapter) = unit_nz(chapter) else {
            return None;
        };
        Some(Self {
            chapter,
            through: None,
        })
    }

    /// An ascending chapter range `chapter-through` with `1 <= chapter < through <= 99`.
    #[must_use]
    pub const fn range(chapter: u8, through: u8) -> Option<Self> {
        let (Some(chapter), Some(through)) = (unit_nz(chapter), unit_nz(through)) else {
            return None;
        };
        if through.get() <= chapter.get() {
            return None;
        }
        Some(Self {
            chapter,
            through: Some(through),
        })
    }

    /// Starting chapter (`1..=99`).
    #[must_use]
    pub const fn chapter(self) -> u8 {
        self.chapter.get()
    }

    /// Last chapter of an ascending chapter range, if any.
    #[must_use]
    pub const fn through(self) -> Option<u8> {
        match self.through {
            Some(last) => Some(last.get()),
            None => None,
        }
    }
}

/// Bookless `chapter.section` (or ascending section range `chapter.section-last`),
/// used by the *Athenaion Politeia*.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Section {
    chapter: NonZeroU8,
    start: NonZeroU8,
    last: Option<NonZeroU8>,
}

impl Section {
    /// A single `chapter.section` with both in `1..=99`.
    #[must_use]
    pub const fn new(chapter: u8, section: u8) -> Option<Self> {
        let (Some(chapter), Some(start)) = (unit_nz(chapter), unit_nz(section)) else {
            return None;
        };
        Some(Self {
            chapter,
            start,
            last: None,
        })
    }

    /// An ascending section range `chapter.section-last` with `1 <= section < last <= 99`.
    #[must_use]
    pub const fn range(chapter: u8, section: u8, last_section: u8) -> Option<Self> {
        let (Some(chapter), Some(start), Some(last)) =
            (unit_nz(chapter), unit_nz(section), unit_nz(last_section))
        else {
            return None;
        };
        if last.get() <= start.get() {
            return None;
        }
        Some(Self {
            chapter,
            start,
            last: Some(last),
        })
    }

    /// Chapter number (`1..=99`).
    #[must_use]
    pub const fn chapter(self) -> u8 {
        self.chapter.get()
    }

    /// Starting section number (`1..=99`).
    #[must_use]
    pub const fn section(self) -> u8 {
        self.start.get()
    }

    /// Last section of an ascending section range, if any.
    #[must_use]
    pub const fn last_section(self) -> Option<u8> {
        match self.last {
            Some(last) => Some(last.get()),
            None => None,
        }
    }
}

/// Editorial division part of a [`Locus`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Division {
    /// Book and chapter (or ascending chapter range within one book).
    BookChapter(BookChapter),
    /// Bookless chapter (or ascending chapter range).
    Chapter(Chapter),
    /// Bookless chapter and section (or ascending section range).
    Section(Section),
}

impl Division {
    /// Return a formatter for this division in `style`.
    #[must_use]
    pub const fn display(self, style: Style) -> DivisionDisplay {
        DivisionDisplay {
            division: self,
            style,
        }
    }

    /// Whether `self` and `other` share at least one chapter or section.
    ///
    /// For works accepting both bookless chapters and chapter-sections (such
    /// as `AthPol`), a `Chapter` range overlaps any `Section` whose chapter
    /// falls inside it. `BookChapter` never overlaps bookless forms.
    #[must_use]
    pub const fn overlaps(self, other: Self) -> bool {
        match (self, other) {
            (Self::BookChapter(lhs), Self::BookChapter(rhs)) => {
                if lhs.book().number() != rhs.book().number() {
                    return false;
                }
                let lhs_hi = match lhs.through() {
                    Some(v) => v,
                    None => lhs.chapter(),
                };
                let rhs_hi = match rhs.through() {
                    Some(v) => v,
                    None => rhs.chapter(),
                };
                lhs.chapter() <= rhs_hi && rhs.chapter() <= lhs_hi
            }
            (Self::Chapter(lhs), Self::Chapter(rhs)) => {
                let lhs_hi = match lhs.through() {
                    Some(v) => v,
                    None => lhs.chapter(),
                };
                let rhs_hi = match rhs.through() {
                    Some(v) => v,
                    None => rhs.chapter(),
                };
                lhs.chapter() <= rhs_hi && rhs.chapter() <= lhs_hi
            }
            (Self::Section(lhs), Self::Section(rhs)) => {
                if lhs.chapter() != rhs.chapter() {
                    return false;
                }
                let lhs_hi = match lhs.last_section() {
                    Some(v) => v,
                    None => lhs.section(),
                };
                let rhs_hi = match rhs.last_section() {
                    Some(v) => v,
                    None => rhs.section(),
                };
                lhs.section() <= rhs_hi && rhs.section() <= lhs_hi
            }
            (Self::Chapter(ch), Self::Section(sec)) | (Self::Section(sec), Self::Chapter(ch)) => {
                let ch_hi = match ch.through() {
                    Some(v) => v,
                    None => ch.chapter(),
                };
                ch.chapter() <= sec.chapter() && sec.chapter() <= ch_hi
            }
            (Self::BookChapter(_), Self::Chapter(_) | Self::Section(_))
            | (Self::Chapter(_) | Self::Section(_), Self::BookChapter(_)) => false,
        }
    }
}

/// Formatting adapter for [`Division`] in a chosen [`Style`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DivisionDisplay {
    division: Division,
    style: Style,
}

impl fmt::Display for DivisionDisplay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.division {
            Division::BookChapter(bc) => {
                match self.style {
                    Style::Greek => write!(f, "{}.{}", bc.book().greek(), bc.chapter())?,
                    Style::Latin => write!(f, "{}.{}", bc.book().roman(), bc.chapter())?,
                }
                if let Some(through) = bc.through() {
                    write!(f, "-{through}")?;
                }
            }
            Division::Chapter(ch) => {
                write!(f, "{}", ch.chapter())?;
                if let Some(through) = ch.through() {
                    write!(f, "-{through}")?;
                }
            }
            Division::Section(sec) => {
                write!(f, "{}.{}", sec.chapter(), sec.section())?;
                if let Some(last) = sec.last_section() {
                    write!(f, "-{last}")?;
                }
            }
        }
        Ok(())
    }
}

impl fmt::Display for Division {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.display(Style::Greek).fmt(f)
    }
}

/// A validated Aristotelian citation locator: work, optional editorial
/// division, and optional Bekker range.
///
/// Invariants:
/// - At least one of `division` or `bekker` is present.
/// - If `division` is present, `work.accepts_division(division)` holds.
/// - If `bekker` is present, `work` is Bekker-paginated and both `start.page()`
///   and `end.page()` (when present) fall within `work.pages()`.
///
/// Total order compares `work`, then `bekker` (by absolute Bekker position),
/// then `division`.
#[doc(alias = "citation")]
#[doc(alias = "locator")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Locus {
    work: Work,
    division: Option<Division>,
    bekker: Option<BekkerRange>,
}

impl Locus {
    /// Construct a validated locator.
    ///
    /// # Errors
    ///
    /// - [`ParseError::Malformed`] when both `division` and `bekker` are `None`.
    /// - [`ParseError::TagContradictsPage`] when `bekker` is `Some` and either
    ///   endpoint lies outside `work.pages()` (or `work` has no Bekker pages).
    /// - [`ParseError::ChapterForm`] when `division` is `Some` and does not fit `work`.
    pub const fn new(
        work: Work,
        division: Option<Division>,
        bekker: Option<BekkerRange>,
    ) -> Result<Self, ParseError> {
        if division.is_none() && bekker.is_none() {
            return Err(ParseError::Malformed);
        }
        if let Some(range) = bekker {
            let start_page = range.start().page();
            if !work.contains_page(start_page) {
                return Err(ParseError::TagContradictsPage {
                    work,
                    page: start_page,
                    page_work: Work::from_page(start_page),
                });
            }
            if let Some(end) = range.end() {
                let end_page = end.page();
                if !work.contains_page(end_page) {
                    return Err(ParseError::TagContradictsPage {
                        work,
                        page: end_page,
                        page_work: Work::from_page(end_page),
                    });
                }
            }
        }
        if let Some(div) = division
            && !work.accepts_division(div)
        {
            return Err(ParseError::ChapterForm {
                work,
                division: div,
            });
        }
        Ok(Self {
            work,
            division,
            bekker,
        })
    }

    /// The resolved work.
    #[must_use]
    pub const fn work(self) -> Work {
        self.work
    }

    /// The editorial book/chapter/section part, if cited.
    #[must_use]
    pub const fn division(self) -> Option<Division> {
        self.division
    }

    /// The Bekker coordinate or range, if cited.
    #[must_use]
    pub const fn bekker(self) -> Option<BekkerRange> {
        self.bekker
    }

    /// Whether `self` and `other` overlap, when decidable without a chapter-to-page
    /// table.
    ///
    /// Returns `Some(false)` when the two locators name different works. Within
    /// one work, compares Bekker ranges when both carry one, else editorial
    /// divisions when both carry one; returns `None` when one locator carries
    /// only a division and the other carries only a Bekker range.
    #[must_use]
    pub const fn overlaps(self, other: Self) -> Option<bool> {
        if self.work as u8 != other.work as u8 {
            return Some(false);
        }
        if let (Some(lhs), Some(rhs)) = (self.bekker, other.bekker) {
            return Some(lhs.overlaps(rhs));
        }
        if let (Some(lhs), Some(rhs)) = (self.division, other.division) {
            return Some(lhs.overlaps(rhs));
        }
        None
    }

    /// Parse a single strict locator in `style`, with no carried work tag.
    ///
    /// Evaluates in `const` context, so valid Bekker citations can be checked
    /// at compile time without `alloc`:
    ///
    /// ```
    /// use ethica::{Locus, Style, Work};
    ///
    /// const INPUT: &str = "Α.1 1094a3-6";
    /// const LATIN: &str = "I.1 1094a3-6";
    /// const EN_I_1: Locus = match Locus::parse(INPUT, Style::Greek) {
    ///     Ok(locus) => locus,
    ///     Err(_) => panic!("valid Bekker locus"),
    /// };
    ///
    /// assert_eq!(EN_I_1.work(), Work::EN);
    /// assert_eq!(EN_I_1.display(Style::Latin).to_string(), LATIN);
    /// ```
    ///
    /// # Errors
    ///
    /// Returns a typed [`ParseError`] matching `proofs/citations.py`'s syntax,
    /// range, tag-vs-page, and chapter-form checks.
    pub const fn parse(input: &str, style: Style) -> Result<Self, ParseError> {
        Self::parse_with_carried(input, style, None)
    }

    /// Parse a single strict locator in `style`, optionally carrying a work
    /// tag from an earlier item in a list of chapters.
    ///
    /// As in `proofs/citations.py`, a carried work tag applies only when a
    /// division is present, yields to a Bekker page belonging to another work,
    /// and never turns a bare Arabic number into a chapter of a booked work.
    /// Error precedence follows `proofs/citations.py`: syntax and spacing
    /// (`Malformed`), work-tag contradiction (`TagContradictsPage`), division
    /// form (`ChapterForm`), range page bounds, then range order (`BadRange`).
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::Malformed`], [`ParseError::TagContradictsPage`],
    /// [`ParseError::UnknownPage`], [`ParseError::ChapterForm`],
    /// [`ParseError::RangeCrossesWork`], or [`ParseError::BadRange`].
    pub const fn parse_with_carried(
        input: &str,
        style: Style,
        carried: Option<Work>,
    ) -> Result<Self, ParseError> {
        if !has_strict_spacing(input) {
            return Err(ParseError::Malformed);
        }

        let (explicit_tag, rest) = strip_work_tag(input.as_bytes(), style);
        if rest.is_empty() {
            return Err(ParseError::Malformed);
        }

        let (division, endpoints) = match parse_division_and_endpoints(rest, style) {
            Ok(parsed) => parsed,
            Err(err) => return Err(err),
        };

        // A bare page-only Bekker coordinate is a locator only after a tag or division.
        if let Some((start, _)) = endpoints
            && start.line().is_none()
            && explicit_tag.is_none()
            && division.is_none()
        {
            return Err(ParseError::Malformed);
        }

        let (work, resolved) = match resolve_locus_work(explicit_tag, carried, division, endpoints) {
            Ok(pair) => pair,
            Err(err) => return Err(err),
        };

        // Precedence matching citations.py: start page vs work tag, then chapter
        // form, then end page bounds, then Bekker range order.
        if let Some((start, _)) = endpoints {
            let start_page = start.page();
            if !resolved.contains_page(start_page) {
                return Err(ParseError::TagContradictsPage {
                    work: resolved,
                    page: start_page,
                    page_work: Work::from_page(start_page),
                });
            }
        }

        if let Some(div) = division
            && !resolved.accepts_division(div)
        {
            return Err(ParseError::ChapterForm {
                work: resolved,
                division: div,
            });
        }

        let bekker = match endpoints {
            None => None,
            Some((start, None)) => Some(BekkerRange::point(start)),
            Some((start, Some(end))) => {
                let end_page = end.page();
                if !resolved.contains_page(end_page) {
                    let end_work = Work::from_page(end_page);
                    if work.is_some() {
                        return Err(ParseError::TagContradictsPage {
                            work: resolved,
                            page: end_page,
                            page_work: end_work,
                        });
                    }
                    return Err(ParseError::RangeCrossesWork {
                        work: resolved,
                        end_page,
                        end_work,
                    });
                }
                match BekkerRange::range(start, end) {
                    Ok(range) => Some(range),
                    Err(err) => return Err(err),
                }
            }
        };

        Ok(Self {
            work: resolved,
            division,
            bekker,
        })
    }

    /// Return a zero-allocation `Display` wrapper formatting this locator in `style`.
    ///
    /// Every locator round-trips through `Locus::parse(..., Style::Latin)`.
    /// In [`Style::Greek`], every locator round-trips except a page-only
    /// *Nicomachean Ethics* locator without a division, because `EN` has no
    /// Greek work tag and bare page-only locators are refused without a tag or
    /// division.
    #[must_use]
    pub const fn display(self, style: Style) -> LocusDisplay {
        LocusDisplay { locus: self, style }
    }
}

impl Ord for Locus {
    fn cmp(&self, other: &Self) -> Ordering {
        self.work
            .cmp(&other.work)
            .then_with(|| self.bekker.cmp(&other.bekker))
            .then_with(|| self.division.cmp(&other.division))
    }
}

impl PartialOrd for Locus {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Formatting adapter for [`Locus`] in a chosen [`Style`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocusDisplay {
    locus: Locus,
    style: Style,
}

impl fmt::Display for LocusDisplay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut wrote = false;
        let emit_tag = match (self.locus.work, self.style) {
            (Work::EN, Style::Greek) => None,
            (Work::EN, Style::Latin) => {
                if self.locus.division.is_none()
                    && self.locus.bekker.is_some_and(BekkerRange::is_page_only)
                {
                    Work::EN.primary_tag(Style::Latin)
                } else {
                    None
                }
            }
            (work, style) => work.primary_tag(style),
        };

        if let Some(tag) = emit_tag {
            f.write_str(tag)?;
            wrote = true;
        }
        if let Some(division) = self.locus.division {
            if wrote {
                f.write_str(" ")?;
            }
            write!(f, "{}", division.display(self.style))?;
            wrote = true;
        }
        if let Some(bekker) = self.locus.bekker {
            if wrote {
                f.write_str(" ")?;
            }
            write!(f, "{bekker}")?;
        }
        Ok(())
    }
}

impl fmt::Display for Locus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.display(Style::Greek).fmt(f)
    }
}

/// Typed failure when parsing or constructing a [`Bekker`], [`BekkerRange`],
/// or [`Locus`].
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseError {
    /// Syntax error, loose whitespace, leading zero, component `>= 100`,
    /// redundant range endpoint, non-ascending chapter/section range, or bare
    /// page-only locator.
    Malformed,
    /// Bekker range ends before it begins (`end < start`).
    BadRange,
    /// Editorial division form does not fit the work.
    ChapterForm {
        /// The resolved work.
        work: Work,
        /// The incompatible division.
        division: Division,
    },
    /// Work tag contradicts the Bekker page (or the work has no Bekker pages).
    TagContradictsPage {
        /// The work named by the tag or constructor.
        work: Work,
        /// The offending Bekker page.
        page: u16,
        /// The work owning `page`, if any.
        page_work: Option<Work>,
    },
    /// Untagged Bekker start page lies outside every recognised work.
    UnknownPage {
        /// The unrecognised Bekker page.
        page: u16,
    },
    /// Untagged Bekker range ends outside its starting work's page bounds.
    RangeCrossesWork {
        /// The work resolved from the starting Bekker page.
        work: Work,
        /// The out-of-bounds ending Bekker page.
        end_page: u16,
        /// The work owning `end_page`, if it belongs to another recognised work.
        end_work: Option<Work>,
    },
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed locator component"),
            Self::BadRange => f.write_str("range ends before it begins"),
            Self::ChapterForm { work, division } => {
                write!(
                    f,
                    "chapter form {} does not fit {}",
                    division.display(Style::Latin),
                    work.key()
                )
            }
            Self::TagContradictsPage {
                work,
                page,
                page_work,
            } => match page_work {
                Some(actual) => write!(
                    f,
                    "work tag {} contradicts Bekker page {} ({})",
                    work.key(),
                    page,
                    actual.key()
                ),
                None => write!(
                    f,
                    "work tag {} contradicts Bekker page {}",
                    work.key(),
                    page
                ),
            },
            Self::UnknownPage { page } => {
                write!(f, "Bekker page {page} is outside the recognised works")
            }
            Self::RangeCrossesWork {
                work,
                end_page,
                end_work,
            } => match end_work {
                Some(other) => write!(
                    f,
                    "Bekker range in {} ends at page {} ({})",
                    work.key(),
                    end_page,
                    other.key()
                ),
                None => write!(
                    f,
                    "Bekker range in {} ends outside its pages at {}",
                    work.key(),
                    end_page
                ),
            },
        }
    }
}

impl core::error::Error for ParseError {}

// Internal parsing helpers ----------------------------------------------------

const GREEK_BOOK_BYTES: [&[u8]; 10] = [
    "Α".as_bytes(),
    "Β".as_bytes(),
    "Γ".as_bytes(),
    "Δ".as_bytes(),
    "Ε".as_bytes(),
    "Ζ".as_bytes(),
    "Η".as_bytes(),
    "Θ".as_bytes(),
    "Ι".as_bytes(),
    "Κ".as_bytes(),
];

const fn work_eq(lhs: Work, rhs: Work) -> bool {
    lhs as u8 == rhs as u8
}

const fn column_eq(lhs: Column, rhs: Column) -> bool {
    lhs.index() == rhs.index()
}

const fn resolve_locus_work(
    explicit_tag: Option<Work>,
    carried: Option<Work>,
    division: Option<Division>,
    endpoints: Option<BekkerEndpoints>,
) -> Result<(Option<Work>, Work), ParseError> {
    let page_work = match endpoints {
        Some((start, _)) => start.work(),
        None => None,
    };

    let mut work = explicit_tag;
    if work.is_none()
        && division.is_some()
        && let Some(prev) = carried
    {
        let compatible = match page_work {
            None => true,
            Some(pw) => work_eq(pw, prev),
        };
        if compatible {
            work = Some(prev);
        }
    }

    // An untagged bookless chapter/section requires a tag, a bookless carried
    // work, or a Bekker page belonging to a bookless work.
    if matches!(division, Some(Division::Chapter(_) | Division::Section(_)))
        && explicit_tag.is_none()
    {
        match work {
            None => match page_work {
                None => return Err(ParseError::Malformed),
                Some(pw) if pw.has_books() => return Err(ParseError::Malformed),
                Some(_) => {}
            },
            Some(w) if w.has_books() => return Err(ParseError::Malformed),
            Some(_) => {}
        }
    }

    let resolved = match work {
        Some(tagged_work) => tagged_work,
        None => match endpoints {
            Some((start, _)) => match page_work {
                Some(w) => w,
                None => return Err(ParseError::UnknownPage { page: start.page() }),
            },
            None => Work::EN,
        },
    };
    Ok((work, resolved))
}

const fn bytes_eq(lhs: &[u8], rhs: &[u8]) -> bool {
    if lhs.len() != rhs.len() {
        return false;
    }
    let mut idx = 0;
    while idx < lhs.len() {
        if lhs[idx] != rhs[idx] {
            return false;
        }
        idx += 1;
    }
    true
}

const fn strip_prefix_bytes<'a>(haystack: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    if haystack.len() < prefix.len() {
        return None;
    }
    let (head, tail) = haystack.split_at(prefix.len());
    if bytes_eq(head, prefix) {
        Some(tail)
    } else {
        None
    }
}

const fn find_byte(bytes: &[u8], target: u8) -> Option<usize> {
    let mut idx = 0;
    while idx < bytes.len() {
        if bytes[idx] == target {
            return Some(idx);
        }
        idx += 1;
    }
    None
}

const fn is_unicode_whitespace(cp: u32) -> bool {
    matches!(
        cp,
        0x0009..=0x000D
            | 0x0020
            | 0x0085
            | 0x00A0
            | 0x1680
            | 0x2000..=0x200A
            | 0x2028
            | 0x2029
            | 0x202F
            | 0x205F
            | 0x3000
    )
}

const fn decode_utf8_at(bytes: &[u8], pos: usize) -> (u32, usize) {
    let b0 = bytes[pos];
    if b0 < 0x80 {
        (b0 as u32, pos + 1)
    } else if b0 < 0xE0 {
        let cp = (((b0 & 0x1F) as u32) << 6) | ((bytes[pos + 1] & 0x3F) as u32);
        (cp, pos + 2)
    } else if b0 < 0xF0 {
        let cp = (((b0 & 0x0F) as u32) << 12)
            | (((bytes[pos + 1] & 0x3F) as u32) << 6)
            | ((bytes[pos + 2] & 0x3F) as u32);
        (cp, pos + 3)
    } else {
        let cp = (((b0 & 0x07) as u32) << 18)
            | (((bytes[pos + 1] & 0x3F) as u32) << 12)
            | (((bytes[pos + 2] & 0x3F) as u32) << 6)
            | ((bytes[pos + 3] & 0x3F) as u32);
        (cp, pos + 4)
    }
}

const fn unit_nz(n: u8) -> Option<NonZeroU8> {
    if n < 1 || n > MAX_UNIT {
        return None;
    }
    NonZeroU8::new(n)
}

const fn has_strict_spacing(input: &str) -> bool {
    let bytes = input.as_bytes();
    if bytes.is_empty() || bytes[0] == b' ' || bytes[bytes.len() - 1] == b' ' {
        return false;
    }
    let mut prev_space = false;
    let mut pos = 0;
    while pos < bytes.len() {
        let (cp, next) = decode_utf8_at(bytes, pos);
        if cp == b' ' as u32 {
            if prev_space {
                return false;
            }
            prev_space = true;
        } else if is_unicode_whitespace(cp) {
            return false;
        } else {
            prev_space = false;
        }
        pos = next;
    }
    true
}

const fn strip_work_tag(input: &[u8], style: Style) -> (Option<Work>, &[u8]) {
    let mut w = 0;
    while w < Work::ALL.len() {
        let work = Work::ALL[w];
        let tags = work.tags(style);
        let mut t = 0;
        while t < tags.len() {
            if let Some(after) = strip_prefix_bytes(input, tags[t].as_bytes())
                && let Some(rest) = strip_prefix_bytes(after, b" ")
            {
                return (Some(work), rest);
            }
            t += 1;
        }
        w += 1;
    }
    (None, input)
}

const fn strip_dash(bytes: &[u8]) -> Option<&[u8]> {
    if let Some(rest) = strip_prefix_bytes(bytes, b"-") {
        Some(rest)
    } else {
        strip_prefix_bytes(bytes, "–".as_bytes())
    }
}

const fn scan_ascii_digits(bytes: &[u8]) -> (&[u8], &[u8]) {
    let mut end = 0;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end += 1;
    }
    bytes.split_at(end)
}

const fn parse_unit(digits: &[u8]) -> Result<u8, ParseError> {
    if digits.is_empty() || digits.len() > 2 || digits[0] == b'0' {
        return Err(ParseError::Malformed);
    }
    let mut value: u8 = 0;
    let mut idx = 0;
    while idx < digits.len() {
        let b = digits[idx];
        if !b.is_ascii_digit() {
            return Err(ParseError::Malformed);
        }
        value = value * 10 + (b - b'0');
        idx += 1;
    }
    if value == 0 || value > MAX_UNIT {
        return Err(ParseError::Malformed);
    }
    Ok(value)
}

const fn parse_page(digits: &[u8]) -> Result<u16, ParseError> {
    if digits.len() < 2 || digits.len() > 4 || digits[0] == b'0' {
        return Err(ParseError::Malformed);
    }
    let mut value: u16 = 0;
    let mut idx = 0;
    while idx < digits.len() {
        let b = digits[idx];
        if !b.is_ascii_digit() {
            return Err(ParseError::Malformed);
        }
        value = value * 10 + (b - b'0') as u16;
        idx += 1;
    }
    if value < MIN_PAGE || value > MAX_PAGE {
        return Err(ParseError::Malformed);
    }
    Ok(value)
}

const fn parse_greek_book(bytes: &[u8]) -> Option<Book> {
    let mut idx: u8 = 0;
    while (idx as usize) < GREEK_BOOK_BYTES.len() {
        if bytes_eq(bytes, GREEK_BOOK_BYTES[idx as usize]) {
            return Book::new(idx + 1);
        }
        idx += 1;
    }
    None
}

const fn parse_roman_book(bytes: &[u8]) -> Option<Book> {
    let mut idx: u8 = 0;
    while (idx as usize) < ROMAN_BOOKS.len() {
        if bytes_eq(bytes, ROMAN_BOOKS[idx as usize].as_bytes()) {
            return Book::new(idx + 1);
        }
        idx += 1;
    }
    None
}

const fn parse_bekker_prefix(input: &[u8]) -> Result<(Bekker, &[u8]), ParseError> {
    let (page_bytes, after_page) = scan_ascii_digits(input);
    let page = match parse_page(page_bytes) {
        Ok(p) => p,
        Err(err) => return Err(err),
    };
    let Some((&col_byte, after_col)) = after_page.split_first() else {
        return Err(ParseError::Malformed);
    };
    let Some(column) = Column::from_byte(col_byte) else {
        return Err(ParseError::Malformed);
    };
    let (line_bytes, rest) = scan_ascii_digits(after_col);
    let line = if line_bytes.is_empty() {
        None
    } else {
        match parse_unit(line_bytes) {
            Ok(l) => Some(l),
            Err(err) => return Err(err),
        }
    };
    match Bekker::new(page, column, line) {
        Some(bekker) => Ok((bekker, rest)),
        None => Err(ParseError::Malformed),
    }
}

const fn parse_bekker_range_tail(start: Bekker, tail: &[u8]) -> Result<Bekker, ParseError> {
    let (digits, after_digits) = scan_ascii_digits(tail);
    if digits.is_empty() {
        // Must be `<c2><l2>?`, with `c2 != c1`.
        let Some((&col_byte, line_tail)) = after_digits.split_first() else {
            return Err(ParseError::Malformed);
        };
        let Some(column) = Column::from_byte(col_byte) else {
            return Err(ParseError::Malformed);
        };
        if column_eq(column, start.column()) {
            return Err(ParseError::Malformed);
        }
        let (line_bytes, rem) = scan_ascii_digits(line_tail);
        if !rem.is_empty() {
            return Err(ParseError::Malformed);
        }
        let line = if line_bytes.is_empty() {
            None
        } else {
            match parse_unit(line_bytes) {
                Ok(l) => Some(l),
                Err(err) => return Err(err),
            }
        };
        if start.line().is_some() != line.is_some() {
            return Err(ParseError::Malformed);
        }
        return match Bekker::new(start.page(), column, line) {
            Some(bekker) => Ok(bekker),
            None => Err(ParseError::Malformed),
        };
    }

    if after_digits.is_empty() {
        // Pure line endpoint `<l2>` on the same page and column.
        if start.line().is_none() {
            return Err(ParseError::Malformed);
        }
        let line = match parse_unit(digits) {
            Ok(l) => l,
            Err(err) => return Err(err),
        };
        return match Bekker::new(start.page(), start.column(), Some(line)) {
            Some(bekker) => Ok(bekker),
            None => Err(ParseError::Malformed),
        };
    }

    // Must be `<p2><c2><l2>?`.
    let page = match parse_page(digits) {
        Ok(p) => p,
        Err(err) => return Err(err),
    };
    let Some((&col_byte, line_tail)) = after_digits.split_first() else {
        return Err(ParseError::Malformed);
    };
    let Some(column) = Column::from_byte(col_byte) else {
        return Err(ParseError::Malformed);
    };
    if page == start.page() && column_eq(column, start.column()) {
        return Err(ParseError::Malformed);
    }
    let (line_bytes, rem) = scan_ascii_digits(line_tail);
    if !rem.is_empty() {
        return Err(ParseError::Malformed);
    }
    let line = if line_bytes.is_empty() {
        None
    } else {
        match parse_unit(line_bytes) {
            Ok(l) => Some(l),
            Err(err) => return Err(err),
        }
    };
    if start.line().is_some() != line.is_some() {
        return Err(ParseError::Malformed);
    }
    match Bekker::new(page, column, line) {
        Some(bekker) => Ok(bekker),
        None => Err(ParseError::Malformed),
    }
}

type BekkerEndpoints = (Bekker, Option<Bekker>);

const fn parse_bekker_endpoints(input: &[u8]) -> Result<BekkerEndpoints, ParseError> {
    let (start, rest) = match parse_bekker_prefix(input) {
        Ok(parsed) => parsed,
        Err(err) => return Err(err),
    };
    if rest.is_empty() {
        return Ok((start, None));
    }
    let Some(tail) = strip_dash(rest) else {
        return Err(ParseError::Malformed);
    };
    if tail.is_empty() {
        return Err(ParseError::Malformed);
    }
    let end = match parse_bekker_range_tail(start, tail) {
        Ok(end) => end,
        Err(err) => return Err(err),
    };
    Ok((start, Some(end)))
}

const fn starts_like_bekker(bytes: &[u8]) -> bool {
    let (digits, after) = scan_ascii_digits(bytes);
    !digits.is_empty() && matches!(after.first(), Some(b'a' | b'b'))
}

const fn parse_division_and_endpoints(
    rest: &[u8],
    style: Style,
) -> Result<(Option<Division>, Option<BekkerEndpoints>), ParseError> {
    if starts_like_bekker(rest) {
        return match parse_bekker_endpoints(rest) {
            Ok(endpoints) => Ok((None, Some(endpoints))),
            Err(err) => Err(err),
        };
    }

    let (division, after_div) = if matches!(rest.first(), Some(b) if b.is_ascii_digit()) {
        match parse_bookless_division(rest) {
            Ok(parsed) => parsed,
            Err(err) => return Err(err),
        }
    } else {
        match parse_booked_division(rest, style) {
            Ok(parsed) => parsed,
            Err(err) => return Err(err),
        }
    };

    if after_div.is_empty() {
        return Ok((Some(division), None));
    }

    let bekker_bytes = if let Some(after) = strip_prefix_bytes(after_div, b", ") {
        after
    } else if let Some(after) = strip_prefix_bytes(after_div, b" ") {
        after
    } else {
        return Err(ParseError::Malformed);
    };
    if bekker_bytes.is_empty() {
        return Err(ParseError::Malformed);
    }
    let endpoints = match parse_bekker_endpoints(bekker_bytes) {
        Ok(endpoints) => endpoints,
        Err(err) => return Err(err),
    };
    Ok((Some(division), Some(endpoints)))
}

const fn parse_booked_division(input: &[u8], style: Style) -> Result<(Division, &[u8]), ParseError> {
    let Some(dot) = find_byte(input, b'.') else {
        return Err(ParseError::Malformed);
    };
    let (book_tok, from_dot) = input.split_at(dot);
    let book = if let Some(b) = parse_greek_book(book_tok) {
        b
    } else {
        match style {
            Style::Greek => return Err(ParseError::Malformed),
            Style::Latin => match parse_roman_book(book_tok) {
                Some(b) => b,
                None => return Err(ParseError::Malformed),
            },
        }
    };
    let (_, after_dot) = from_dot.split_at(1);
    let (ch_bytes, after_ch) = scan_ascii_digits(after_dot);
    let chapter = match parse_unit(ch_bytes) {
        Ok(c) => c,
        Err(err) => return Err(err),
    };
    if let Some(after_dash) = strip_dash(after_ch) {
        let (through_bytes, rem) = scan_ascii_digits(after_dash);
        let through = match parse_unit(through_bytes) {
            Ok(t) => t,
            Err(err) => return Err(err),
        };
        // Reject trailing column letter or extra dot component after a chapter range.
        if matches!(rem.first(), Some(b'.' | b'a' | b'b')) {
            return Err(ParseError::Malformed);
        }
        return match BookChapter::range(book, chapter, through) {
            Some(bc) => Ok((Division::BookChapter(bc), rem)),
            None => Err(ParseError::Malformed),
        };
    }
    if matches!(after_ch.first(), Some(b'.')) {
        return Err(ParseError::Malformed);
    }
    match BookChapter::new(book, chapter) {
        Some(bc) => Ok((Division::BookChapter(bc), after_ch)),
        None => Err(ParseError::Malformed),
    }
}

const fn parse_bookless_division(input: &[u8]) -> Result<(Division, &[u8]), ParseError> {
    let (ch_bytes, after_ch) = scan_ascii_digits(input);
    let chapter = match parse_unit(ch_bytes) {
        Ok(c) => c,
        Err(err) => return Err(err),
    };
    if let Some(after_dot) = strip_prefix_bytes(after_ch, b".") {
        let (sec_bytes, after_sec) = scan_ascii_digits(after_dot);
        let section = match parse_unit(sec_bytes) {
            Ok(s) => s,
            Err(err) => return Err(err),
        };
        if let Some(after_dash) = strip_dash(after_sec) {
            let (last_bytes, rem) = scan_ascii_digits(after_dash);
            let last_section = match parse_unit(last_bytes) {
                Ok(l) => l,
                Err(err) => return Err(err),
            };
            if matches!(rem.first(), Some(b'.' | b'a' | b'b')) {
                return Err(ParseError::Malformed);
            }
            return match Section::range(chapter, section, last_section) {
                Some(sec) => Ok((Division::Section(sec), rem)),
                None => Err(ParseError::Malformed),
            };
        }
        if matches!(after_sec.first(), Some(b'.')) {
            return Err(ParseError::Malformed);
        }
        return match Section::new(chapter, section) {
            Some(sec) => Ok((Division::Section(sec), after_sec)),
            None => Err(ParseError::Malformed),
        };
    }
    if let Some(after_dash) = strip_dash(after_ch) {
        let (through_bytes, rem) = scan_ascii_digits(after_dash);
        let through = match parse_unit(through_bytes) {
            Ok(t) => t,
            Err(err) => return Err(err),
        };
        if matches!(rem.first(), Some(b'.' | b'a' | b'b')) {
            return Err(ParseError::Malformed);
        }
        return match Chapter::range(chapter, through) {
            Some(ch) => Ok((Division::Chapter(ch), rem)),
            None => Err(ParseError::Malformed),
        };
    }
    match Chapter::new(chapter) {
        Some(ch) => Ok((Division::Chapter(ch), after_ch)),
        None => Err(ParseError::Malformed),
    }
}

#[cfg(test)]
#[path = "bekker/tests.rs"]
mod tests;
