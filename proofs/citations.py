#!/usr/bin/env python3
"""Check every Aristotle citation in the tree against the cached printed text.

A claim is a Greek «quote» followed by a parenthesised locator; its quote must
begin within the cited lines. A reference is a locator alone; only its
existence is checked. The cache under docs/citations is the only source: the
gate never touches the network, and `--refresh` alone refetches it.
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter
from dataclasses import dataclass, field
import datetime
import difflib
import enum
import hashlib
import html
import json
from pathlib import Path
import re
import subprocess
import sys
import unicodedata
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / "docs" / "citations"
MANIFEST = CACHE / "manifest.json"
SCHEMA = 1
LICENCE = "CC BY-SA 4.0 (Perseus Digital Library / First1KGreek TEI header)"
SCAIFE = "https://scaife.perseus.org/library/passage/{urn}:{ref}/json/"
# Glob pathspecs: `*` stays within one directory and `**/` matches zero or more.
SOURCES = tuple(f":(glob){pattern}" for pattern in (
    "crates/*/src/**/*.rs", "crates/*/tests/**/*.rs", "proofs/Ethos/**/*.lean", "**/*.adoc"))
WIDEN = 4  # lines of tolerance on each side of a cited range
COLUMN = 100  # line slots per Bekker column in the absolute line order


class CacheError(ValueError):
    """The committed cache is missing, altered, or malformed."""


# Model ----------------------------------------------------------------------


class Markers(enum.Enum):
    LINES = "lines"  # Bekker page and 5-line milestones
    CHAPTERS = "chapters"  # chapter text only
    SECTIONS = "sections"  # chapter.section, no Bekker


class Kind(enum.Enum):
    TEXT = "text"  # default: the text says this
    ONOMA = "ὄνομα"  # the lemma is Aristotle's
    TAXIS = "τάξις"  # the structure follows the text
    PAREKBASIS = "παρέκβασις"  # a deliberate departure, an honest limit
    REFERENCE = "reference"  # a locator without a quote


KINDS = {kind.value: kind for kind in (Kind.ONOMA, Kind.TAXIS, Kind.PAREKBASIS)}


class Status(enum.Enum):
    LINES = "verified"  # locator and quote checked to the line
    CHAPTER = "chapter"  # checked to the chapter only (no line markers)
    UNCHECKED = "unchecked"  # work not cached, or page in no known work
    FAIL = "fail"


class Reason(enum.Enum):
    UNKNOWN_PAGE = "page not in the work"
    UNKNOWN_LINE = "line not on the page"
    UNKNOWN_CHAPTER = "chapter not in the work"
    UNKNOWN_SECTION = "section not in the chapter"
    BAD_RANGE = "range ends before it begins"
    CHAPTER_MISMATCH = "chapter neither equal nor adjacent to the one holding the line"
    TAG_CONTRADICTS_PAGE = "work tag contradicts the Bekker page"
    QUOTE_ABSENT = "quote not in the text"
    QUOTE_ELSEWHERE = "quote not within the cited lines"
    KIND_WITHOUT_QUOTE = "kind tag on a locator with no quote"
    CHAPTER_FORM = "chapter form does not fit the work (book.chapter, or an Arabic chapter for a bookless work)"
    MALFORMED = "malformed locator component"


@dataclass(frozen=True)
class Work:
    key: str
    urn: str | None
    markers: Markers | None  # None: not cached
    pages: tuple[int, int] | None
    books: bool
    rust_tags: tuple[str, ...]
    doc_tags: tuple[str, ...]
    refs: tuple[str, ...] = ()  # Scaife passages fetched by --refresh
    edition: str = ""

    @property
    def cached(self) -> bool:
        return self.markers is not None


def _books(count: int) -> tuple[str, ...]:
    return tuple(str(n) for n in range(1, count + 1))


EN = Work("EN", "urn:cts:greekLit:tlg0086.tlg010.perseus-grc2", Markers.LINES, (1094, 1181), True,
          (), ("EN", "NE", "_Nicomachean Ethics_", "_Ethics_"), _books(10), "Bywater, Oxford 1894")
POL = Work("Pol.", "urn:cts:greekLit:tlg0086.tlg035.perseus-grc2", Markers.LINES, (1252, 1342), True,
           ("Πολ.",), ("Pol.", "_Politics_", "_Pol._"), _books(8), "Ross, Oxford 1957")
RHET = Work("Rhet.", "urn:cts:greekLit:tlg0086.tlg038.perseus-grc2", Markers.LINES, (1354, 1420), True,
            ("Ῥητ.",), ("Rhet.", "_Rhetoric_"), _books(3), "Ross, Oxford 1959")
TOP = Work("Top.", "urn:cts:greekLit:tlg0086.tlg044.1st1K-grc1", Markers.CHAPTERS, (100, 164), True,
           ("Τοπ.",), ("Top.", "_Topics_"), _books(8), "Bekker, Oxford 1837")
POET = Work("Poet.", "urn:cts:greekLit:tlg0086.tlg034.perseus-grc2", Markers.LINES, (1447, 1462), False,
            ("Ποιητ.",), ("Poet.", "_Poetics_"), ("1-26",), "Kassel, Oxford 1965")
ATHPOL = Work("Ath. Pol.", "urn:cts:greekLit:tlg0086.tlg003.perseus-grc2", Markers.SECTIONS, None, False,
              ("Ἀθ. Πολ.",), ("Ath. Pol.", "_Athenaion Politeia_"), ("1-69",), "Kenyon, Oxford 1920")
PHYS = Work("Phys.", None, None, (184, 267), True, ("Φυσ.",), ("Phys.", "_Physics_"))
# Works and authors cited by tag but not cached: their locators are unchecked.
OTHER = Work("other", None, None, None, False,
             ("Πλάτ.", "Θεαίτ.", "Κρατ.", "Μετ.", "Ἠθ. Εὐδ.", "Κατ.", "Περὶ ἑρμ.", "Ἱστ. ζῴων"),
             ("EE", "MM", "Met.", "Metaph.", "Cat.", "De Int.", "Int.", "De An.", "HA", "PA", "GA", "An. Post.",
              "An. Pr.", "APr.", "APo.", "Soph. El.", "Pl.", "Plato", "Rep.", "Theaet.", "_Theaet._", "Crat.",
              "Gorg.", "Thuc.", "Ar. Ach.", "_De Anima_", "_Metaphysics_", "_Eudemian Ethics_",
              "_Categories_", "_De Interpretatione_", "_Prior Analytics_", "_Posterior Analytics_"))
WORKS = (EN, POL, RHET, TOP, POET, ATHPOL, PHYS, OTHER)
CACHED = tuple(work for work in WORKS if work.cached)
DIRECTORY = {EN: "EN", POL: "Pol", RHET: "Rhet", TOP: "Top", POET: "Poet", ATHPOL: "AthPol"}


@dataclass(frozen=True, order=True)
class Locus:
    """A Bekker locus: page, column, line (line 0 when only the page is cited)."""

    page: int
    column: str
    line: int

    def __post_init__(self) -> None:
        if self.page < 1 or self.column not in ("a", "b") or not 0 <= self.line < COLUMN:
            raise ValueError(f"invalid Bekker locus {self.page}{self.column}{self.line}")

    def absolute(self, first: int) -> int:
        return ((self.page - first) * 2 + (self.column == "b")) * COLUMN + self.line

    def __str__(self) -> str:
        return f"{self.page}{self.column}{self.line or ''}"


Chapter = tuple[int, ...]  # (book, chapter), or (chapter,) for works without books


@dataclass(frozen=True)
class Locator:
    work: Work
    tagged: bool
    chapter: Chapter | None
    section: int | None
    start: Locus | None
    end: Locus | None
    text: str
    through: Chapter | None = None  # last chapter of a chapter range (Β.1-4)
    last_section: int | None = None  # last section of a section range (42.2-3)

    def __post_init__(self) -> None:
        if self.chapter is None and self.start is None and self.work.cached:
            raise ValueError(f"locator {self.text!r} names neither chapter nor page")
        if self.end is not None and self.start is None:
            raise ValueError(f"locator {self.text!r} has a range end without a start")
        if self.through is not None and (self.chapter is None or self.through <= self.chapter):
            raise ValueError(f"locator {self.text!r} has a chapter range that does not ascend")
        if self.last_section is not None and (self.section is None or self.last_section <= self.section):
            raise ValueError(f"locator {self.text!r} has a section range that does not ascend")

    def describe(self) -> str:
        if self.chapter is None and self.start is None:
            return f"{self.work.key} {self.text}"
        parts = [self.work.key]
        if self.chapter:
            parts.append(".".join(map(str, self.chapter)) + (f".{self.section}" if self.section else "")
                         + (f"-{self.last_section}" if self.last_section else "")
                         + (f"-{self.through[-1]}" if self.through else ""))
        if self.start:
            parts.append(str(self.start) + (f"-{self.end}" if self.end else ""))
        return " ".join(parts)


@dataclass(frozen=True)
class Citation:
    path: str
    line: int
    locator: Locator
    kind: Kind
    quote: str | None = None
    fragments: tuple[str, ...] = field(default=(), compare=False)
    # Further locators in the claim's parenthesis; the quote may begin within any of them.
    also: tuple[Locator, ...] = ()

    def __post_init__(self) -> None:
        if (self.quote is None) != (self.kind is Kind.REFERENCE):
            raise ValueError(f"{self.path}:{self.line}: a claim needs a quote and a reference has none")
        if self.quote is not None and not self.fragments:
            raise ValueError(f"{self.path}:{self.line}: quote {self.quote!r} is empty once normalized")


@dataclass(frozen=True)
class Failure:
    citation: Citation
    reason: Reason
    nearest: str | None = None

    def __str__(self) -> str:
        cited = self.citation
        quote = f" «{_clip(cited.quote)}»" if cited.quote else ""
        near = f" (nearest: {self.nearest})" if self.nearest else ""
        return f"{cited.path}:{cited.line}: {cited.locator.describe()}{quote}: {self.reason.value}{near}"


def _clip(text: str, width: int = 60) -> str:
    return text if len(text) <= width else text[:width].rstrip() + "…"


# Normalization ----------------------------------------------------------------

ELISION = dict.fromkeys(map(ord, "'\u2019\u02bc\u1fbd\u1fbf"), " ")  # ', ’, ʼ, koronis, psili
_DROP: dict[int, str] = {}


def normalize(text: str) -> str:
    """The one comparison form, applied to quote and cache alike.

    NFC; elision and koronis marks become word breaks; grave folds to acute;
    casefold; punctuation, symbols and editorial signs become word breaks;
    whitespace collapses.
    """
    text = unicodedata.normalize("NFD", unicodedata.normalize("NFC", text).translate(ELISION))
    text = unicodedata.normalize("NFC", text.replace("\u0300", "\u0301")).casefold()
    for character in {character for character in set(text) if ord(character) not in _DROP}:
        _DROP[ord(character)] = " " if unicodedata.category(character)[0] in "PSZC" else character
    return " ".join(text.translate(_DROP).split())


def fragments(quote: str) -> tuple[str, ...]:
    """`…` alone may stand for omitted text; every fragment is kept in order."""
    return tuple(part for part in (normalize(piece) for piece in quote.split("…")) if part)


# Cache ------------------------------------------------------------------------


@dataclass(frozen=True)
class Row:
    chapter: Chapter
    key: str  # Bekker locus, section number, or "-" for a paragraph
    text: str


def chapter_id(reference: str) -> Chapter:
    if not re.fullmatch(r"\d{1,3}(\.\d{1,3})?", reference):
        raise CacheError(f"malformed chapter reference {reference!r}")
    return tuple(int(part) for part in reference.split("."))


def chapter_name(chapter: Chapter) -> str:
    return ".".join(map(str, chapter))


LOCUS_KEY = re.compile(r"(\d{2,4})([ab])(\d{1,2})")


def render_rows(rows: list[Row]) -> bytes:
    return "".join(f"{row.key}\t{row.text}\n" for row in rows).encode()


def load_manifest(cache: Path = CACHE) -> dict:
    path = cache / MANIFEST.name
    try:
        manifest = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise CacheError(f"{path}: {error}") from error
    if manifest.get("schema") != SCHEMA:
        raise CacheError(f"{path}: schema is not {SCHEMA}")
    return manifest


def load_rows(work: Work, manifest: dict, cache: Path = CACHE) -> list[Row]:
    """Rows of one work in reading order, each file checked against its digest."""
    entry = manifest["works"].get(work.key)
    if entry is None or entry.get("urn") != work.urn:
        raise CacheError(f"manifest lacks {work.key} at {work.urn}")
    directory = cache / DIRECTORY[work]
    listed = set(entry["chapters"])
    present = {path.stem for path in directory.glob("*.tsv")}
    if listed != present:
        raise CacheError(f"{work.key}: cache files {sorted(present ^ listed)} disagree with the manifest")
    rows: list[Row] = []
    for name in sorted(listed, key=chapter_id):
        path = directory / f"{name}.tsv"
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != entry["chapters"][name]:
            raise CacheError(f"{path}: digest differs from the manifest")
        chapter = chapter_id(name)
        for number, line in enumerate(data.decode("utf-8").splitlines(), 1):
            key, tab, text = line.partition("\t")
            valid = {Markers.LINES: LOCUS_KEY.fullmatch(key), Markers.SECTIONS: key.isdigit(),
                     Markers.CHAPTERS: key == "-"}[work.markers]
            if not tab or not text or not valid:
                raise CacheError(f"{path}:{number}: malformed row")
            rows.append(Row(chapter, key, text))
    return rows


@dataclass
class Text:
    """A work's normalized text with a map from offset to row."""

    work: Work
    rows: list[Row]
    body: str = ""
    offsets: list[int] = field(default_factory=list)
    first_page: int = 0
    absolute: list[int] = field(default_factory=list)  # per row, LINES works only
    blocks: list[int] = field(default_factory=list)  # distinct absolute starts, ascending
    columns: dict[int, list[int]] = field(default_factory=dict)  # column -> block starts
    chapters: dict[Chapter, tuple[int, int]] = field(default_factory=dict)  # row span
    sections: dict[Chapter, set[int]] = field(default_factory=dict)

    def __post_init__(self) -> None:
        parts = []
        cursor = 1
        for row in self.rows:
            self.offsets.append(cursor)
            piece = normalize(row.text)
            parts.append(piece)
            cursor += len(piece) + 1
        self.body = " " + " ".join(parts) + " "
        for index, row in enumerate(self.rows):
            low, _ = self.chapters.get(row.chapter, (index, index))
            self.chapters[row.chapter] = (low, index + 1)
            if self.work.markers is Markers.SECTIONS:
                self.sections.setdefault(row.chapter, set()).add(int(row.key))
        if self.work.markers is Markers.LINES:
            self.first_page = self.work.pages[0]
            for row in self.rows:
                page, column, line = LOCUS_KEY.fullmatch(row.key).groups()
                value = Locus(int(page), column, int(line)).absolute(self.first_page)
                if self.absolute and value < self.absolute[-1]:
                    raise CacheError(f"{self.work.key} {chapter_name(row.chapter)}: locus {row.key} out of order")
                self.absolute.append(value)
            self.blocks = sorted(set(self.absolute))
            for value in self.blocks:
                self.columns.setdefault(value // COLUMN, []).append(value % COLUMN)

    def row_at(self, offset: int) -> int:
        return bisect.bisect_right(self.offsets, offset) - 1

    def find(self, fragment: str, start: int = 0, stop: int | None = None):
        """Offsets in [start, stop] where a word-bounded normalized fragment begins."""
        needle = f" {fragment} "
        stop = len(self.body) if stop is None else stop
        position = self.body.find(needle, max(start - 1, 0), stop - 1 + len(needle))
        while position >= 0:
            yield position + 1
            position = self.body.find(needle, position + 1, stop - 1 + len(needle))

    def span(self, low_row: int, high_row: int) -> tuple[int, int]:
        end = self.offsets[high_row] if high_row < len(self.offsets) else len(self.body)
        return self.offsets[low_row], end

    def block_end(self, value: int) -> int:
        """Last line slot a block covers: the next block in its column, else five lines."""
        starts = self.columns[value // COLUMN]
        index = starts.index(value % COLUMN)
        if index + 1 < len(starts):
            return value + starts[index + 1] - starts[index] - 1
        return value + 4

    def block_of(self, value: int) -> int | None:
        index = bisect.bisect_right(self.blocks, value) - 1
        if index < 0:
            return None
        start = self.blocks[index]
        return start if value <= self.block_end(start) else None

    def locus_exists(self, locus: Locus) -> Reason | None:
        value = locus.absolute(self.first_page)
        if value // COLUMN not in self.columns:
            return Reason.UNKNOWN_PAGE
        if locus.line and self.block_of(value) is None:
            return Reason.UNKNOWN_LINE
        return None

    def window(self, start: Locus, end: Locus) -> tuple[int, int]:
        """First and last block start of every block within four lines of the cited span; the
        widening spills across a column break by the lines it lacks."""
        first, last = start.absolute(self.first_page), end.absolute(self.first_page)
        low = first - WIDEN if start.line else first
        high = last + WIDEN if end.line else last + COLUMN - 1
        columns = sorted(self.columns)
        column = first // COLUMN
        opening = self.columns[column][0]
        if start.line and start.line - WIDEN < opening and columns.index(column) > 0:
            previous = columns[columns.index(column) - 1]
            tail = self.block_end(previous * COLUMN + self.columns[previous][-1])
            low = tail - (opening - (start.line - WIDEN)) + 1
        column = last // COLUMN
        tail = self.block_end(column * COLUMN + self.columns[column][-1]) % COLUMN
        if end.line and end.line + WIDEN > tail and columns.index(column) + 1 < len(columns):
            following = columns[columns.index(column) + 1]
            high = following * COLUMN + self.columns[following][0] + (end.line + WIDEN - tail) - 1
        index = bisect.bisect_left(self.blocks, low)
        while index > 0 and self.block_end(self.blocks[index - 1]) >= low:
            index -= 1
        return self.blocks[index], self.blocks[bisect.bisect_right(self.blocks, high) - 1]

    def chapters_at(self, value: int) -> set[Chapter]:
        low = bisect.bisect_left(self.absolute, value)
        high = bisect.bisect_right(self.absolute, value)
        return {self.rows[index].chapter for index in range(low, high)}

    def chapters_on_column(self, value: int) -> set[Chapter]:
        """Chapters with a row on the column (page and a/b) that holds `value`."""
        low = bisect.bisect_left(self.absolute, value - value % COLUMN)
        high = bisect.bisect_left(self.absolute, value - value % COLUMN + COLUMN)
        return {self.rows[index].chapter for index in range(low, high)}

    def where(self, offset: int) -> str:
        """Chapter, locus and the printed words from an offset of the normalized body."""
        index = self.row_at(offset)
        row = self.rows[index]
        skip = len(self.body[self.offsets[index]:offset].split())
        words = row.text.split()
        seen = 0
        for position, word in enumerate(words):
            if seen >= skip:
                words = words[position:]
                break
            seen += len(normalize(word).split())
        location = chapter_name(row.chapter) + ("" if row.key == "-" else f" {row.key}")
        return f"{location} «{_clip(' '.join(words), 50)}»"


def load_texts(cache: Path = CACHE) -> dict[Work, Text]:
    manifest = load_manifest(cache)
    return {work: Text(work, load_rows(work, manifest, cache)) for work in CACHED}


# Scanning -----------------------------------------------------------------------


class Style(enum.Enum):
    GREEK = "greek"  # Rust and Lean: Greek book letters and tags
    LATIN = "latin"  # docs: Roman numerals and Latin tags


@dataclass(frozen=True)
class Paragraph:
    path: str
    style: Style
    text: str
    starts: tuple[tuple[int, int], ...]  # (offset in text, source line)

    def line_at(self, offset: int) -> int:
        index = bisect.bisect_right([start for start, _ in self.starts], offset) - 1
        return self.starts[index][1]


def _paragraphs(path: str, style: Style, lines: list[tuple[int, str, str | None]]):
    """Join consecutive (line, text, group) items of one group; blank text or a group change breaks."""
    buffer: list[str] = []
    starts: list[tuple[int, int]] = []
    group = None
    length = 0
    for number, text, kind in [*lines, (0, "", None)]:
        text = text.strip()
        if buffer and (kind != group or not text):
            yield Paragraph(path, style, " ".join(buffer), tuple(starts))
            buffer, starts, length = [], [], 0
        if text and kind is not None:
            starts.append((length, number))
            buffer.append(text)
            length += len(text) + 1
            group = kind


RUST_LEXEME = re.compile(r"""//[/!]?|/\*|b?r(#*)"|b?"|b?'(?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\\n])'|'[^\W\d]\w*""")


def rust_comments(source: str) -> list[tuple[int, str, str | None]]:
    """Text of `//`, `///`, `//!` and `/* … */` comments per line, grouped by marker.

    One pass over the whole file: strings, raw strings and char literals are consumed through
    their terminators (across lines), block comments nest, and a comment after code counts.
    """
    source = source.replace("\r\n", "\n")
    breaks = [index for index, character in enumerate(source) if character == "\n"]
    texts: dict[int, list[str]] = {}
    kinds: dict[int, str] = {}

    def add(start: int, end: int, kind: str) -> None:
        line = bisect.bisect_right(breaks, start - 1) + 1
        for offset, part in enumerate(source[start:end].split("\n")):
            texts.setdefault(line + offset, []).append(part)
            kinds.setdefault(line + offset, kind)

    position = 0
    while match := RUST_LEXEME.search(source, position):
        lexeme = match.group(0)
        if lexeme.startswith("//"):
            end = source.find("\n", match.end())
            end = len(source) if end < 0 else end
            add(match.end(), end, lexeme)
            position = end
        elif lexeme == "/*":
            depth, cursor = 1, match.end()
            while depth and cursor < len(source):
                if source.startswith("/*", cursor):
                    depth, cursor = depth + 1, cursor + 2
                elif source.startswith("*/", cursor):
                    depth, cursor = depth - 1, cursor + 2
                else:
                    cursor += 1
            add(match.end(), cursor - 2 if not depth else cursor, "/*")
            position = cursor
        elif match.group(1) is not None:  # raw string: r#"…"#
            close = source.find('"' + match.group(1), match.end())
            position = len(source) if close < 0 else close + 1 + len(match.group(1))
        elif lexeme.endswith('"'):
            cursor = match.end()
            while cursor < len(source) and source[cursor] != '"':
                cursor += 2 if source[cursor] == "\\" else 1
            position = cursor + 1
        else:  # a char literal or a lifetime
            position = match.end()
    items = []
    for number in range(1, len(breaks) + 2):
        joined = " ".join(part.strip() for part in texts.get(number, [])).strip()
        if kinds.get(number) == "/*":
            joined = joined.lstrip("*!").strip()
        items.append((number, joined, kinds.get(number) if joined else None))
    return items


LEAN_LEXEME = re.compile(r"""--|/-|"|«[^»\n]*»|'(?:\\.|[^'\\\n])'""")


def lean_comments(source: str) -> list[tuple[int, str, str | None]]:
    """Text of `--` and `/- … -/` comments per line, by one pass over the whole file: strings
    are consumed across lines, block comments nest, quoted names and chars are skipped."""
    source = source.replace("\r\n", "\n")
    breaks = [index for index, character in enumerate(source) if character == "\n"]
    texts: dict[int, list[str]] = {}

    def add(start: int, end: int) -> None:
        line = bisect.bisect_right(breaks, start - 1) + 1
        for offset, part in enumerate(source[start:end].split("\n")):
            texts.setdefault(line + offset, []).append(part)

    position = 0
    while match := LEAN_LEXEME.search(source, position):
        lexeme = match.group(0)
        if lexeme == "--":
            end = source.find("\n", match.end())
            end = len(source) if end < 0 else end
            add(match.end(), end)
            position = end
        elif lexeme == "/-":
            depth, cursor = 1, match.end()
            while depth and cursor < len(source):
                if source.startswith("/-", cursor):
                    depth, cursor = depth + 1, cursor + 2
                elif source.startswith("-/", cursor):
                    depth, cursor = depth - 1, cursor + 2
                else:
                    cursor += 1
            add(match.end(), cursor - 2 if not depth else cursor)
            position = cursor
        elif lexeme == '"':
            cursor = match.end()
            while cursor < len(source) and source[cursor] != '"':
                cursor += 2 if source[cursor] == "\\" else 1
            position = cursor + 1
        else:  # a quoted name or a char literal
            position = match.end()
    items = []
    for number in range(1, len(breaks) + 2):
        joined = " ".join(part.strip() for part in texts.get(number, [])).strip().lstrip("-!").strip()
        items.append((number, joined, "comment" if joined else None))
    return items


def doc_lines(source: str) -> list[tuple[int, str, str | None]]:
    return [(number, line, "text") for number, line in enumerate(source.splitlines(), 1)]


def source_files(root: Path = ROOT) -> list[str]:
    listed = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files", "-z", "--", *SOURCES],
                            cwd=root, check=True, capture_output=True).stdout.decode()
    return sorted(path for path in listed.split("\0") if path)


def paragraphs(path: str, source: str):
    if path.endswith(".rs"):
        return _paragraphs(path, Style.GREEK, rust_comments(source))
    if path.endswith(".lean"):
        return _paragraphs(path, Style.GREEK, lean_comments(source))
    return _paragraphs(path, Style.LATIN, doc_lines(source))


# Parsing ------------------------------------------------------------------------

GREEK_BOOKS = "ΑΒΓΔΕΖΗΘΙΚ"
ROMAN = {"I": 1, "II": 2, "III": 3, "IV": 4, "V": 5, "VI": 6, "VII": 7, "VIII": 8, "IX": 9, "X": 10}
# Line and chapter digits are taken greedily and judged afterwards, so a malformed
# component fails instead of shrinking to a weaker partial locator.
BEKKER = (r"(?P<p1>\d{2,4})(?P<c1>[ab])(?P<l1>\d+)?"
          r"(?:\s*[-–]\s*(?=\d|[ab])(?:(?P<p2>\d{2,4})?(?P<c2>[ab]))?(?P<l2>\d+)?)?")


def _tag_pattern(style: Style) -> str:
    tags = [(tag, work) for work in WORKS for tag in (work.rust_tags if style is Style.GREEK else work.doc_tags)]
    tags.sort(key=lambda item: -len(item[0]))
    return "|".join(re.escape(tag).replace(r"\ ", r"\s*") for tag, _ in tags)


def _tag_work(style: Style, text: str) -> Work:
    flat = re.sub(r"\s+", "", text)
    for work in WORKS:
        tags = work.rust_tags if style is Style.GREEK else work.doc_tags
        if flat in (tag.replace(" ", "") for tag in tags):
            return work
    raise ValueError(f"unknown work tag {text!r}")


def locator_pattern(style: Style) -> re.Pattern:
    book = (f"(?P<book>[{GREEK_BOOKS}])" if style is Style.GREEK
            else rf"(?P<book>VIII|VII|VI|IV|IX|III|II|X|V|I|[{GREEK_BOOKS}])")  # docs also quote rustdoc
    chapter = (rf"{book}\.(?P<chapter>\d+)(?:\s*[-–]\s*(?P<through>\d+)(?![ab\d]))?(?P<extra>(?:\.\d+)+)?"
               r"|(?P<number>\d{1,2})(?:\.(?P<section>\d{1,2}))?(?:\s*[-–]\s*(?P<upto>\d+)(?![ab\d]))?"
               r"(?![\w.]|\.\d)")
    letters = GREEK_BOOKS if style is Style.GREEK else "IVX" + GREEK_BOOKS
    return re.compile(rf"(?<![\w.])(?=_|\d|[{letters}]{{1,4}}\.\d|(?:{_tag_pattern(style)}))"
                      rf"(?:(?P<tag>{_tag_pattern(style)}),?\s*)?"
                      rf"(?:(?P<cited>{chapter})(?:,?\s+(?=\d{{2,4}}[ab]))?)?"
                      rf"(?P<bekker>{BEKKER})?(?P<dangling>\s*[-–](?=\s*[\d),;]|\s*$))?(?!\w|\s*[-–]\s*\d)")


_PATTERNS = {style: locator_pattern(style) for style in Style}
LIST_SEPARATOR = re.compile(r"\s*(?:[,;\u00b7\u0387]\s*)?(?:(?:and|καὶ)\s+)?")


def _locus(page: str, column: str, line: str | None) -> Locus:
    return Locus(int(page), column, int(line) if line else 0)


def resolve_page(page: int) -> Work | None:
    for work in WORKS:
        if work.pages and work.pages[0] <= page <= work.pages[1]:
            return work
    return None


def _bookless_page(groups: dict) -> bool:
    work = resolve_page(int(groups["p1"])) if groups["bekker"] else None
    return work is not None and not work.books


@dataclass(frozen=True)
class Parsed:
    locator: Locator
    start: int
    end: int
    page_work: Work | None  # the work the Bekker page belongs to, if any
    defect: Reason | None = None  # malformed, or a chapter form this cached work cannot have


def _locator(groups: dict, style: Style, work: Work | None, text: str) -> tuple[Locator, Work | None, Reason | None]:
    """The locator a match names, its page's work, and a defect that fails it outright.

    Untagged, the work is the Bekker page's (EN without a page).
    """
    start = end = None
    hint = work or (resolve_page(int(groups["p1"])) if groups["bekker"] else EN) or OTHER
    numbers = ("p1", "l1", "p2", "l2", "chapter", "through", "number", "section", "upto")
    zero = any(groups[name] and groups[name].startswith("0") for name in numbers)
    dangling = groups["dangling"] is not None or groups["extra"] is not None
    oversized = any(groups[name] and int(groups[name]) >= COLUMN for name in ("l1", "l2", "chapter", "through", "upto"))
    redundant = bool(
        groups["bekker"] and (groups["l2"] or groups["c2"]) and (
            bool(groups["l1"]) != bool(groups["l2"])  # a line at one end only
            # the same page and column again
            or (groups["p2"] == groups["p1"] and (groups["c2"] or groups["c1"]) == groups["c1"])
            or (groups["c2"] and not groups["p2"] and groups["c2"] == groups["c1"])))  # the column repeated
    if dangling or oversized or zero or redundant:
        # Another author's deeper numbering (Thuc. III.104.6) is no defect, merely unchecked.
        defect = Reason.MALFORMED if hint.cached or zero or redundant else None
        return Locator(OTHER, work is not None, None, None, None, None, text), None, defect
    if groups["bekker"]:
        start = _locus(groups["p1"], groups["c1"], groups["l1"])
        if groups["l2"] or groups["c2"]:
            end = _locus(groups["p2"] or groups["p1"], groups["c2"] or groups["c1"], groups["l2"])
    page_work = resolve_page(start.page) if start else None
    tagged = work is not None
    if work is None:
        work = (page_work or OTHER) if start else EN
    chapter: Chapter | None = None
    through: Chapter | None = None
    section = None
    last_section = None
    misfit = False
    if groups["book"] is not None:
        misfit = work.cached and not work.books
        index = ROMAN[groups["book"]] if groups["book"] in ROMAN else GREEK_BOOKS.index(groups["book"]) + 1
        chapter = (index, int(groups["chapter"]))
        through = (index, int(groups["through"])) if groups["through"] else None
    elif groups["number"] is not None:
        misfit = work.cached and work.books
        chapter = (int(groups["number"]),)
        section = int(groups["section"]) if groups["section"] else None
        if groups["upto"] and section is None:
            through = (int(groups["upto"]),)
        elif groups["upto"]:
            last_section = int(groups["upto"])
    misfit = misfit or (section is not None and work.cached and work.markers is not Markers.SECTIONS)
    try:
        locator = Locator(work, tagged, chapter, section, start, end, text, through, last_section)
    except ValueError:  # a range that does not ascend
        return Locator(OTHER, tagged, None, None, None, None, text), None, Reason.MALFORMED
    return locator, page_work, Reason.CHAPTER_FORM if misfit else None


def parse_locators(text: str, style: Style) -> list[Parsed]:
    """Every locator in a paragraph; a tag carries only across a list of chapters."""
    found: list[Parsed] = []
    carried: Work | None = None
    previous_end = -1
    for match in _PATTERNS[style].finditer(text):
        groups = match.groupdict()
        if not (groups["cited"] or groups["bekker"]):
            continue
        if groups["bekker"] and not groups["l1"] and not (groups["tag"] or groups["cited"]):
            continue  # a bare page is a locator only after a tag or chapter
        work = _tag_work(style, groups["tag"]) if groups["tag"] else None
        listed = previous_end >= 0 and LIST_SEPARATOR.fullmatch(text, previous_end, match.start())
        if work is None and groups["cited"] and listed and carried is not None:
            page = resolve_page(int(groups["p1"])) if groups["bekker"] else None
            work = carried if page in (None, carried) else None  # a carried tag yields to the page
        if groups["number"] is not None and work is None and not _bookless_page(groups):
            continue  # an Arabic chapter needs its work: a tag, a listed predecessor, or a bookless page
        if groups["number"] is not None and groups["tag"] is None and work is not None and work.books:
            continue  # a bare number after a work with books is prose, not a chapter
        locator, page_work, defect = _locator(groups, style, work, match.group(0).strip())
        found.append(Parsed(locator, match.start(), match.end(), page_work, defect))
        carried = work if groups["cited"] else None
        previous_end = match.end()
    return found


QUOTE = re.compile(r"«([^«»]*)»")
GREEK_LETTER = re.compile(r"[\u0370-\u03ff\u1f00-\u1fff]")


def _is_greek_quote(text: str) -> bool:
    """True when `text` contains a Greek-block code point that survives normalization."""
    return bool(GREEK_LETTER.search(text) and fragments(text))


KIND_PAREN = re.compile(r"\(\s*([^()]*);\s*(" + "|".join(KINDS) + r")\s*\)")
OPENING = re.compile(r"\s*\(")
GROUP = re.compile(r"\(([^()]*)\)")
# A Bekker-like token or a book chapter: a parenthesis holding one must obey the strict grammar.
# A Bekker-like token, a book chapter, or a work tag before a chapter.
LOCATOR_TOKEN = {
    style: re.compile(rf"(?<![\w.])\d{{3,4}}[ab]\d*|(?<![\w.])(?:{books})\.\d"
                      rf"|(?<![\w.])(?:{_tag_pattern(style)})\s*(?=\d|(?:{books})\.)")
    for style, books in ((Style.GREEK, f"[{GREEK_BOOKS}]"),
                         (Style.LATIN, f"VIII|VII|VI|IV|IX|III|II|X|V|I|[{GREEK_BOOKS}]"))
}
TAG_LED = {style: re.compile(rf"(?:{_tag_pattern(style)})(?!\w)") for style in Style}
# After a quote, a group shaped like a locator at all is held to the strict grammar.
LOCATOR_SHAPE = re.compile(r"^\d|\d[ab]|[ab]\d|\d\.|\.\d")
SEPARATOR = re.compile(r", and |; |[\u00b7\u0387] |, | and ")
LOOSE_SPACE = re.compile(r"\s[-–,]|[-–]\s|\s\s|[^ \S]")


@dataclass(frozen=True)
class Group:
    """A parenthesis held to the strict grammar: it holds a locator token, opens with a work tag,
    or follows a quote and has a locator's shape.

    Single spaces only. Elements are separated by `, `, `; `, `· `, `, and ` or ` and `; each is a
    locator matching the one locator pattern whole, an element led by (or a list continuing) an
    uncached work's tag, prose whose every locator token lies in a whole locator, code, or a final
    kind tag. Anything else, a near-miss kind tag included, is malformed. After a quote the first
    element must be a locator or an uncached work's citation.
    """

    opening: int  # offset of "("
    content: str
    locators: tuple[Parsed, ...]
    kind: Kind | None
    malformed: bool
    leads: bool  # the first element is a locator, or led by an uncached work's tag


def _other_tags(style: Style) -> str:
    tags = OTHER.rust_tags if style is Style.GREEK else OTHER.doc_tags
    return "|".join(re.escape(tag).replace(r"\ ", " ") for tag in sorted(tags, key=len, reverse=True))


OTHER_TAG = {style: re.compile(rf"(?<![\w.])(?:{_other_tags(style)})(?!\w)") for style in Style}


def _other_led(element: str, style: Style) -> bool:
    return bool(OTHER_TAG[style].match(element))


ALL_TAGS = {style: {tag for work in WORKS for tag in (work.rust_tags if style is Style.GREEK else work.doc_tags)}
            for style in Style}


def _strict_locator(element: str, style: Style) -> bool:
    match = _PATTERNS[style].fullmatch(element)
    if not match or not (match.group("cited") or match.group("bekker")) or LOOSE_SPACE.search(element):
        return False
    if match.group("tag") and not element[match.end("tag"):].startswith(" "):
        return False  # one space after the work tag
    if match.group("tag") and match.group("tag") not in ALL_TAGS[style]:
        return False  # the tag as spelled, its own spaces included
    if match.group("cited") and match.group("bekker"):
        return element[match.end("cited"):match.start("bekker")] in (" ", ", ")
    return True


DATE = re.compile(r"(?:19|20)\d\d-(?:0[1-9]|1[0-2])-(?:0[1-9]|[12]\d|3[01])")


LEFTOVER_SHAPE = re.compile(rf"\d[ab]|[ab]\d|\d\.|\.\d|(?<!\d)\d{{3}}(?!\d)|\d{{5,}}|\d,\d"
                            rf"|(?<![^\W\d_])(?:[{GREEK_BOOKS}]|VIII|VII|VI|IV|IX|III|II|X|V|I)\.")


# A word of prose: two letters or more, not a Roman numeral, not glued to a digit; or a ruling id.
REAL_WORD = re.compile(r"(?<![\w])(?![IVX]+(?![^\W\d_]))[^\W\d_]{2,}(?!\d)|\b[A-HJ-UWYZ]-\d")


def _prose(element: str, style: Style) -> bool:
    """Prose around a locator: once every complete locator, tag and date is gone, nothing shaped
    like a locator is left, and a word (or a ruling id) remains if anything was shaped."""
    if re.fullmatch(rf"VIII|VII|VI|IV|IX|III|II|X|V|I|[{GREEK_BOOKS}]", element):
        return True  # a whole book: "(III.3, VI)"
    plain = DATE.sub(" ", element)
    shaped = bool(re.search(r"\d[ab]|[ab]\d|\d\.|\.\d|\d{3}", plain))
    for match in _PATTERNS[style].finditer(plain):
        if match.group("tag") or match.group("book") or (match.group("bekker") and match.group("l1")):
            plain = plain[:match.start()] + " " * (match.end() - match.start()) + plain[match.end():]
    rest = re.sub(r"\d*[ab]\d+|\d+[ab]\d*", " ", TAG_LED[style].sub(" ", plain)) if shaped else plain
    if LEFTOVER_SHAPE.search(rest):
        return False
    if not re.search(r"[^\W\d_]", rest) and not shaped:
        return True  # numbers and signs only: "3 / 1 / 6 / 1"
    return bool(REAL_WORD.search(rest))


def _mentions_other(element: str, style: Style) -> bool:
    return bool(OTHER_TAG[style].search(element))


def _near(text: str, word: str) -> bool:
    """Within two edits of `word`: a kind tag mistyped rather than prose."""
    if abs(len(text) - len(word)) > 2:
        return False
    previous = list(range(len(word) + 1))
    for row, left in enumerate(text, 1):
        current = [row]
        for column, right in enumerate(word, 1):
            current.append(min(previous[column] + 1, current[column - 1] + 1, previous[column - 1] + (left != right)))
        previous = current
    return previous[-1] <= 2


def _chapter_then_bekker(previous: str, current: str, style: Style) -> bool:
    """`… Β.9, 1109b4`: an element ending in a bare chapter, then a bare Bekker locus."""
    bare = _PATTERNS[style].fullmatch(current)
    if not bare or bare.group("cited") or bare.group("tag") or not bare.group("bekker"):
        return False
    ends = [match for match in _PATTERNS[style].finditer(previous)
            if match.end() == len(previous) and match.group("cited") and not match.group("bekker")]
    return bool(ends) and _strict_locator(f"{ends[-1].group(0)}, {current}", style)


# Abbreviations that may stand before a locator in prose; any other `word.` there is a tag.
ABBREVIATIONS = {"cf", "g", "e", "viz", "esp", "pp", "p", "ff", "vol", "ch", "ed", "eds", "βλ", "πρβλ", "πρβ"}


def _tokens_whole(element: str, style: Style) -> bool:
    """Every locator token in prose lies inside a whole, strictly formed locator.

    From an uncached work's tag on, the element follows that work's own notation and is exempt.
    """
    other = OTHER_TAG[style].search(element)
    exempt = other.start() if other else len(element)
    spans = []
    for match in _PATTERNS[style].finditer(element):
        found = match.group(0)
        if (match.group("cited") or match.group("bekker")) and _strict_locator(found, style):
            after = element[match.end():match.end() + 2]
            before = element[:match.start()]
            abbreviation = re.search(r"([^\W\d_]+)\.\s?$", before)
            if abbreviation and abbreviation.group(1) not in ABBREVIATIONS:
                continue  # an unknown work tag, or a garbled known one
            if not re.match(r"[\w\-–]|\.\d|,\d", after):
                spans.append((match.start(), match.end()))
    return all(any(low <= token.start() < high for low, high in spans)
               for token in LOCATOR_TOKEN[style].finditer(element) if token.start() < exempt)


# Between two excerpts sharing one locator: an optional comma and at most four plain words.
SHARED = re.compile(r",?(?:\s+[^\W\d][^\s«».,·;:()]*){0,4}\s+")
LINK_TARGET = re.compile(r"\]\(([^()\s]*)\)")


def top_groups(text: str) -> list[tuple[int, int, bool]]:
    """Top-level parenthesised groups as (opening, closing, nested), by a balanced scan; an
    unclosed group runs to the end and counts as nested."""
    found, depth, start, nested = [], 0, 0, False
    for index, character in enumerate(text):
        if character == "(":
            if depth == 0:
                start, nested = index, False
            else:
                nested = True
            depth += 1
        elif character == ")" and depth:
            depth -= 1
            if depth == 0:
                found.append((start, index, nested))
    if depth:
        found.append((start, len(text), True))
    return found


def parse_group(text: str, opening: int, style: Style, closing: int | None = None,
                nested: bool = False) -> Group:
    closing = text.index(")", opening) if closing is None else closing
    content = text[opening + 1:closing]
    base = opening + 1
    pieces, cursor = [], 0
    for separator in SEPARATOR.finditer(content):
        pieces.append((cursor, separator.start(), separator.group(0)))
        cursor = separator.end()
    pieces.append((cursor, len(content), ""))
    merged: list[tuple[int, int, str]] = []
    for start, end, separator in pieces:
        if merged and merged[-1][2] == ", " and _chapter_then_bekker(
                content[merged[-1][0]:merged[-1][1]], content[start:end], style):
            merged[-1] = (merged[-1][0], end, separator)  # chapter, Bekker: one locator
            continue
        merged.append((start, end, separator))
    malformed = nested or content != content.strip() or bool(re.search(r"\s\s|[^ \S]", content))
    kind = None
    leads = False
    continuing = False  # inside an uncached work's comma list
    expected: list[tuple[int, int]] = []
    for index, (start, end, _) in enumerate(merged):
        element = content[start:end]
        continuing = continuing and merged[index - 1][2] == ", " and not re.search(r"[^\W\d_]{2,}", element)
        if _mentions_other(element, style):
            continuing = True
        last = index == len(merged) - 1
        if last and index and merged[index - 1][2] == "; " and element in KINDS:
            kind = KINDS[element]
        elif any(_near(element, name) for name in KINDS):
            malformed = True  # a kind tag misspelled or out of place
        elif _other_led(element, style):
            leads = leads or index == 0
        elif _strict_locator(element, style):
            expected.append((start, end))
            leads = leads or index == 0
        elif continuing:
            pass  # an uncached work's own numbering, continued
        elif element.startswith("`") and element.endswith("`"):
            pass  # code
        elif not _prose(uncoded := re.sub(r"`[^`]*`", " ", element), style) or not _tokens_whole(uncoded, style):
            malformed = True  # neither a locator nor prose: a mangled locator
    parsed = parse_locators(content, style)
    spans = {(found.start, found.end) for found in parsed}
    malformed = malformed or any(span not in spans for span in expected)
    locators = tuple(Parsed(found.locator, base + found.start, base + found.end, found.page_work, found.defect)
                     for found in parsed)
    return Group(opening, content, locators, kind, malformed, leads)


def parse(paragraph: Paragraph) -> tuple[list[Citation], list[Failure]]:
    """Claims (a Greek quote, then a parenthesis holding its locator) and references.

    A parenthesis with a locator token obeys the strict grammar or fails as malformed, and a
    quote right before it is always a claim.
    """
    # A rustdoc link destination `[x](path)` is code: its parentheses do not open a group.
    text = LINK_TARGET.sub(lambda link: f"]_{link.group(1)}_", paragraph.text)
    style, path = paragraph.style, paragraph.path
    code = [(match.start(), match.end()) for match in re.finditer(r"`[^`]*`", text)] if style is Style.LATIN else []

    def in_code(offset: int) -> bool:
        return any(low <= offset < high for low, high in code)

    after_quote = {quote.end() + len(spacing.group(0)) for quote in QUOTE.finditer(text)
                   if _is_greek_quote(quote.group(1)) and (spacing := re.match(r"\s*(?=\()", text[quote.end():]))}
    groups = {}
    for opening, closing, nested in top_groups(text):
        content = text[opening + 1:closing]
        if in_code(opening):
            continue
        if (LOCATOR_TOKEN[style].search(content) or TAG_LED[style].match(content)
                or (opening in after_quote and LOCATOR_SHAPE.search(content))):
            groups[opening] = parse_group(text, opening, style, closing, nested)
    inside = [(opening, opening + len(group.content) + 2) for opening, group in groups.items()]
    loose = {parsed.start: parsed for parsed in parse_locators(text, style)
             if not any(low < parsed.start < high for low, high in inside)}
    kinds = {match.start(1): KINDS[match.group(2)] for match in KIND_PAREN.finditer(text)
             if match.start() not in groups}
    comment = path.endswith((".rs", ".lean"))
    quoted: dict[int, re.Match] = {}  # group opening or loose locator start -> quote
    detached: list[tuple[re.Match, str]] = []  # quotes whose locator group is not where a claim needs it
    for quote in QUOTE.finditer(text):
        if not _is_greek_quote(quote.group(1)) or in_code(quote.start()):
            continue
        rest = text[quote.end():]
        adjacent = re.match(r" ?\(", rest)
        if adjacent:
            paren = quote.end() + adjacent.end() - 1
            if paren in groups:
                beyond = paren + len(groups[paren].content) + 2
                follow = re.match(r" ?\(", text[beyond:])
                if follow and beyond + follow.end() - 1 in groups:
                    detached.append((quote, "a second locator group follows the claim's"))
                else:
                    quoted[paren] = quote
            elif (first := re.compile(r"\s*").match(text, paren + 1).end()) in loose:
                quoted[first] = quote
            continue
        spaced = re.match(r"\s+\(", rest)
        if spaced and quote.end() + spaced.end() - 1 in groups:
            detached.append((quote, "whitespace other than one space before the claim's group"))
            continue
        between = re.match(r"(?: [^\W\d][^\s«».,·;:()]*){1,4} \(", rest) if comment else None
        if between and (group := groups.get(quote.end() + between.end() - 1)) \
                and LOCATOR_TOKEN[style].search(group.content):
            detached.append((quote, "text between the quote and its locator group"))
    citations: list[Citation] = []
    failures: list[Failure] = []
    greek = [quote for quote in QUOTE.finditer(text)
             if _is_greek_quote(quote.group(1)) and not in_code(quote.start())]
    unshared = set(quoted.values()) | {quote for quote, _ in detached}

    def sharers(quote: re.Match | None) -> list[re.Match]:
        """Earlier excerpts joined to a claim's quote by a short connective share its locator."""
        found: list[re.Match] = []
        if quote is None:
            return found
        index = next(position for position, other in enumerate(greek) if other.start() == quote.start())
        while index > 0 and greek[index - 1] not in unshared and SHARED.fullmatch(
                text, greek[index - 1].end(), greek[index].start()):
            index -= 1
            found.append(greek[index])
        return found

    def emit(parsed: Parsed, quote: re.Match | None, kind: Kind | None, also: tuple[Locator, ...]) -> None:
        line = paragraph.line_at(quote.start() if quote else parsed.start)
        if quote:
            citation = Citation(path, line, parsed.locator, kind or Kind.TEXT, quote.group(1),
                                fragments(quote.group(1)), also)
        else:
            citation = Citation(path, line, parsed.locator, Kind.REFERENCE)
        locator = parsed.locator
        if locator.tagged and locator.start and locator.work.pages and parsed.page_work is not locator.work:
            failures.append(Failure(citation, Reason.TAG_CONTRADICTS_PAGE,
                                    parsed.page_work.key if parsed.page_work else None))
        elif parsed.defect:
            failures.append(Failure(citation, parsed.defect))
        elif kind and not quote:
            failures.append(Failure(citation, Reason.KIND_WITHOUT_QUOTE))
        else:
            citations.append(citation)

    for quote, why in detached:
        whole = Locator(OTHER, False, None, None, None, None, why)
        failures.append(Failure(Citation(path, paragraph.line_at(quote.start()), whole, Kind.TEXT, quote.group(1),
                                         fragments(quote.group(1))), Reason.MALFORMED))
    for opening, group in groups.items():
        quote = quoted.get(opening)
        if quote and group.leads and not group.malformed and not group.locators:
            whole = Locator(OTHER, True, None, None, None, None, f"({group.content})")
            citations.append(Citation(path, paragraph.line_at(quote.start()), whole, group.kind or Kind.TEXT,
                                      quote.group(1), fragments(quote.group(1))))
            continue  # an uncached work's claim: unchecked
        if group.malformed or (quote and not group.leads):
            whole = Locator(OTHER, False, None, None, None, None, f"({group.content})")
            line = paragraph.line_at(quote.start() if quote else opening)
            citation = (Citation(path, line, whole, Kind.TEXT, quote.group(1), fragments(quote.group(1)))
                        if quote else Citation(path, line, whole, Kind.REFERENCE))
            failures.append(Failure(citation, Reason.MALFORMED))
            continue
        if not group.locators:
            continue  # only uncached works' citations and prose
        first, *rest = group.locators
        emit(first, quote, group.kind, tuple(parsed.locator for parsed in rest) if quote else ())
        for sharer in sharers(quote):
            emit(first, sharer, group.kind, tuple(parsed.locator for parsed in rest))
        for parsed in rest:
            emit(parsed, None, None, ())
    for start, parsed in loose.items():
        quote = quoted.get(start)
        also = ()
        if quote:
            closing = text.find(")", start)
            closing = len(text) if closing < 0 else closing
            also = tuple(other.locator for at, other in loose.items() if start < at < closing)
        emit(parsed, quote, kinds.get(start), also)
        for sharer in sharers(quote):
            emit(parsed, sharer, kinds.get(start), also)
    return citations, failures


# Matching -----------------------------------------------------------------------


@dataclass(frozen=True)
class Outcome:
    citation: Citation
    status: Status
    failure: Failure | None = None


def _adjacent(cited: Chapter, actual: set[Chapter]) -> bool:
    return any(len(cited) == len(held) and cited[:-1] == held[:-1] and abs(cited[-1] - held[-1]) <= 1
               for held in actual)


def _nearest(text: Text, fragment: str, low: int, high: int) -> str | None:
    """The longest run of the quote's words in the window, else anywhere in the work."""
    words = fragment.split()
    for size in range(len(words), 1, -1):
        runs = [" ".join(words[first:first + size]) for first in range(len(words) - size + 1)]
        for bounds in ((low, high), (0, len(text.body))):
            hit = next((hit for run in runs for hit in text.find(run, *bounds)), None)
            if hit is not None:
                return text.where(hit)
    return None


def _quote_in(text: Text, frags: tuple[str, ...], low: int, high: int) -> int | None:
    """Offset of the first fragment when every fragment follows in order inside [low, high)."""
    for first in text.find(frags[0], low, high - len(frags[0])):
        cursor = first + len(frags[0])
        for fragment in frags[1:]:
            cursor = next(text.find(fragment, cursor + 1, high - len(fragment)), None)
            if cursor is None:
                break
            cursor += len(fragment)
        else:
            return first
    return None


def _locate(locator: Locator, text: Text) -> tuple[Status, Reason | None, str | None]:
    """Existence of a cached locator: its chapter, section, page, lines and range."""
    if locator.chapter is not None:
        if locator.chapter not in text.chapters:
            return Status.FAIL, Reason.UNKNOWN_CHAPTER, None
        if locator.section is not None and locator.section not in text.sections.get(locator.chapter, ()):
            return Status.FAIL, Reason.UNKNOWN_SECTION, None
        if locator.through is not None and locator.through not in text.chapters:
            return Status.FAIL, Reason.UNKNOWN_CHAPTER, None
        if locator.last_section is not None and locator.last_section not in text.sections.get(locator.chapter, ()):
            return Status.FAIL, Reason.UNKNOWN_SECTION, None
    if text.work.markers is not Markers.LINES and locator.chapter is None:
        return Status.UNCHECKED, None, None  # a page alone names no chapter of a chapter-only text
    if text.work.markers is not Markers.LINES or locator.start is None:
        return Status.CHAPTER, None, None
    for locus in (locator.start, locator.end):
        if locus is not None and (reason := text.locus_exists(locus)):
            return Status.FAIL, reason, None
    end = locator.end or locator.start
    if end.absolute(text.first_page) < locator.start.absolute(text.first_page):
        return Status.FAIL, Reason.BAD_RANGE, None
    if locator.chapter is not None:
        value = locator.start.absolute(text.first_page)
        held = text.chapters_at(text.block_of(value)) if locator.start.line else text.chapters_on_column(value)
        span = [locator.chapter] if locator.through is None else [
            (*locator.chapter[:-1], number) for number in range(locator.chapter[-1], locator.through[-1] + 1)]
        if not any(_adjacent(chapter, held) for chapter in span):
            return Status.FAIL, Reason.CHAPTER_MISMATCH, ", ".join(sorted(map(chapter_name, held)))
    return Status.LINES, None, None


def _bounds(locator: Locator, text: Text) -> tuple[int, int]:
    """The body span a claim's quote must begin in."""
    if text.work.markers is Markers.LINES and locator.start is not None:
        low_block, high_block = text.window(locator.start, locator.end or locator.start)
        return text.span(bisect.bisect_left(text.absolute, low_block),
                         bisect.bisect_right(text.absolute, high_block))
    if locator.chapter is not None:
        first, last = text.chapters[locator.chapter]
        if locator.through is not None:
            last = text.chapters[locator.through][1]
        if locator.section is not None:
            wanted = {str(number) for number in range(locator.section, (locator.last_section or locator.section) + 1)}
            rows = [index for index in range(first, last) if text.rows[index].key in wanted]
            first, last = rows[0], rows[-1] + 1
        return text.span(first, last)
    return 0, len(text.body)


def _quoted(citation: Citation, text: Text, low: int, high: int) -> bool:
    """The first fragment begins in [low, high) and runs on contiguously, across a chapter break
    if need be; fragments after `…` follow it in order, before the later of `high` and the end
    of the chapter holding the first."""
    frags = citation.fragments
    for hit in text.find(frags[0], low, high - 1):
        cursor = hit + len(frags[0])
        limit = max(high, _chapter_end(text, hit))
        for fragment in frags[1:]:
            cursor = next(text.find(fragment, cursor + 1, limit - 1), None)
            if cursor is None:
                break
            cursor += len(fragment)
        else:
            return True
    return False


def check(citation: Citation, texts: dict[Work, Text]) -> Outcome:
    """A locator's existence; for a claim, the quote within any of its parenthesis's locators,
    each read against its own work."""
    primary = citation.locator
    if primary.work.cached:
        status, reason, nearest = _locate(primary, texts[primary.work])
        if reason is not None:
            return Outcome(citation, status, Failure(citation, reason, nearest))
        if citation.quote is None:
            return Outcome(citation, status)
    elif citation.quote is None:
        return Outcome(citation, Status.UNCHECKED)
    searched: list[tuple[Locator, Text]] = []
    for locator in (primary, *citation.also):
        if not locator.work.cached:
            continue
        text = texts[locator.work]
        status, reason, _ = _locate(locator, text)
        if reason is not None or status is Status.UNCHECKED:
            continue
        searched.append((locator, text))
        if _quoted(citation, text, *_bounds(locator, text)):
            return Outcome(citation, status)
    if not searched:
        return Outcome(citation, Status.UNCHECKED)  # no locator in the parenthesis can be read
    locator, text = searched[0]
    low, high = _bounds(locator, text)
    elsewhere = _quote_in(text, citation.fragments, 0, len(text.body))
    if elsewhere is not None:
        return Outcome(citation, Status.FAIL, Failure(citation, Reason.QUOTE_ELSEWHERE, text.where(elsewhere)))
    return Outcome(citation, Status.FAIL,
                   Failure(citation, Reason.QUOTE_ABSENT, _nearest(text, citation.fragments[0], low, high)))


def _chapter_end(text: Text, offset: int) -> int:
    row = text.rows[text.row_at(offset)]
    return text.span(*text.chapters[row.chapter])[1]


# Running ------------------------------------------------------------------------


def scan(root: Path = ROOT) -> tuple[list[Citation], list[Failure]]:
    """Every citation in the tracked sources, and the failures found while parsing."""
    citations: list[Citation] = []
    failures: list[Failure] = []
    for path in source_files(root):
        for paragraph in paragraphs(path, (root / path).read_text(encoding="utf-8")):
            found, failed = parse(paragraph)
            citations += found
            failures += failed
    return citations, failures


def run(root: Path = ROOT) -> tuple[list[Outcome], list[Failure]]:
    texts = load_texts()
    citations, failures = scan(root)
    outcomes = [check(citation, texts) for citation in citations]
    failures += [outcome.failure for outcome in outcomes if outcome.failure]
    return outcomes, sorted(failures, key=lambda failure: (failure.citation.path, failure.citation.line))


def report(outcomes: list[Outcome], failures: list[Failure]) -> str:
    """Counts by work, kind and status, then every departure listed apart."""
    rows = Counter((outcome.citation.locator.work.key, outcome.citation.kind.value, outcome.status.value)
                   for outcome in outcomes if outcome.failure is None)
    rows.update((failure.citation.locator.work.key, failure.citation.kind.value, Status.FAIL.value)
                for failure in failures)
    lines = [f"{'work':<10} {'kind':<11} {'status':<10} count"]
    lines += [f"{work:<10} {kind:<11} {status:<10} {count}" for (work, kind, status), count in sorted(rows.items())]
    for axis, name in enumerate(("work", "kind", "status")):
        totals = Counter()
        for key, count in rows.items():
            totals[key[axis]] += count
        lines.append(f"by {name}: " + ", ".join(f"{value} {count}" for value, count in sorted(totals.items())))
    departures = [outcome.citation for outcome in outcomes if outcome.citation.kind is Kind.PAREKBASIS]
    lines.append(f"departures (παρέκβασις; a pass is no fidelity claim): {len(departures)}")
    lines += [f"  {cited.path}:{cited.line}: {cited.locator.describe()} «{_clip(cited.quote)}»"
              for cited in departures]
    return "\n".join(lines)


# Refresh ------------------------------------------------------------------------

MILESTONE = re.compile(r'<div class="milestone">([^<]*)</div>')
TOKEN = re.compile(r"<(/?)([a-zA-Z][\w-]*)([^>]*)>|([^<]+)")
DROPPED = ("cite", "head", "pb", "note")
VOID = {"br", "hr", "img"}
INLINE = {"t", "span", "a", "em", "i", "b", "sup", "sub"}


def extract_rows(work: Work, book: str, html_text: str, state: dict) -> dict[str, list[Row]]:
    """Rows per chapter from one Scaife `text_html`; `state` carries the locus across passages."""
    chapters: dict[str, list[Row]] = {}
    stack: list[bool] = []  # per open element: whether its content is dropped
    chapter = state.get("chapter")
    key = state.get("key")
    text: list[str] = []

    def flush() -> None:
        content = unicodedata.normalize("NFC", " ".join("".join(text).split()))
        if content:
            if chapter is None or key is None:
                raise CacheError(f"{work.key} {book}: text before the first chapter or milestone")
            chapters.setdefault(chapter, []).append(Row(chapter_id(chapter), key, content))
        text.clear()

    position = 0
    while position < len(html_text):
        milestone = MILESTONE.match(html_text, position)
        if milestone:
            position = milestone.end()
            value = milestone.group(1).strip()
            if any(stack):
                continue
            if work is POL and value.startswith("ross_section_"):
                flush()
                chapter = f"{book}.{int(value.removeprefix('ross_section_'))}"
            elif work.markers is Markers.LINES and re.fullmatch(r"\d{2,4}[ab]", value):
                if not work.pages[0] <= int(value[:-1]) <= work.pages[1]:
                    continue  # a stray page sign outside the work (Scaife Poet. "10a", "33a")
                flush()
                key = f"{value}1"
            elif work.markers is Markers.LINES and value.isdigit():
                flush()
                key = re.sub(r"\d+$", "", key or "") + value if key else None
            continue
        if html_text.startswith("<!--", position):
            comment_end = html_text.find("-->", position + 4)
            position = len(html_text) if comment_end < 0 else comment_end + 3
            continue
        if html_text.startswith("<!", position) or html_text.startswith("<?", position):
            decl_end = html_text.find(">", position + 2)
            position = len(html_text) if decl_end < 0 else decl_end + 1
            continue
        token = TOKEN.match(html_text, position)
        if token is None:
            if not any(stack):
                text.append(html_text[position])
            position += 1
            continue
        position = token.end()
        if token.group(4) is not None:
            if not any(stack):
                text.append(html.unescape(token.group(4)))
            continue
        closing, name, attributes = token.group(1), token.group(2), token.group(3)
        classes = re.search(r'class="([^"]*)"', attributes)
        classes = classes.group(1).split() if classes else []
        reference = re.search(r'reference="([^"]+)"', attributes)
        if name in VOID or attributes.rstrip().endswith("/"):
            if name == "br":
                text.append(" ")
            continue
        if closing:
            if stack:
                stack.pop()
            if name not in INLINE:
                text.append(" ")
            continue
        dropped = name == "cite" or any(cls in DROPPED for cls in classes)
        stack.append(dropped)
        if dropped or any(stack[:-1]):
            continue
        if name == "text-part" and reference:
            ref = reference.group(1)
            if (work is EN and "section" in classes) or (work in (RHET, TOP, POET) and "chapter" in classes) \
                    or (work is ATHPOL and "section" in classes):
                flush()
                chapter = ref
                if work is TOP:
                    key = "-"
            elif work is ATHPOL and "subsection" in classes:
                flush()
                key = ref.rsplit(".", 1)[1]
        elif name == "p" and work is TOP:
            flush()
        if name not in INLINE:
            text.append(" ")
    flush()
    state["chapter"], state["key"] = chapter, key
    return chapters


def fetch(work: Work, ref: str, source: Path | None = None) -> str:
    """One passage's `text_html`, from Scaife or from a saved `<dir>_<ref>.json`."""
    url = SCAIFE.format(urn=work.urn, ref=ref)
    if source is not None:
        data = json.loads((source / f"{DIRECTORY[work]}_{ref}.json").read_text(encoding="utf-8"))
    else:
        request = urllib.request.Request(url, headers={"User-Agent": "ethos-citations/1"})
        with urllib.request.urlopen(request, timeout=300) as response:
            data = json.load(response)
    if not data.get("urn", "").startswith(work.urn):
        raise CacheError(f"{url}: unexpected urn {data.get('urn')!r}")
    return data["text_html"]


# Chapters per book (per work for a bookless one), as the standard division and Scaife agree.
EXPECTED = {
    EN: (13, 9, 12, 9, 11, 13, 14, 14, 12, 9), POL: (13, 12, 18, 16, 12, 8, 17, 7), RHET: (15, 26, 19),
    TOP: (18, 11, 6, 6, 9, 14, 5, 14), POET: (26,), ATHPOL: (69,),
}


def complete(work: Work, rows: dict[str, list[Row]]) -> None:
    """Refuse an extraction that lacks a chapter, holds an empty one, or numbers them otherwise."""
    counts = EXPECTED[work]
    wanted = ({f"{book}.{chapter}" for book, total in enumerate(counts, 1) for chapter in range(1, total + 1)}
              if work.books else {str(chapter) for chapter in range(1, counts[0] + 1)})
    if set(rows) != wanted or any(not chapter_rows for chapter_rows in rows.values()):
        missing, extra = sorted(wanted - set(rows), key=chapter_id), sorted(set(rows) - wanted, key=chapter_id)
        raise CacheError(f"{work.key}: incomplete extraction (missing {missing[:5]}, unexpected {extra[:5]}); "
                         "the cache is left as it was")


def refresh(work: Work, date: str, source: Path | None = None, cache: Path = CACHE) -> list[str]:
    """Refetch one work, check it whole, then rewrite its files and manifest entry; return the diff."""
    state: dict = {}
    rows: dict[str, list[Row]] = {}
    for ref in work.refs:
        for name, chapter_rows in extract_rows(work, ref, fetch(work, ref, source), state).items():
            rows.setdefault(name, []).extend(chapter_rows)
    complete(work, rows)
    directory = cache / DIRECTORY[work]
    directory.mkdir(parents=True, exist_ok=True)
    diff: list[str] = []
    digests = {}
    for name in sorted(rows, key=chapter_id):
        path = directory / f"{name}.tsv"
        data = render_rows(rows[name])
        old = path.read_bytes().decode().splitlines() if path.exists() else []
        label = path.relative_to(cache.parent) if cache.parent in path.parents else path
        diff += difflib.unified_diff(old, data.decode().splitlines(), f"a/{label}", f"b/{label}", lineterm="")
        path.write_bytes(data)
        digests[name] = hashlib.sha256(data).hexdigest()
    for stale in directory.glob("*.tsv"):
        if stale.stem not in rows:
            diff.append(f"removed {stale}")
            stale.unlink()
    manifest_path = cache / MANIFEST.name
    manifest = load_manifest(cache) if manifest_path.exists() else {"schema": SCHEMA, "works": {}}
    manifest["works"][work.key] = {"urn": work.urn, "edition": work.edition, "licence": LICENCE,
                                   "markers": work.markers.value, "fetched": date,
                                   "source": SCAIFE.format(urn=work.urn, ref="<ref>"), "chapters": digests}
    manifest["works"] = dict(sorted(manifest["works"].items()))
    manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return diff


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", action="store_true", help="print counts by work, kind and status")
    parser.add_argument("--refresh", nargs="?", const="all", metavar="WORK",
                        help="refetch the cache from Scaife (network) and print the diff")
    parser.add_argument("--source", type=Path, metavar="DIR",
                        help="with --refresh: read saved Scaife JSON `<dir>_<ref>.json` instead of fetching")
    args = parser.parse_args()
    if args.refresh:
        chosen = CACHED if args.refresh == "all" else [work for work in CACHED if work.key == args.refresh
                                                        or DIRECTORY[work] == args.refresh]
        if not chosen:
            parser.error(f"unknown work {args.refresh!r}; choose from {', '.join(DIRECTORY.values())}")
        for work in chosen:
            print("\n".join(refresh(work, datetime.date.today().isoformat(), args.source)) or f"{work.key}: unchanged")
        return 0
    outcomes, failures = run()
    for failure in failures:
        print(failure)
    if args.report:
        print(report(outcomes, failures))
    claims = sum(outcome.citation.kind is not Kind.REFERENCE for outcome in outcomes)
    print(f"citations: {claims} claims, {len(outcomes) - claims} references, {len(failures)} failures",
          file=sys.stderr if failures else sys.stdout)
    return 1 if failures else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
