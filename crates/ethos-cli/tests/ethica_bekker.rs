//! Differential agreement between `ethica`'s Bekker locus parser and
//! `proofs/citations.py`, plus `parse ∘ display` round-trip and order property
//! tests.
//!
//! Runs `python3 -I -B crates/ethos-cli/tests/emit_locators.py` (read-only over
//! git-tracked sources plus live probes through `citations.py`) and compares
//! every parsed field, absolute Bekker offset, and defect class against
//! `ethica::Locus`.

use std::collections::{BTreeMap, BTreeSet};
use std::io::ErrorKind;
use std::path::Path;
use std::process::Command;

use ethica::{
    Bekker, BekkerRange, Book, BookChapter, Chapter, Column, Division, Locus, ParseError, Section,
    Style, Work,
};
use proptest::prelude::*;

// Minimal strict JSON parser for flat emitter records -------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<Self>),
    Object(BTreeMap<String, Self>),
}

struct JsonCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    const fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!(
                "at byte {}: expected {:?}, got {other:?}",
                self.pos, expected as char
            )),
        }
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(Json::Str),
            Some(b't') => self.expect_literal(b"true", Json::Bool(true)),
            Some(b'f') => self.expect_literal(b"false", Json::Bool(false)),
            Some(b'n') => self.expect_literal(b"null", Json::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_int().map(Json::Int),
            other => Err(format!("at byte {}: unexpected {other:?}", self.pos)),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], value: Json) -> Result<Json, String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(value)
        } else {
            Err(format!("at byte {}: invalid literal", self.pos))
        }
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        if self.pos == digits_start {
            return Err(format!("at byte {start}: expected integer"));
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("utf8 error: {e}"))?;
        slice
            .parse::<i64>()
            .map_err(|e| format!("at byte {start}: invalid int {slice:?}: {e}"))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| format!("at byte {}: truncated \\u escape", self.pos))?;
        self.pos += 4;
        let text = std::str::from_utf8(slice).map_err(|e| format!("utf8 error: {e}"))?;
        u16::from_str_radix(text, 16).map_err(|e| format!("invalid hex escape {text:?}: {e}"))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self
                    .bytes
                    .get(self.pos)
                    .ok_or_else(|| "unterminated escape".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        let ch = if (0xD800..=0xDBFF).contains(&code) {
                            self.expect_byte(b'\\')?;
                            self.expect_byte(b'u')?;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid surrogate pair".to_string());
                            }
                            let combined = 0x10000
                                + ((u32::from(code) - 0xD800) << 10)
                                + (u32::from(low) - 0xDC00);
                            char::from_u32(combined)
                                .ok_or_else(|| "invalid unicode scalar".to_string())?
                        } else {
                            char::from_u32(u32::from(code))
                                .ok_or_else(|| "invalid unicode scalar".to_string())?
                        };
                        out.push(ch);
                    }
                    other => return Err(format!("unknown escape \\{}", other as char)),
                }
            } else {
                let tail = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|e| format!("invalid utf8: {e}"))?;
                let ch = tail
                    .chars()
                    .next()
                    .ok_or_else(|| "unexpected eof".to_string())?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self) -> Result<Json, String> {
        self.expect_byte(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                other => {
                    return Err(format!(
                        "at byte {}: expected , or ], got {other:?}",
                        self.pos
                    ));
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<Json, String> {
        self.expect_byte(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            let value = self.parse_value()?;
            if map.insert(key.clone(), value).is_some() {
                return Err(format!("duplicate key {key:?}"));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Object(map));
                }
                other => {
                    return Err(format!(
                        "at byte {}: expected , or }}, got {other:?}",
                        self.pos
                    ));
                }
            }
        }
    }
}

fn parse_json_line(line: &str) -> Result<BTreeMap<String, Json>, String> {
    let mut cursor = JsonCursor::new(line);
    let value = cursor.parse_value()?;
    cursor.skip_ws();
    if cursor.pos != cursor.bytes.len() {
        return Err(format!("trailing bytes at {}", cursor.pos));
    }
    match value {
        Json::Object(map) => Ok(map),
        other => Err(format!("expected JSON object, got {other:?}")),
    }
}

// Emitted record schema -------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct EmittedBekker {
    page: u16,
    column: char,
    line: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Record {
    source: String,
    path: String,
    line: u32,
    style: Style,
    text: String,
    work: String,
    tagged: bool,
    carried: bool,
    carried_work: Option<String>,
    chapter: Option<Vec<u8>>,
    through: Option<Vec<u8>>,
    section: Option<u8>,
    last_section: Option<u8>,
    start: Option<EmittedBekker>,
    end: Option<EmittedBekker>,
    start_abs: Option<u32>,
    end_abs: Option<u32>,
    defect: Option<String>,
}

fn take_field(map: &mut BTreeMap<String, Json>, key: &str) -> Result<Json, String> {
    map.remove(key)
        .ok_or_else(|| format!("missing key {key:?}"))
}

fn expect_str(val: Json, key: &str) -> Result<String, String> {
    match val {
        Json::Str(s) => Ok(s),
        other => Err(format!("key {key:?}: expected string, got {other:?}")),
    }
}

fn expect_opt_str(val: Json, key: &str) -> Result<Option<String>, String> {
    match val {
        Json::Null => Ok(None),
        Json::Str(s) => Ok(Some(s)),
        other => Err(format!(
            "key {key:?}: expected string or null, got {other:?}"
        )),
    }
}

fn expect_bool(val: Json, key: &str) -> Result<bool, String> {
    match val {
        Json::Bool(b) => Ok(b),
        other => Err(format!("key {key:?}: expected bool, got {other:?}")),
    }
}

fn expect_opt_u8(val: Json, key: &str) -> Result<Option<u8>, String> {
    match val {
        Json::Null => Ok(None),
        Json::Int(n) => u8::try_from(n)
            .map(Some)
            .map_err(|_| format!("key {key:?}: out-of-range u8 {n}")),
        other => Err(format!("key {key:?}: expected int or null, got {other:?}")),
    }
}

fn expect_opt_u32(val: Json, key: &str) -> Result<Option<u32>, String> {
    match val {
        Json::Null => Ok(None),
        Json::Int(n) => u32::try_from(n)
            .map(Some)
            .map_err(|_| format!("key {key:?}: out-of-range u32 {n}")),
        other => Err(format!("key {key:?}: expected int or null, got {other:?}")),
    }
}

fn expect_opt_u8_vec(val: Json, key: &str) -> Result<Option<Vec<u8>>, String> {
    match val {
        Json::Null => Ok(None),
        Json::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                match item {
                    Json::Int(n) => out.push(
                        u8::try_from(n).map_err(|_| format!("key {key:?}: out-of-range u8 {n}"))?,
                    ),
                    other => {
                        return Err(format!("key {key:?}: expected int element, got {other:?}"));
                    }
                }
            }
            Ok(Some(out))
        }
        other => Err(format!(
            "key {key:?}: expected array or null, got {other:?}"
        )),
    }
}

fn expect_opt_bekker(val: Json, key: &str) -> Result<Option<EmittedBekker>, String> {
    match val {
        Json::Null => Ok(None),
        Json::Array(items) if items.len() == 3 => {
            let mut iter = items.into_iter();
            let page = match iter.next().unwrap() {
                Json::Int(n) => {
                    u16::try_from(n).map_err(|_| format!("key {key:?}: invalid page {n}"))?
                }
                other => return Err(format!("key {key:?}: expected page int, got {other:?}")),
            };
            let column = match iter.next().unwrap() {
                Json::Str(s) if s.len() == 1 => s.chars().next().unwrap(),
                other => return Err(format!("key {key:?}: expected 1-char col, got {other:?}")),
            };
            let line = match iter.next().unwrap() {
                Json::Int(n) => {
                    u8::try_from(n).map_err(|_| format!("key {key:?}: invalid line {n}"))?
                }
                other => return Err(format!("key {key:?}: expected line int, got {other:?}")),
            };
            Ok(Some(EmittedBekker { page, column, line }))
        }
        other => Err(format!(
            "key {key:?}: expected [page, col, line] or null, got {other:?}"
        )),
    }
}

fn parse_record(line: &str) -> Result<Record, String> {
    let mut map = parse_json_line(line)?;
    let source = expect_str(take_field(&mut map, "source")?, "source")?;
    let path = expect_str(take_field(&mut map, "path")?, "path")?;
    let line_num = expect_opt_u32(take_field(&mut map, "line")?, "line")?
        .ok_or_else(|| "line must not be null".to_string())?;
    let style_str = expect_str(take_field(&mut map, "style")?, "style")?;
    let style = match style_str.as_str() {
        "greek" => Style::Greek,
        "latin" => Style::Latin,
        other => return Err(format!("unknown style {other:?}")),
    };
    let text = expect_str(take_field(&mut map, "text")?, "text")?;
    let work = expect_str(take_field(&mut map, "work")?, "work")?;
    let tagged = expect_bool(take_field(&mut map, "tagged")?, "tagged")?;
    let carried = expect_bool(take_field(&mut map, "carried")?, "carried")?;
    let carried_work = expect_opt_str(take_field(&mut map, "carried_work")?, "carried_work")?;
    let chapter = expect_opt_u8_vec(take_field(&mut map, "chapter")?, "chapter")?;
    let through = expect_opt_u8_vec(take_field(&mut map, "through")?, "through")?;
    let section = expect_opt_u8(take_field(&mut map, "section")?, "section")?;
    let last_section = expect_opt_u8(take_field(&mut map, "last_section")?, "last_section")?;
    let start = expect_opt_bekker(take_field(&mut map, "start")?, "start")?;
    let end = expect_opt_bekker(take_field(&mut map, "end")?, "end")?;
    let start_abs = expect_opt_u32(take_field(&mut map, "start_abs")?, "start_abs")?;
    let end_abs = expect_opt_u32(take_field(&mut map, "end_abs")?, "end_abs")?;
    let defect = expect_opt_str(take_field(&mut map, "defect")?, "defect")?;
    if !map.is_empty() {
        return Err(format!(
            "unexpected keys: {:?}",
            map.keys().collect::<Vec<_>>()
        ));
    }
    Ok(Record {
        source,
        path,
        line: line_num,
        style,
        text,
        work,
        tagged,
        carried,
        carried_work,
        chapter,
        through,
        section,
        last_section,
        start,
        end,
        start_abs,
        end_abs,
        defect,
    })
}

fn work_from_key(key: &str) -> Option<Work> {
    Work::ALL.iter().find(|&&w| w.key() == key).copied()
}

fn check_record(rec: &Record) -> Result<(), String> {
    if rec.work == "other" && rec.defect.is_none() {
        // An untagged book.chapter carried from an unrecognised work (e.g. `Met. V.10` -> `V.10`)
        // carries no work marker of its own; every other `other`-work locator (explicit tag or
        // Bekker page outside the seven works) must be refused by `ethica`.
        if rec.carried && rec.start.is_none() {
            return Ok(());
        }
        return match Locus::parse(&rec.text, rec.style) {
            Err(_) => Ok(()),
            Ok(locus) => Err(format!(
                "{}:{}: other-work locator {:?} unexpectedly parsed as {locus:?}",
                rec.path, rec.line, rec.text
            )),
        };
    }

    let carried = rec
        .carried_work
        .as_deref()
        .map(|k| work_from_key(k).ok_or_else(|| format!("unknown carried_work {k:?}")))
        .transpose()?;

    if let Some(defect) = rec.defect.as_deref() {
        let err = match Locus::parse_with_carried(&rec.text, rec.style, carried) {
            Ok(locus) => {
                return Err(format!(
                    "{}:{}: expected defect {defect} for {:?} ({:?}), but ethica parsed {locus:?}",
                    rec.path, rec.line, rec.text, rec.style
                ));
            }
            Err(err) => err,
        };
        let matches = match defect {
            "MALFORMED" => matches!(err, ParseError::Malformed),
            "CHAPTER_FORM" => matches!(err, ParseError::ChapterForm { .. }),
            "TAG_CONTRADICTS_PAGE" => matches!(err, ParseError::TagContradictsPage { .. }),
            "BAD_RANGE" => matches!(err, ParseError::BadRange),
            other => return Err(format!("unexpected defect {other:?}")),
        };
        if !matches {
            return Err(format!(
                "{}:{}: defect mismatch for {:?}: citations.py={defect}, ethica={err:?}",
                rec.path, rec.line, rec.text
            ));
        }
        return Ok(());
    }

    let expected_work =
        work_from_key(&rec.work).ok_or_else(|| format!("unknown work key {:?}", rec.work))?;
    let parsed = Locus::parse_with_carried(&rec.text, rec.style, carried).map_err(|err| {
        format!(
            "{}:{}: ethica failed on {:?} ({:?}, carried={carried:?}): {err:?}",
            rec.path, rec.line, rec.text, rec.style
        )
    })?;

    if parsed.work() != expected_work {
        return Err(format!(
            "{}:{}: work mismatch on {:?}: expected {expected_work:?}, got {:?}",
            rec.path,
            rec.line,
            rec.text,
            parsed.work()
        ));
    }

    // Compare division field by field.
    let actual_div = match parsed.division() {
        None => (None, None, None, None),
        Some(Division::BookChapter(bc)) => (
            Some(vec![bc.book().number(), bc.chapter()]),
            bc.through().map(|t| vec![bc.book().number(), t]),
            None,
            None,
        ),
        Some(Division::Chapter(ch)) => (
            Some(vec![ch.chapter()]),
            ch.through().map(|t| vec![t]),
            None,
            None,
        ),
        Some(Division::Section(sec)) => (
            Some(vec![sec.chapter()]),
            None,
            Some(sec.section()),
            sec.last_section(),
        ),
    };
    let expected_div = (
        rec.chapter.clone(),
        rec.through.clone(),
        rec.section,
        rec.last_section,
    );
    if actual_div != expected_div {
        return Err(format!(
            "{}:{}: division mismatch on {:?}: expected {expected_div:?}, got {actual_div:?}",
            rec.path, rec.line, rec.text
        ));
    }

    // Compare Bekker coordinates and absolute offsets field by field.
    let bekker_to_emitted = |b: Bekker| EmittedBekker {
        page: b.page(),
        column: b.column().as_char(),
        line: b.line().unwrap_or(0),
    };
    let actual_start = parsed.bekker().map(|r| bekker_to_emitted(r.start()));
    let actual_end = parsed.bekker().and_then(|r| r.end()).map(bekker_to_emitted);
    if actual_start != rec.start || actual_end != rec.end {
        return Err(format!(
            "{}:{}: bekker mismatch on {:?}: expected ({:?}, {:?}), got ({actual_start:?}, {actual_end:?})",
            rec.path, rec.line, rec.text, rec.start, rec.end
        ));
    }

    if let (Some(range), Some(first)) = (parsed.bekker(), expected_work.first_page()) {
        let actual_start_abs = range.start().offset_from(first);
        let actual_end_abs = range.end().and_then(|e| e.offset_from(first));
        if actual_start_abs != rec.start_abs || actual_end_abs != rec.end_abs {
            return Err(format!(
                "{}:{}: absolute offset mismatch on {:?}: expected ({:?}, {:?}), got ({actual_start_abs:?}, {actual_end_abs:?})",
                rec.path, rec.line, rec.text, rec.start_abs, rec.end_abs
            ));
        }
    }

    // Round-trip display -> parse in Latin (always) and Greek (when representable).
    let latin_text = parsed.display(Style::Latin).to_string();
    let reparsed_latin = Locus::parse(&latin_text, Style::Latin).map_err(|err| {
        format!(
            "{}:{}: Latin round-trip failed for {:?} -> {latin_text:?}: {err:?}",
            rec.path, rec.line, rec.text
        )
    })?;
    if reparsed_latin != parsed {
        return Err(format!(
            "{}:{}: Latin round-trip value mismatch: {parsed:?} vs {reparsed_latin:?}",
            rec.path, rec.line
        ));
    }

    let is_bare_en_page_only = parsed.work() == Work::EN
        && parsed.division().is_none()
        && parsed.bekker().is_some_and(BekkerRange::is_page_only);
    if !is_bare_en_page_only {
        let greek_text = parsed.display(Style::Greek).to_string();
        let reparsed_greek = Locus::parse(&greek_text, Style::Greek).map_err(|err| {
            format!(
                "{}:{}: Greek round-trip failed for {:?} -> {greek_text:?}: {err:?}",
                rec.path, rec.line, rec.text
            )
        })?;
        if reparsed_greek != parsed {
            return Err(format!(
                "{}:{}: Greek round-trip value mismatch: {parsed:?} vs {reparsed_greek:?}",
                rec.path, rec.line
            ));
        }
    }

    Ok(())
}

fn tail_lines(bytes: &[u8], max_lines: usize) -> String {
    let text = String::from_utf8_lossy(bytes);
    let lines: Vec<&str> = text.lines().collect();
    if lines.len() <= max_lines {
        text.into_owned()
    } else {
        format!(
            "... ({} lines omitted) ...\n{}",
            lines.len() - max_lines,
            lines[lines.len() - max_lines..].join("\n")
        )
    }
}

#[test]
fn differential_agreement_with_citations_py_over_tree_and_probes() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let output = match Command::new("python3")
        .args(["-I", "-B", "crates/ethos-cli/tests/emit_locators.py"])
        .current_dir(&root)
        .output()
    {
        Ok(output) => output,
        Err(err) if err.kind() == ErrorKind::NotFound => {
            eprintln!("python3 not found; skipping differential citation test");
            return;
        }
        Err(err) => panic!("failed to run emit_locators.py: {err}"),
    };
    assert!(
        output.status.success(),
        "emit_locators.py failed:\nstdout:\n{}\nstderr:\n{}",
        tail_lines(&output.stdout, 40),
        tail_lines(&output.stderr, 40)
    );

    let stdout = String::from_utf8(output.stdout).expect("emitter stdout must be UTF-8");
    let mut tree_known = 0usize;
    let mut tree_other = 0usize;
    let mut tree_carried = 0usize;
    let mut probe_ok = 0usize;
    let mut probe_defects = BTreeSet::new();
    let mut works_seen = BTreeSet::new();
    let mut mismatches = Vec::new();

    for (line_no, raw) in stdout.lines().enumerate() {
        let rec = parse_record(raw)
            .unwrap_or_else(|e| panic!("emitter line {}: {e}\n{raw}", line_no + 1));
        if rec.source == "tree" {
            assert!(
                rec.defect.is_none(),
                "tree contains citation failure at {}:{}: {:?}",
                rec.path,
                rec.line,
                rec.defect
            );
            if rec.work == "other" {
                tree_other += 1;
            } else {
                tree_known += 1;
                works_seen.insert(rec.work.clone());
                if rec.carried {
                    tree_carried += 1;
                }
            }
        } else if rec.source == "probe" {
            if let Some(d) = &rec.defect {
                probe_defects.insert(d.clone());
            } else {
                probe_ok += 1;
            }
        } else {
            panic!("unknown emitter source {:?}", rec.source);
        }

        if let Err(msg) = check_record(&rec) {
            mismatches.push(msg);
        }
    }

    assert!(
        mismatches.is_empty(),
        "{} differential mismatches (showing up to 20):\n{}",
        mismatches.len(),
        mismatches
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );

    // Floor assertions so an empty or truncated emitter cannot trivially pass.
    assert!(
        tree_known >= 3500,
        "expected >= 3500 known-work tree locators, got {tree_known}"
    );
    assert!(tree_other > 0, "expected other-work tree locators");
    assert!(
        tree_carried >= 50,
        "expected >= 50 carried-tag tree locators, got {tree_carried}"
    );
    for &work in Work::ALL {
        assert!(
            works_seen.contains(work.key()),
            "missing work {} in tree corpus",
            work.key()
        );
    }
    assert!(
        probe_ok >= 15,
        "expected >= 15 positive probes, got {probe_ok}"
    );
    for expected_defect in [
        "MALFORMED",
        "CHAPTER_FORM",
        "TAG_CONTRADICTS_PAGE",
        "BAD_RANGE",
    ] {
        assert!(
            probe_defects.contains(expected_defect),
            "missing defect class {expected_defect} in probes"
        );
    }
}

#[test]
fn differential_comparator_catches_field_and_defect_mismatches() {
    let mut base = parse_record(
        r#"{"source":"probe","path":"p","line":1,"style":"greek","text":"Πολ. Γ.7 1279a22-b10","work":"Pol.","tagged":true,"carried":false,"carried_work":null,"chapter":[3,7],"through":null,"section":null,"last_section":null,"start":[1279,"a",22],"end":[1279,"b",10],"start_abs":5422,"end_abs":5510,"defect":null}"#,
    )
    .unwrap();
    assert!(check_record(&base).is_ok());

    // Wrong work
    let mut bad_work = base.clone();
    bad_work.work = "EN".to_string();
    assert!(check_record(&bad_work).is_err());

    // Wrong chapter
    let mut bad_chapter = base.clone();
    bad_chapter.chapter = Some(vec![3, 8]);
    assert!(check_record(&bad_chapter).is_err());

    // Wrong Bekker line
    let mut bad_bekker = base.clone();
    bad_bekker.start.as_mut().unwrap().line = 23;
    assert!(check_record(&bad_bekker).is_err());

    // Wrong absolute offset
    let mut bad_abs = base.clone();
    bad_abs.start_abs = Some(5423);
    assert!(check_record(&bad_abs).is_err());

    // Wrong defect expectation on valid input
    base.defect = Some("MALFORMED".to_string());
    assert!(check_record(&base).is_err());

    // Wrong defect kind on failing input
    let wrong_defect = parse_record(
        r#"{"source":"probe","path":"p","line":2,"style":"greek","text":"Πολ. Α.1 1094a1","work":"other","tagged":false,"carried":false,"carried_work":null,"chapter":null,"through":null,"section":null,"last_section":null,"start":null,"end":null,"start_abs":null,"end_abs":null,"defect":"MALFORMED"}"#,
    )
    .unwrap();
    assert!(check_record(&wrong_defect).is_err());
}

#[test]
fn jsonl_parser_handles_escapes_and_rejects_malformed_lines() {
    let map = parse_json_line(r#"{"text":"\u0391\u0392 \"quoted\" \\\\","n":42}"#).unwrap();
    assert_eq!(
        map.get("text"),
        Some(&Json::Str("ΑΒ \"quoted\" \\\\".to_string()))
    );
    assert_eq!(map.get("n"), Some(&Json::Int(42)));
    assert!(parse_json_line("").is_err());
    assert!(parse_json_line("{}").is_ok());
    assert!(parse_json_line(r#"{"a":1} trailing"#).is_err());
    assert!(parse_json_line(r#"{"a":1,"a":2}"#).is_err());
}

// Property tests (parse ∘ display round-trip & order laws) --------------------

fn arb_column() -> impl Strategy<Value = Column> {
    prop_oneof![Just(Column::Left), Just(Column::Right)]
}

fn arb_bekker_in(first: u16, last: u16) -> impl Strategy<Value = Bekker> {
    (first..=last, arb_column(), prop::option::of(1u8..=99u8))
        .prop_map(|(page, col, line)| Bekker::new(page, col, line).unwrap())
}

fn arb_bekker_range_in(first: u16, last: u16) -> impl Strategy<Value = BekkerRange> {
    let has_line = any::<bool>();
    has_line.prop_flat_map(move |with_line| {
        let point_strat = if with_line {
            (first..=last, arb_column(), 1u8..=99u8)
                .prop_map(|(p, c, l)| Bekker::new(p, c, Some(l)).unwrap())
                .boxed()
        } else {
            (first..=last, arb_column())
                .prop_map(|(p, c)| Bekker::new(p, c, None).unwrap())
                .boxed()
        };
        (point_strat.clone(), prop::option::of(point_strat)).prop_map(|(a, opt_b)| match opt_b {
            None => BekkerRange::point(a),
            Some(b) => {
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                BekkerRange::range(lo, hi).unwrap_or_else(|_| BekkerRange::point(lo))
            }
        })
    })
}

fn arb_book_chapter() -> impl Strategy<Value = Division> {
    (1u8..=10u8, 1u8..=99u8, prop::option::of(1u8..=99u8)).prop_map(|(book, ch, opt_end)| {
        let book = Book::new(book).unwrap();
        let bc = match opt_end {
            Some(end) if end > ch => BookChapter::range(book, ch, end).unwrap(),
            _ => BookChapter::new(book, ch).unwrap(),
        };
        Division::BookChapter(bc)
    })
}

fn arb_chapter() -> impl Strategy<Value = Division> {
    (1u8..=99u8, prop::option::of(1u8..=99u8)).prop_map(|(ch, opt_end)| {
        let c = match opt_end {
            Some(end) if end > ch => Chapter::range(ch, end).unwrap(),
            _ => Chapter::new(ch).unwrap(),
        };
        Division::Chapter(c)
    })
}

fn arb_section() -> impl Strategy<Value = Division> {
    (1u8..=99u8, 1u8..=99u8, prop::option::of(1u8..=99u8)).prop_map(|(ch, sec, opt_end)| {
        let s = match opt_end {
            Some(end) if end > sec => Section::range(ch, sec, end).unwrap(),
            _ => Section::new(ch, sec).unwrap(),
        };
        Division::Section(s)
    })
}

fn arb_work() -> impl Strategy<Value = Work> {
    prop::sample::select(Work::ALL)
}

fn arb_locus() -> impl Strategy<Value = Locus> {
    arb_work().prop_flat_map(|work| {
        let div_strat = if work.has_books() {
            arb_book_chapter().boxed()
        } else if work.has_sections() {
            prop_oneof![arb_chapter(), arb_section()].boxed()
        } else {
            arb_chapter().boxed()
        };
        match work.pages() {
            None => div_strat
                .prop_map(move |div| Locus::new(work, Some(div), None).unwrap())
                .boxed(),
            Some((first, last)) => {
                let bekker_strat = arb_bekker_range_in(first, last).boxed();
                prop_oneof![
                    div_strat
                        .clone()
                        .prop_map(move |div| Locus::new(work, Some(div), None).unwrap()),
                    bekker_strat
                        .clone()
                        .prop_map(move |b| Locus::new(work, None, Some(b)).unwrap()),
                    (div_strat, bekker_strat).prop_map(move |(div, b)| Locus::new(
                        work,
                        Some(div),
                        Some(b)
                    )
                    .unwrap()),
                ]
                .boxed()
            }
        }
    })
}

proptest! {
    #![proptest_config(ProptestConfig {
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn bekker_display_parse_round_trip(b in arb_bekker_in(10, 9999)) {
        let rendered = b.to_string();
        prop_assert_eq!(Bekker::parse(&rendered), Ok(b));
        prop_assert_eq!(rendered.parse::<Bekker>(), Ok(b));
    }

    #[test]
    fn bekker_order_matches_offset_from(
        first in 10u16..=2000u16,
        a in arb_bekker_in(2000, 3000),
        b in arb_bekker_in(2000, 3000),
    ) {
        prop_assert_eq!(a.cmp(&b), a.position().cmp(&b.position()));
        prop_assert_eq!(a.cmp(&b), a.offset_from(first).cmp(&b.offset_from(first)));
        prop_assert_eq!(a == b, a.position() == b.position());
    }

    #[test]
    fn bekker_range_display_parse_round_trip(range in arb_bekker_range_in(10, 9999)) {
        let rendered = range.to_string();
        prop_assert_eq!(BekkerRange::parse(&rendered), Ok(range));
        let with_en_dash = rendered.replace('-', "–");
        prop_assert_eq!(BekkerRange::parse(&with_en_dash), Ok(range));
    }

    #[test]
    fn locus_display_parse_round_trip_both_styles(locus in arb_locus()) {
        // Latin style always round-trips every valid Locus.
        let latin = locus.display(Style::Latin).to_string();
        prop_assert_eq!(Locus::parse(&latin, Style::Latin), Ok(locus));

        // Greek style round-trips every Locus except bare page-only EN without division.
        let greek = locus.display(Style::Greek).to_string();
        let bare_en_page_only = locus.work() == Work::EN
            && locus.division().is_none()
            && locus.bekker().is_some_and(BekkerRange::is_page_only);
        if bare_en_page_only {
            prop_assert_eq!(Locus::parse(&greek, Style::Greek), Err(ParseError::Malformed));
        } else {
            prop_assert_eq!(Locus::parse(&greek, Style::Greek), Ok(locus));
        }
    }

    #[test]
    fn locus_total_order_laws(a in arb_locus(), b in arb_locus(), c in arb_locus()) {
        prop_assert_eq!(a.cmp(&a), std::cmp::Ordering::Equal);
        prop_assert_eq!(a.cmp(&b), b.cmp(&a).reverse());
        prop_assert_eq!(a.cmp(&b) == std::cmp::Ordering::Equal, a == b);
        if a <= b && b <= c {
            prop_assert!(a <= c);
        }
    }

    #[test]
    fn arbitrary_input_never_panics_and_valid_results_round_trip(s in "\\PC{0,32}") {
        let _ = Bekker::parse(&s);
        let _ = BekkerRange::parse(&s);
        for style in [Style::Greek, Style::Latin] {
            if let Ok(locus) = Locus::parse(&s, style) {
                let latin = locus.display(Style::Latin).to_string();
                prop_assert_eq!(Locus::parse(&latin, Style::Latin), Ok(locus));
            }
        }
    }

    #[test]
    fn bekker_range_overlap_and_containment_laws(
        a in arb_bekker_range_in(1094, 1181),
        b in arb_bekker_range_in(1094, 1181),
        c in arb_bekker_range_in(1094, 1181),
    ) {
        prop_assert!(a.overlaps(a));
        prop_assert!(a.contains(a));
        prop_assert_eq!(a.overlaps(b), b.overlaps(a));
        if a.contains(b) {
            prop_assert!(a.overlaps(b));
        }
        if a.contains(b) && b.contains(c) {
            prop_assert!(a.contains(c));
        }
    }

    #[test]
    fn locus_overlap_laws(a in arb_locus(), b in arb_locus()) {
        prop_assert_eq!(a.overlaps(a), Some(true));
        prop_assert_eq!(a.overlaps(b), b.overlaps(a));
        if a.work() != b.work() {
            prop_assert_eq!(a.overlaps(b), Some(false));
        }
    }
}
