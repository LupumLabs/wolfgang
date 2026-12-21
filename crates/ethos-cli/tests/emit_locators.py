#!/usr/bin/env python3
"""Test-only read-only JSONL emitter of every locator proofs/citations.py parses.

Scans only git-tracked source files (the same default scope as proofs/citations.py,
with zero untracked inputs) and evaluates a fixed probe table of positive edge cases
and typed defects through citations.py itself, printing one JSON object per line to
stdout for differential comparison against `ethica::Locus`.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "proofs"))

import citations as c  # noqa: E402


# Curated probe cases evaluated live through citations.py: (style, group_text, carried_list)
# When carried_list is True, group_text holds a two-item list and the second locator is emitted.
PROBES: tuple[tuple[c.Style, str, bool], ...] = (
    # Positive edge forms
    (c.Style.LATIN, "EN 1119b-1122a", False),
    (c.Style.LATIN, "IV.7 1127a-1127b", False),
    (c.Style.LATIN, "IV.7 1127a-b", False),
    (c.Style.LATIN, "IV.7 1127a1-1127b2", False),
    (c.Style.GREEK, "Β.1 1103b5-5", False),
    (c.Style.GREEK, "Πολ. 1275a", False),
    (c.Style.GREEK, "26 1462a", False),
    (c.Style.GREEK, "Ἀθ. Πολ. 43", False),
    (c.Style.GREEK, "Ἀθ. Πολ. 42-43", False),
    (c.Style.GREEK, "Ἀθ. Πολ. 42.2-3", False),
    (c.Style.GREEK, "Ποιητ. 1-6", False),
    (c.Style.GREEK, "Β.1 1103b1–5", False),
    (c.Style.LATIN, "Pol. III.7, 1279a22–b10", False),
    # Carried-tag list probes (emit second item)
    (c.Style.GREEK, "Τοπ. Α.10, Θ.1", True),
    (c.Style.LATIN, "Ath. Pol. 42.2, 43.4", True),
    (c.Style.GREEK, "Πολ. Β.8 1269a14, Β.1 1103b2", True),
    # TAG_CONTRADICTS_PAGE (including combined with descending Bekker range)
    (c.Style.GREEK, "Πολ. Α.1 1094a1", False),
    (c.Style.GREEK, "Ποιητ. Α.1 1094a1", False),
    (c.Style.GREEK, "Φυσ. Α.1 1094a1", False),
    (c.Style.LATIN, "Rhet. I.1 1094a1", False),
    (c.Style.LATIN, "Top. I.1 1275a1", False),
    (c.Style.LATIN, "Pol. I.1 1103b5-1", False),
    (c.Style.GREEK, "Πολ. Α.1 1103b5-1", False),
    # CHAPTER_FORM (including combined with descending Bekker range)
    (c.Style.GREEK, "Ποιητ. Α.1 1447a1", False),
    (c.Style.GREEK, "Α.1 1447a10", False),
    (c.Style.GREEK, "Πολ. 3 1275a7", False),
    (c.Style.GREEK, "Ἀθ. Πολ. Α.1", False),
    (c.Style.GREEK, "Ῥητ. 2.3 1356a1", False),
    (c.Style.GREEK, "Ποιητ. 1.2", False),
    (c.Style.LATIN, "Poet. I.1 1447a1", False),
    (c.Style.LATIN, "Poet. I.1 1447a5-1", False),
    (c.Style.GREEK, "Ποιητ. Α.1 1447a5-1", False),
    (c.Style.GREEK, "Α.1 1447a5-1", False),
    # BAD_RANGE (end.absolute < start.absolute)
    (c.Style.GREEK, "Β.1 1103b5-1", False),
    (c.Style.GREEK, "Β.1 1103b1-a5", False),
    (c.Style.GREEK, "Β.1 1110a1-1109b30", False),
    (c.Style.LATIN, "IV.1, 1122a-1119b", False),
    # MALFORMED
    (c.Style.GREEK, "1103b", False),
    (c.Style.LATIN, "1119b-1122a", False),
    (c.Style.GREEK, "Β.100 1103b1", False),
    (c.Style.GREEK, "Β.0 1103b1", False),
    (c.Style.GREEK, "Β.1 1103b0", False),
    (c.Style.GREEK, "Β.1 1103b01", False),
    (c.Style.GREEK, "Β.1 1103b100", False),
    (c.Style.GREEK, "Β.1 1103b1-", False),
    (c.Style.GREEK, "Β.1 1103b1-999", False),
    (c.Style.GREEK, "Β.1.1 1103b1-5", False),
    (c.Style.LATIN, "EN II.1.1 1103b1-5", False),
    (c.Style.GREEK, "Β.4-2", False),
    (c.Style.GREEK, "Β.4-4", False),
    (c.Style.GREEK, "Ἀθ. Πολ. 42.3-2", False),
    (c.Style.GREEK, "Ἀθ. Πολ. 42.3-3", False),
    (c.Style.LATIN, "IV.7 1127a-1127a", False),
    (c.Style.LATIN, "IV.7 1127a1-1127a2", False),
    (c.Style.LATIN, "IV.7 1127a1-a2", False),
    (c.Style.LATIN, "IV.7 1127a1-b", False),
    (c.Style.LATIN, "IV.7 1127a-b1", False),
    (c.Style.GREEK, "Β.1  1103b1-5", False),
    (c.Style.GREEK, "Β.1 1103b1 - 5", False),
    (c.Style.GREEK, "IΒ.1 1103b1-5", False),
    (c.Style.GREEK, "Πολ., Γ.1 1275a7-8", False),
    (c.Style.GREEK, "26 1103b1", False),
)


def encode_locator(
    source: str,
    path: str,
    line: int,
    style: c.Style,
    loc: c.Locator,
    carried_context: str | None = None,
    defect: str | None = None,
) -> dict:
    match = c._PATTERNS[style].fullmatch(loc.text)
    has_explicit_tag = bool(match and match.group("tag"))
    carried = loc.tagged and not has_explicit_tag
    carried_work = carried_context if carried_context is not None else (loc.work.key if carried else None)
    first_page = loc.work.pages[0] if loc.work.pages else None
    start_abs = loc.start.absolute(first_page) if (loc.start and first_page is not None) else None
    end_abs = loc.end.absolute(first_page) if (loc.end and first_page is not None) else None
    return {
        "source": source,
        "path": path,
        "line": line,
        "style": style.value,
        "text": loc.text,
        "work": loc.work.key,
        "tagged": loc.tagged,
        "carried": carried,
        "carried_work": carried_work,
        "chapter": list(loc.chapter) if loc.chapter else None,
        "through": list(loc.through) if loc.through else None,
        "section": loc.section,
        "last_section": loc.last_section,
        "start": [loc.start.page, loc.start.column, loc.start.line] if loc.start else None,
        "end": [loc.end.page, loc.end.column, loc.end.line] if loc.end else None,
        "start_abs": start_abs,
        "end_abs": end_abs,
        "defect": defect,
    }


def emit_tree(root: Path) -> list[dict]:
    records: list[dict] = []
    for path in c.source_files(root):
        text = (root / path).read_text(encoding="utf-8")
        for para in c.paragraphs(path, text):
            found, failures = c.parse(para)
            for cited in found:
                records.append(encode_locator("tree", path, cited.line, para.style, cited.locator))
            for failure in failures:
                records.append(
                    encode_locator(
                        "tree",
                        path,
                        failure.citation.line,
                        para.style,
                        failure.citation.locator,
                        defect=failure.reason.name,
                    )
                )
    return records


def emit_probes() -> list[dict]:
    texts = c.load_texts()
    records: list[dict] = []
    for index, (style, group_text, carried_list) in enumerate(PROBES, 1):
        para = c.Paragraph("probe", style, f"({group_text})", ((0, index),))
        found, failures = c.parse(para)
        if carried_list:
            if len(found) != 2 or failures:
                raise RuntimeError(f"carried probe {group_text!r} expected 2 locators, got {len(found)} / {failures}")
            first_work = found[0].locator.work.key
            records.append(
                encode_locator("probe", "probe", index, style, found[1].locator, carried_context=first_work)
            )
            continue
        if failures:
            if len(failures) != 1 or found:
                raise RuntimeError(f"probe {group_text!r} expected 1 failure and 0 found, got {len(failures)} / {len(found)}")
            failure = failures[0]
            # Use the raw probe text because parse() wraps malformed groups in parentheses.
            raw = c.Locator(c.OTHER, False, None, None, None, None, group_text)
            records.append(encode_locator("probe", "probe", index, style, raw, defect=failure.reason.name))
            continue
        if len(found) != 1:
            raise RuntimeError(f"probe {group_text!r} expected 1 locator, got {len(found)}")
        cited = found[0]
        outcome = c.check(cited, texts)
        defect = (
            outcome.failure.reason.name
            if outcome.failure is not None and outcome.failure.reason is c.Reason.BAD_RANGE
            else None
        )
        records.append(encode_locator("probe", "probe", index, style, cited.locator, defect=defect))
    return records


def main() -> int:
    for record in emit_tree(ROOT):
        print(json.dumps(record, ensure_ascii=False))
    for record in emit_probes():
        print(json.dumps(record, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
