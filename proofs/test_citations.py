"""The citation checker parses every house form and matches only what is printed."""

from pathlib import Path
import hashlib
import json
import re
import sys
import tempfile
import unittest
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import citations as c  # noqa: E402


def paragraph(text, style=c.Style.GREEK, path="x.rs"):
    return c.Paragraph(path, style, text, ((0, 1),))


def parse(text, style=c.Style.GREEK):
    return c.parse(paragraph(text, style))


def locators(text, style=c.Style.GREEK):
    return [parsed.locator for parsed in c.parse_locators(text, style)]


def locus(text):
    page, column, line = re.fullmatch(r"(\d+)([ab])(\d*)", text).groups()
    return c.Locus(int(page), column, int(line or 0))


def text_of(work, rows):
    return c.Text(work, [c.Row(chapter, key, line) for chapter, key, line in rows])


# A two-chapter EN fixture spanning a page break, with a block split across chapters.
FIXTURE = [
    ((2, 1), "1103a30", "ἀλλʼ ἀνάπαλιν ἔχοντες ἐχρησάμεθα"),
    ((2, 1), "1103b1", "οὕτω δὴ καὶ τὰ μὲν δίκαια πράττοντες δίκαιοι γινόμεθα· οἱ γὰρ νομοθέται τοὺς πολίτας "
                       "ἐθίζοντες ποιοῦσιν ἀγαθούς,"),
    ((2, 1), "1103b5", "τοῦτʼ ἐστίν, ὅσοι δὲ μὴ εὖ αὐτὸ ποιοῦσιν ἁμαρτάνουσιν"),
    ((2, 1), "1103b10", "καὶ ἐπὶ τῶν ἀρετῶν"),
    ((2, 2), "1103b10", "ἐπεὶ οὖν ἡ παροῦσα πραγματεία οὐ θεωρίας ἕνεκά ἐστιν"),
    ((2, 2), "1103b15", "ἀλλʼ ἵνʼ ἀγαθοὶ γενώμεθα"),
]


def citation(locator_text, quote=None):
    found, failures = parse(f"«{quote}» ({locator_text})" if quote else f"({locator_text})")
    assert not failures, failures
    return found[0]


class Normalization(unittest.TestCase):
    def test_nfc_and_decomposed_input_agree(self):
        composed, decomposed = "\u1f00\u03c1\u03b5\u03c4\u03ae", "\u03b1\u0313\u03c1\u03b5\u03c4\u03b7\u0301"
        self.assertEqual(c.normalize(composed), c.normalize(decomposed))

    def test_grave_folds_to_acute(self):
        self.assertEqual(c.normalize("ἀρετὴ καὶ"), c.normalize("ἀρετή καί"))
        self.assertEqual(c.normalize("ὶ"), c.normalize("ί"))

    def test_elision_marks_agree(self):
        forms = ["δʼ ἐστὶ", "δ' ἐστὶ", "δ’ ἐστὶ", "δ᾽ ἐστὶ", "δ ἐστὶ"]
        self.assertEqual(len({c.normalize(form) for form in forms}), 1)

    def test_casefold_and_final_sigma(self):
        self.assertEqual(c.normalize("Εἰς ΛΟΓΟΣ"), c.normalize("εἰς λόγος".replace("ό", "ο")))

    def test_punctuation_and_editorial_signs_vanish(self):
        for sign in ".,·;:!?«»()[]⟨⟩†\u0387\u037e\u2013\u2014":
            self.assertEqual(c.normalize(f"ἀρετή{sign} καί"), c.normalize("ἀρετή καί"), sign)
            self.assertEqual(c.normalize(f"ἀρετή{sign}καί"), c.normalize("ἀρετή καί"), sign)

    def test_whitespace_collapses(self):
        self.assertEqual(c.normalize("  ἀρετή \n\t καί "), c.normalize("ἀρετή καί"))

    def test_ellipsis_splits_into_ordered_fragments(self):
        self.assertEqual(c.fragments("οἱ γὰρ … ποιοῦσιν"), (c.normalize("οἱ γὰρ"), c.normalize("ποιοῦσιν")))
        self.assertEqual(c.fragments("… ποιοῦσιν …"), (c.normalize("ποιοῦσιν"),))


class Matching(unittest.TestCase):
    def setUp(self):
        self.texts = {c.EN: text_of(c.EN, FIXTURE)}

    def status(self, locator_text, quote=None):
        return c.check(citation(locator_text, quote), self.texts)

    def test_quote_as_printed_passes(self):
        outcome = self.status("Β.1 1103b1-5", "οἱ γὰρ νομοθέται τοὺς πολίτας ἐθίζοντες ποιοῦσιν ἀγαθούς")
        self.assertEqual(outcome.status, c.Status.LINES)

    def test_dropped_particle_fails(self):
        outcome = self.status("Β.1 1103b1-5", "οἱ νομοθέται τοὺς πολίτας ἐθίζοντες ποιοῦσιν ἀγαθούς")
        self.assertEqual(outcome.failure.reason, c.Reason.QUOTE_ABSENT)
        self.assertIn("1103b1", outcome.failure.nearest)

    def test_ellipsis_bridges_only_in_order(self):
        self.assertIsNone(self.status("Β.1 1103b1", "οἱ γὰρ … ποιοῦσιν ἀγαθούς").failure)
        self.assertEqual(self.status("Β.1 1103b1", "ποιοῦσιν ἀγαθούς … οἱ γὰρ").failure.reason,
                         c.Reason.QUOTE_ABSENT)

    def test_partial_word_is_not_a_quote(self):
        self.assertEqual(self.status("Β.1 1103b1", "νομοθέ").failure.reason, c.Reason.QUOTE_ABSENT)

    def test_widening_reaches_four_lines_back_across_the_page(self):
        self.assertIsNone(self.status("Β.1 1103b2", "ἀλλʼ ἀνάπαλιν").failure)
        self.assertEqual(self.status("Β.1 1103b9", "ἀλλʼ ἀνάπαλιν").failure.reason, c.Reason.QUOTE_ELSEWHERE)

    def test_widening_covers_every_block_within_four_lines(self):
        rows = [((9,), "1452a1", "πολλάκις διαστρέφειν"), ((9,), "1452a2", "β γ"), ((9,), "1452a5", "δ ε"),
                ((9,), "1452a10", "ζ η")]
        texts = {c.POET: text_of(c.POET, rows)}
        for cited, quote in (("1452a5", "πολλάκις διαστρέφειν"), ("1452a1", "δ ε"), ("1452a2", "δ ε")):
            outcome = c.check(citation(f"Ποιητ. 9 {cited}", quote), texts)
            self.assertIsNone(outcome.failure, (cited, quote))
        self.assertEqual(c.check(citation("Ποιητ. 9 1452a10", "πολλάκις διαστρέφειν"), texts).failure.reason,
                         c.Reason.QUOTE_ELSEWHERE)
        live = c.load_texts()
        for cited in ("1452a5", "1452a1"):
            self.assertIsNone(c.check(citation(f"Ποιητ. 9 {cited}", "πολλάκις διαστρέφειν"), live).failure)

    def test_excerpts_sharing_a_locator_are_all_claims(self):
        found, _ = c.parse(paragraph("«οἱ γὰρ νομοθέται» and «ἐθίζοντες» (II.1 1103b1-5)", c.Style.LATIN))
        self.assertEqual({cited.quote for cited in found}, {"ἐθίζοντες", "οἱ γὰρ νομοθέται"})
        self.assertTrue(all(c.check(cited, self.texts).failure is None for cited in found))
        found, _ = c.parse(paragraph("calls them «οἱ νομοθέται» against «ἐθίζοντες» (II.1 1103b1-5)", c.Style.LATIN))
        reasons = sorted(str(c.check(cited, self.texts).failure and c.check(cited, self.texts).failure.reason)
                         for cited in found)
        self.assertEqual(reasons, ["None", str(c.Reason.QUOTE_ABSENT)])
        found, _ = c.parse(paragraph("«οἱ νομοθέται», a long aside of many words here, «ἐθίζοντες» (II.1 1103b1)",
                                     c.Style.LATIN))
        self.assertEqual([cited.quote for cited in found], ["ἐθίζοντες"])

    def test_cross_page_range_reaches_the_next_page(self):
        self.assertIsNone(self.status("Β.1 1103a30-b2", "οὕτω δὴ καὶ").failure)

    def test_bare_bekker_resolves_by_page(self):
        outcome = self.status("1103b5", "ὅσοι δὲ μὴ εὖ")
        self.assertIs(outcome.citation.locator.work, c.EN)
        self.assertIsNone(outcome.failure)

    def test_adjacent_chapter_passes_and_distant_fails(self):
        self.assertIsNone(self.status("Β.2 1103b1").failure)
        self.assertIsNone(self.status("Β.1 1103b15").failure)
        self.assertEqual(self.status("Β.4 1103b1").failure.reason, c.Reason.UNKNOWN_CHAPTER)
        texts = {c.EN: text_of(c.EN, [((2, 1), "1103b1", "α"), ((2, 2), "1103b5", "β"), ((2, 3), "1103b10", "γ")])}
        self.assertIsNone(c.check(citation("Β.2 1103b1"), texts).failure)
        self.assertEqual(c.check(citation("Β.3 1103b1"), texts).failure.reason, c.Reason.CHAPTER_MISMATCH)

    def test_adjacency_stays_within_a_book(self):
        self.assertTrue(c._adjacent((6, 1), {(6, 2)}))
        self.assertTrue(c._adjacent((6, 2), {(6, 2)}))
        self.assertFalse(c._adjacent((6, 1), {(6, 3)}))
        self.assertFalse(c._adjacent((1, 13), {(2, 1)}))

    def test_block_split_across_chapters_belongs_to_both(self):
        self.assertEqual(self.texts[c.EN].chapters_at(locus("1103b10").absolute(1094)), {(2, 1), (2, 2)})

    def test_page_only_locus_checks_its_chapter(self):
        self.assertIsNone(self.status("Β.1 1103b").failure)
        self.assertIsNone(self.status("Β.2 1103b").failure)
        self.assertEqual(self.status("Β.4 1103a").failure.reason, c.Reason.UNKNOWN_CHAPTER)
        texts = {c.EN: text_of(c.EN, [((1, 1), "1094a1", "πᾶσα τέχνη"), ((2, 1), "1103a14", "διττῆς δὲ")])}
        self.assertIsNone(c.check(citation("Α.1 1094a", "πᾶσα τέχνη"), texts).failure)
        self.assertEqual(c.check(citation("Β.1 1094a", "πᾶσα τέχνη"), texts).failure.reason,
                         c.Reason.CHAPTER_MISMATCH)

    def test_committed_cache_page_only_chapter(self):
        texts = c.load_texts()
        self.assertIsNone(c.check(citation("Α.1 1094a", "πᾶσα τέχνη"), texts).failure)
        self.assertEqual(c.check(citation("Β.1 1094a", "πᾶσα τέχνη"), texts).failure.reason,
                         c.Reason.CHAPTER_MISMATCH)

    def test_missing_page_and_line_fail(self):
        self.assertEqual(self.status("Β.1 1104a1").failure.reason, c.Reason.UNKNOWN_PAGE)
        self.assertEqual(self.status("Β.1 1103a20").failure.reason, c.Reason.UNKNOWN_LINE)
        self.assertEqual(self.status("Β.1 1103b5-1").failure.reason, c.Reason.BAD_RANGE)

    def test_chapter_only_claim_checks_the_chapter(self):
        self.assertEqual(self.status("Β.2", "ἀγαθοὶ γενώμεθα").status, c.Status.CHAPTER)
        self.assertEqual(self.status("Β.1", "ἀγαθοὶ γενώμεθα").failure.reason, c.Reason.QUOTE_ELSEWHERE)

    def test_a_later_locator_in_the_parenthesis_may_hold_the_quote(self):
        self.assertIsNone(self.status("Β.2 1103b15, 1103b1", "οἱ γὰρ νομοθέται").failure)

    def test_quote_may_run_across_a_chapter_break(self):
        self.assertIsNone(self.status("Β.1 1103b10", "καὶ ἐπὶ τῶν ἀρετῶν ἐπεὶ οὖν ἡ παροῦσα").failure)
        self.assertIsNone(self.status("Β.1 1103b10-15", "ἀρετῶν … ἀγαθοὶ γενώμεθα").failure)
        self.assertEqual(self.status("Β.1 1103b10", "ἀρετῶν … ἀγαθοὶ γενώμεθα").failure.reason,
                         c.Reason.QUOTE_ELSEWHERE)

    def test_section_bounds_the_quote(self):
        texts = {c.ATHPOL: text_of(c.ATHPOL, [((43,), "1", "τὰ μὲν οὖν"), ((43,), "4", "μίαν μὲν κυρίαν")])}
        self.assertIsNone(c.check(citation("Ἀθ. Πολ. 43.4", "μίαν μὲν κυρίαν"), texts).failure)
        self.assertEqual(c.check(citation("Ἀθ. Πολ. 43.1", "μίαν μὲν κυρίαν"), texts).failure.reason,
                         c.Reason.QUOTE_ELSEWHERE)
        self.assertEqual(c.check(citation("Ἀθ. Πολ. 43.2"), texts).failure.reason, c.Reason.UNKNOWN_SECTION)

    def test_whitespace_never_weakens_a_claim(self):
        for written in ("«οἱ νομοθέται» (Β.1 1103b1-5)", "«οἱ νομοθέται»(Β.1 1103b1-5)",
                        "«οἱ νομοθέται» (Β.1, 1103b1-5; ὄνομα)"):
            [cited], failures = parse(written)
            self.assertEqual(failures, [], written)
            self.assertEqual((cited.locator.chapter, str(cited.locator.start), str(cited.locator.end)),
                             ((2, 1), "1103b1", "1103b5"), written)
            self.assertEqual(c.check(cited, self.texts).failure.reason, c.Reason.QUOTE_ABSENT, written)
        for written in ("«οἱ νομοθέται»  (Β.1  1103b1-5)", "«οἱ νομοθέται» ( Β.1 1103b1-5 )",
                        "«οἱ νομοθέται»   (Β.1, 1103b1-5; ὄνομα)",
                        "«οἱ νομοθέται» (Β.1 1103b1 - 5)", "«οἱ νομοθέται»\t(Β.1\t1103b1-5; ὄνομα)"):
            found, failures = parse(written)
            self.assertEqual([cited.kind for cited in found if cited.quote], [], written)
            self.assertIn(c.Reason.MALFORMED, [failure.reason for failure in failures], written)
            self.assertIn("οἱ νομοθέται", [failure.citation.quote for failure in failures], written)

    def test_a_page_alone_in_a_chapter_only_text_is_unchecked(self):
        texts = {c.TOP: text_of(c.TOP, [((1, 1), "-", "ἔνδοξα δὲ τὰ δοκοῦντα"), ((8, 2), "-", "ἐρώτημα ποιεῖν")])}
        self.assertEqual(c.check(citation("Τοπ. 100b21", "ἐρώτημα ποιεῖν"), texts).status, c.Status.UNCHECKED)
        self.assertEqual(c.check(citation("Τοπ. Α.1 100b21", "ἐρώτημα ποιεῖν"), texts).failure.reason,
                         c.Reason.QUOTE_ELSEWHERE)

    def test_ranges_are_checked_at_both_ends(self):
        self.assertIsNone(self.status("Β.1-2", "ἀγαθοὶ γενώμεθα").failure)
        self.assertEqual(self.status("Β.1-3").failure.reason, c.Reason.UNKNOWN_CHAPTER)
        texts = {c.ATHPOL: text_of(c.ATHPOL, [((42,), "2", "α"), ((42,), "3", "σωφρονιστάς"), ((42,), "4", "β")])}
        self.assertIsNone(c.check(citation("Ἀθ. Πολ. 42.2-3", "σωφρονιστάς"), texts).failure)
        self.assertEqual(c.check(citation("Ἀθ. Πολ. 42.2-5"), texts).failure.reason, c.Reason.UNKNOWN_SECTION)

    def test_alternatives_are_read_against_their_own_work(self):
        texts = {c.EN: text_of(c.EN, [((1, 1), "1094a1", "πᾶσα τέχνη")]),
                 c.POL: text_of(c.POL, [((1, 1), "1252a1", "ἐπειδὴ πᾶσαν πόλιν")])}
        for written in ("Πολ. Α.1, Α.1 1094a1", "Α.1 1094a1, Πολ. Α.1"):
            self.assertIsNone(c.check(citation(written, "πᾶσα τέχνη"), texts).failure, written)
        self.assertEqual(c.check(citation("Πολ. Α.1, Α.1 1094a1", "ἄλλο τι"), texts).failure.reason,
                         c.Reason.QUOTE_ABSENT)
        live = c.load_texts()
        self.assertIsNone(c.check(citation("Πολ. Α.1, Α.1 1094a1", "πᾶσα τέχνη"), live).failure)
        self.assertIsNone(c.check(citation("Φυσ. Η.2, Α.1 1094a1", "πᾶσα τέχνη"), live).failure)

    def test_uncached_work_is_unchecked(self):
        self.assertEqual(self.status("Φυσ. Η.2", "ἕλξις").status, c.Status.UNCHECKED)


class Parsing(unittest.TestCase):
    def test_greek_book_chapter_and_bekker(self):
        [found] = locators("ὡς δηλοῦται (Ε.8 1135b11).")
        self.assertEqual((found.work, found.chapter, found.start), (c.EN, (5, 8), locus("1135b11")))

    def test_roman_book_chapter_and_bekker(self):
        [found] = locators("as II.9 1109b4 says", c.Style.LATIN)
        self.assertEqual((found.work, found.chapter, found.start), (c.EN, (2, 9), locus("1109b4")))

    def test_ranges(self):
        cases = {"1112a15-17": ("1112a15", "1112a17"), "1178a34-b1": ("1178a34", "1178b1"),
                 "1109b30-1110b17": ("1109b30", "1110b17"), "1112b25–26": ("1112b25", "1112b26")}
        for written, (start, end) in cases.items():
            [found] = locators(f"({written})")
            self.assertEqual((found.start, found.end), (locus(start), locus(end)), written)

    def test_chapter_comma_bekker_is_one_locator(self):
        [found] = locators("Pol. I.13, 1260b5-7", c.Style.LATIN)
        self.assertEqual((found.work, found.chapter, found.start), (c.POL, (1, 13), locus("1260b5")))

    def test_greek_work_tags(self):
        cases = {"Πολ. Γ.1 1275a7-8": c.POL, "Ῥητ. Α.2 1357b4": c.RHET, "Τοπ. Α.1 100b21": c.TOP,
                 "Φυσ. Η.2": c.PHYS, "Ποιητ. 26 1462a17-18": c.POET, "Ἀθ. Πολ. 43.4": c.ATHPOL,
                 "Πλάτ. 145b": c.OTHER}
        for written, work in cases.items():
            self.assertIs(locators(f"({written})")[0].work, work, written)

    def test_latin_work_tags_and_titles(self):
        cases = {"Pol. IV.14 1298a3-9": c.POL, "Rhet. I.15 1376a12-14": c.RHET, "Top. VIII.2": c.TOP,
                 "Phys. VII.2": c.PHYS, "Poet. 26 1462a12": c.POET, "Ath. Pol. 54.5": c.ATHPOL,
                 "_Rhetoric_ I.15": c.RHET, "_De Anima_ III.3, 428a1-2": c.OTHER, "NE II.1 1103a14": c.EN,
                 "Int. 5, 17a17-21": c.OTHER, "APr. II.26": c.OTHER}
        for written, work in cases.items():
            self.assertIs(locators(written, c.Style.LATIN)[0].work, work, written)

    def test_athenaion_politeia_is_not_the_politics(self):
        [found] = locators("τῆς Ἀθ. Πολ. 43.4 ἡ τεταγμένη")
        self.assertEqual((found.work, found.chapter, found.section), (c.ATHPOL, (43,), 4))

    def test_poetics_chapter_with_or_without_tag(self):
        for written in ("Ποιητ. 26 1462a17-18", "26 1462a17-18"):
            [found] = locators(f"({written})")
            self.assertEqual((found.work, found.chapter), (c.POET, (26,)), written)

    def test_untagged_page_resolves_to_its_work(self):
        self.assertIs(locators("(Γ.1 1275a22)")[0].work, c.POL)
        self.assertIs(locators("(11a2-5)")[0].work, c.OTHER)

    def test_page_range_resolution(self):
        cases = {1094: c.EN, 1181: c.EN, 1252: c.POL, 1342: c.POL, 1354: c.RHET, 1420: c.RHET,
                 1447: c.POET, 1462: c.POET, 100: c.TOP, 164: c.TOP, 184: c.PHYS, 267: c.PHYS,
                 1222: None, 1182: None, 99: None}
        for page, work in cases.items():
            self.assertIs(c.resolve_page(page), work, page)

    def test_tag_contradicting_the_page_fails(self):
        _, failures = parse("«πᾶσα τέχνη» (Πολ. Α.1 1094a1)")
        self.assertEqual([failure.reason for failure in failures], [c.Reason.TAG_CONTRADICTS_PAGE])

    def test_tag_carries_across_a_list_of_chapters_only(self):
        found = locators("(Τοπ. Α.10, Θ.1, Θ.6)")
        self.assertEqual([locator.work for locator in found], [c.TOP] * 3)
        found = locators("Checked Pol. II.8, III.1, III.6, and IV.14; NE I.10", c.Style.LATIN)
        self.assertEqual([locator.work for locator in found], [c.POL] * 4 + [c.EN])
        self.assertIs(locators("(Πολ. Β.8 1269a14, 1103b2)")[1].work, c.EN)
        self.assertIs(locators("Πολ. Β.8 ὁ λόγος, Γ.1")[1].work, c.EN)

    def test_tag_carries_across_every_list_separator(self):
        for separator in (", ", "; ", "\u00b7 ", "\u0387 ", " καὶ "):
            found = locators(f"(Πολ. Γ.1{separator}Γ.13)")
            self.assertEqual([locator.work for locator in found], [c.POL, c.POL], separator)
        for separator in (", ", "; ", "\u00b7 ", " and ", ", and "):
            found = locators(f"(Pol. III.1{separator}III.13)", c.Style.LATIN)
            self.assertEqual([locator.work for locator in found], [c.POL, c.POL], separator)
        _, failures = parse("(Πολ. Γ.1\u00b7 Γ.13)")
        self.assertEqual(failures, [])

    def test_chapter_only_and_negative_references(self):
        for written in ("τοῦ Ε.3 ἐστίν", "οὐκ ἐν Β.9"):
            found, failures = parse(written)
            self.assertEqual([(cited.kind, cited.locator.chapter) for cited in found],
                             [(c.Kind.REFERENCE, cited.locator.chapter) for cited in found])
            self.assertEqual(len(found), 1)
            self.assertFalse(failures)

    def test_a_claim_needs_the_parenthesis_to_open_with_its_locator(self):
        found, _ = parse("«θέμενοι τὸ τέλος», Γ.3 1112b15")
        self.assertEqual([cited.kind for cited in found], [c.Kind.REFERENCE])
        found, failures = parse("«ἀπροβούλευτα» (cf. Ε.8 1135b11)")
        self.assertEqual((found, [failure.reason for failure in failures]), ([], [c.Reason.MALFORMED]))
        found, failures = parse("(cf. Ε.8 1135b11)")
        self.assertEqual(([cited.kind for cited in found], failures), ([c.Kind.REFERENCE], []))
        found, _ = parse("«Κανών» (R-10)")
        self.assertEqual(found, [])

    def test_nested_parentheses_after_a_quote_are_malformed(self):
        for written in ("«οἱ νομοθέται» ((Β.1 1103b1-5))", "«οἱ νομοθέται» (see (Β.1 1103b1-5))"):
            found, failures = parse(written)
            self.assertEqual([failure.reason for failure in failures], [c.Reason.MALFORMED], written)
            self.assertFalse(any(cited.kind is c.Kind.REFERENCE and cited.locator.chapter == (2, 1)
                                 and cited.quote is None for cited in found) and not failures, written)
        found, failures = parse("«οἱ νομοθέται» (ὡς (R-24) λέγεται)")
        self.assertEqual((found, failures), ([], []))

    def test_quote_first_fixtures(self):
        for written in ("«x» ((Β.1 1103b1-5))", "«x» (Β.1 1103b1-5) (Γ.2 1112a15)", "«x»  (Β.1 1103b1-5)",
                        "«x» text (Β.1 1103b1-5)", "«οἱ νομοθέται» (see (Β.1 1103b1-5))"):
            found, failures = c.parse(paragraph(written.replace("«x»", "«οἱ νομοθέται»")))
            self.assertIn(c.Reason.MALFORMED, [failure.reason for failure in failures], written)
            self.assertFalse(any(cited.quote for cited in found), written)
        [cited], failures = c.parse(paragraph("«οἱ νομοθέται»(Β.1 1103b1-5)"))
        self.assertEqual((failures, cited.locator.chapter, cited.quote), ([], (2, 1), "οἱ νομοθέται"))
        source = "/// Ὁ λόγος «οἱ γὰρ νομοθέται»\n/// (Β.1 1103b1-5) καὶ ἄλλα.\n"
        [para] = c.paragraphs("x.rs", source)
        [cited], failures = c.parse(para)
        self.assertEqual((failures, cited.line, cited.quote), ([], 1, "οἱ γὰρ νομοθέται"))
        self.assertEqual(c.parse(paragraph("«Περί» οὔτε τὰ βάρη ἀναγινώσκει, ὅθεν οὐδέποτε (Γ.3 1112b24-25)"))[1], [])
        [cited], failures = c.parse(paragraph("ἄλλως ([`Τέλος`](Αἰτία::Τέλος), Γ.3 1112b24-25)"))
        self.assertEqual((failures, cited.locator.chapter), ([], (3, 3)))

    def test_a_latin_quote_is_no_claim(self):
        found, _ = parse("«habit» (Β.1 1103a17)")
        self.assertEqual([cited.kind for cited in found], [c.Kind.REFERENCE])

    def test_kind_tags(self):
        for tag, kind in (("ὄνομα", c.Kind.ONOMA), ("τάξις", c.Kind.TAXIS), ("παρέκβασις", c.Kind.PAREKBASIS)):
            [found], _ = parse(f"«λογιστικόν» (Ζ.1 1139a12; {tag})")
            self.assertEqual(found.kind, kind)
        [found], _ = parse("«λογιστικόν» (Ζ.1 1139a12)")
        self.assertEqual(found.kind, c.Kind.TEXT)

    def test_chapter_form_must_fit_a_cached_work(self):
        for written in ("«ἀδύνατον» (Ποιητ. Α.1 1447a1)", "«ἀδύνατον» (Α.1 1447a10)", "(Πολ. 3 1275a7)",
                        "(Ἀθ. Πολ. Α.1)", "(Ῥητ. 2.3 1356a1)"):
            found, failures = parse(written)
            self.assertEqual([failure.reason for failure in failures], [c.Reason.CHAPTER_FORM], written)
            self.assertEqual(found, [], written)
        self.assertEqual(parse("(Φυσ. Η.2)")[1], [])

    def test_malformed_components_fail_instead_of_shrinking(self):
        for written in ("«οἱ γὰρ νομοθέται» (Β.100 1103b1)", "(Β.1 1103b1-999)", "(Β.1 1103b100)", "(Β.1 1103b1-)",
                        "(Β.1 1103b1 - , 1103b5)"):
            found, failures = parse(written)
            self.assertEqual([failure.reason for failure in failures], [c.Reason.MALFORMED], written)
            self.assertFalse(any(cited.locator.text.startswith("Β.") for cited in found), written)

    def test_chapter_page_and_section_ranges(self):
        [found] = locators("(Β.1-4)")
        self.assertEqual((found.chapter, found.through), ((2, 1), (2, 4)))
        [found] = locators("IV.1, 1119b-1122a", c.Style.LATIN)
        self.assertEqual((str(found.start), str(found.end)), ("1119b", "1122a"))
        [found] = locators("_Athenaion Politeia_ 42.2-3", c.Style.LATIN)
        self.assertEqual((found.chapter, found.section, found.last_section), ((42,), 2, 3))
        self.assertIs(locators("Int. 5-6", c.Style.LATIN)[0].work, c.OTHER)

    def test_malformed_list_suffix_fails_a_reference(self):
        for written, style in (("(II.1,99)", c.Style.LATIN), ("(Pol. I.1,999)", c.Style.LATIN),
                               ("(Β.1,6)", c.Style.GREEK), ("(Πολ. Α.1,99)", c.Style.GREEK),
                               ("(see II.1,99 here)", c.Style.LATIN)):
            _, failures = c.parse(paragraph(written, style))
            self.assertEqual([failure.reason for failure in failures], [c.Reason.MALFORMED], written)
        for written, style in (("(II.1, II.9)", c.Style.LATIN), ("(see II.1 here)", c.Style.LATIN)):
            self.assertEqual(c.parse(paragraph(written, style))[1], [], written)

    def test_prose_around_a_locator_cannot_hide_a_broken_one(self):
        for written, style in (("(IΒ.1 1103b1-5)", c.Style.GREEK), ("(Β., 1103b1-5)", c.Style.GREEK),
                               ("(II 1, II.9)", c.Style.LATIN), ("(Iολ. Γ.1 1275a7-8)", c.Style.GREEK),
                               ("(II.1, II9)", c.Style.LATIN)):
            _, failures = c.parse(paragraph(written, style))
            self.assertEqual([failure.reason for failure in failures], [c.Reason.MALFORMED], written)
        for written, style in (("(R-14, II.9 1109b1-7)", c.Style.LATIN), ("(III.3, VI)", c.Style.LATIN),
                               ("(cf. II.6 1107a20-27)", c.Style.LATIN), ("(βλ. Β.6 1107a20-27)", c.Style.GREEK),
                               ("(3 / 1 / 6 / 1; not from Γ.4 1113a29-34)", c.Style.LATIN)):
            self.assertEqual(c.parse(paragraph(written, style))[1], [], written)

    def test_kind_tag_without_a_quote_fails(self):
        _, failures = parse("(Ε.8 1135b11; ὄνομα)")
        self.assertEqual([failure.reason for failure in failures], [c.Reason.KIND_WITHOUT_QUOTE])

    def test_non_locators_are_ignored(self):
        for written in ("aacd7cf and 9881bc65", "R-24 and 1.1", "H4 holds", "1103b"):
            self.assertEqual(locators(written, c.Style.LATIN) + locators(written), [], written)

    def test_another_authors_deep_numbering_is_unchecked_not_malformed(self):
        found, failures = c.parse(paragraph("Thuc. I.3.3, III.104.6", c.Style.LATIN, "x.adoc"))
        self.assertEqual(([cited.locator.work for cited in found], failures), ([c.OTHER, c.OTHER], []))

    def test_extra_chapter_component_fails_a_claim(self):
        for written, style in (("«οἱ νομοθέται» (EN II.1.1 1103b1-5)", c.Style.LATIN),
                               ("«οἱ νομοθέται» (Β.1.1 1103b1-5)", c.Style.GREEK)):
            found, failures = c.parse(paragraph(written, style))
            self.assertEqual(([cited.locator.text for cited in found], [failure.reason for failure in failures]),
                             ([], [c.Reason.MALFORMED]), written)

    def test_arabic_chapters_continue_a_list(self):
        found, failures = c.parse(paragraph("«μίαν μὲν κυρίαν» (Ath. Pol. 42.2, 43.4)", c.Style.LATIN))
        self.assertEqual([(cited.locator.work, cited.locator.chapter) for cited in found],
                         [(c.ATHPOL, (42,)), (c.ATHPOL, (43,))])
        self.assertEqual(found[0].also, (found[1].locator,))
        texts = {c.ATHPOL: text_of(c.ATHPOL, [((42,), "2", "α"), ((43,), "4", "μίαν μὲν κυρίαν")])}
        self.assertIsNone(c.check(found[0], texts).failure)
        [_, stray], _ = c.parse(paragraph("(Ath. Pol. 42.2, 99.99)", c.Style.LATIN))
        self.assertEqual(c.check(stray, texts).failure.reason, c.Reason.UNKNOWN_CHAPTER)
        self.assertEqual(len(locators("(Pol. I.13, 5 and more)", c.Style.LATIN)), 1)

    def test_failure_line_shape(self):
        cited = citation("Β.1 1103b1-5", "οἱ νομοθέται")
        line = str(c.Failure(cited, c.Reason.QUOTE_ABSENT, "2.1 1103b1 «οἱ γὰρ»"))
        self.assertEqual(line, "x.rs:1: EN 2.1 1103b1-1103b5 «οἱ νομοθέται»: quote not in the text "
                               "(nearest: 2.1 1103b1 «οἱ γὰρ»)")


# Valid claims: (style, quote and group). Every single-character mutation inside the parentheses
# must be a valid citation in its own right, or be reported malformed.
MUTATION_FIXTURES = (
    (c.Style.GREEK, "«οἱ γὰρ νομοθέται» (Β.1 1103b1-5)"),
    (c.Style.GREEK, "«δυνατὰ δὲ» (1112b27)"),
    (c.Style.GREEK, "«πόλις» (Πολ. Γ.1 1275a7-8)"),
    (c.Style.GREEK, "«ἀναγνώσει» (Ποιητ. 26 1462a17-18)"),
    (c.Style.GREEK, "«κυρίαν» (Ἀθ. Πολ. 43.4)"),
    (c.Style.GREEK, "«τέλειον» (Κ.7 1178a34-b1; ὄνομα)"),
    (c.Style.GREEK, "«ἐρώτημα» (Τοπ. Θ.2)"),
    (c.Style.LATIN, "«οἱ γὰρ νομοθέται» (II.1 1103b1-5)"),
    (c.Style.LATIN, "«ὀφείλουσι» (IX.7 1167b20, 1167b29-30)"),
    (c.Style.LATIN, "«τεκμήριον» (Rhet. I.2 1357b4-9; παρέκβασις)"),
    (c.Style.GREEK, "«πᾶσα τέχνη» (Α.1 1094a)"),
    (c.Style.LATIN, "«πᾶσα τέχνη» (I.1 1094a)"),
)
MUTATION_ALPHABET = "0123456789abcxIVX.,;:-– \t_ΑΒΓΔΚΞ·"


def spelled(group_text):
    """Equivalent spellings: the en dash for the hyphen, any list separator for `, `."""
    text = group_text.replace("–", "-")
    kind = ""
    for name in c.KINDS:
        if text.endswith(f"; {name}"):
            text, kind = text[:-len(name) - 2], f"; {name}"
    return re.sub(r", and |; |· | and ", ", ", text) + kind


def canonical(style, group):
    """The spellings a valid group may have: `chapter Bekker` or `chapter, Bekker`; docs also
    take Greek book letters."""
    spellings = set()
    for separator in (" ", ", "):
        for letters in {style, c.Style.GREEK}:
            text = ", ".join(_spell(parsed, style, separator, letters) for parsed in group.locators)
            spellings.add(text + (f"; {group.kind.value}" if group.kind else ""))
    return spellings


def _spell(parsed, style, separator, letters):
    locator = parsed.locator
    tags = locator.work.rust_tags if style is c.Style.GREEK else locator.work.doc_tags
    parts = [tags[0]] if locator.tagged else []
    if locator.chapter and len(locator.chapter) == 2:
        book = (c.GREEK_BOOKS[locator.chapter[0] - 1] if letters is c.Style.GREEK
                else {number: numeral for numeral, number in c.ROMAN.items()}[locator.chapter[0]])
        parts.append(f"{book}.{locator.chapter[1]}" + (f"-{locator.through[1]}" if locator.through else ""))
    elif locator.chapter:
        parts.append(f"{locator.chapter[0]}" + (f".{locator.section}" if locator.section else "")
                     + (f"-{locator.last_section}" if locator.last_section else "")
                     + (f"-{locator.through[0]}" if locator.through else ""))
    text = " ".join(parts)
    if locator.start:
        start, end = locator.start, locator.end
        tail = ""
        if end is not None:
            if (end.page, end.column) == (start.page, start.column):
                tail = f"-{end.line}"
            elif end.page == start.page:
                tail = f"-{end.column}{end.line or ''}"
            else:
                tail = f"-{end}"
        bekker = f"{start}{tail}"
        text = f"{text}{separator if locator.chapter else ' ' if text else ''}{bekker}"
    return text


class Mutation(unittest.TestCase):
    def test_every_single_character_mutant_is_valid_or_malformed(self):
        checked = 0
        for style, fixture in MUTATION_FIXTURES:
            opening = fixture.index("(")
            prefix, inner = fixture[:opening + 1], fixture[opening + 1:-1]
            found, failures = c.parse(paragraph(fixture, style))
            self.assertEqual(failures, [], fixture)
            self.assertNotEqual(found[0].kind, c.Kind.REFERENCE, fixture)
            self.assertIn(inner, canonical(style, c.parse_group(fixture, opening, style)), fixture)
            mutants = {inner[:at] + character + inner[at:] for at in range(len(inner) + 1)
                       for character in MUTATION_ALPHABET}
            mutants |= {inner[:at] + inner[at + 1:] for at in range(len(inner))}
            mutants |= {inner[:at] + character + inner[at + 1:] for at in range(len(inner))
                        for character in MUTATION_ALPHABET}
            mutants.discard(inner)
            for mutant in sorted(mutants):
                checked += 1
                text = f"{prefix}{mutant})"
                found, failures = c.parse(paragraph(text, style))
                if any(failure.reason is c.Reason.MALFORMED for failure in failures):
                    continue
                group = c.parse_group(text, opening, style)
                claims = [cited for cited in found if cited.quote is not None]
                self.assertTrue(claims or failures, f"{text}: the quote lost its claim")
                if not claims:
                    continue  # another typed failure (tag contradicts page, chapter form, ...)
                self.assertIn(spelled(mutant), canonical(style, group), f"{text}: parsed but not canonical")
        self.assertGreater(checked, 5000)
        Mutation.checked = checked


class Scanning(unittest.TestCase):
    def test_split_locator_joins_across_comment_lines(self):
        source = ("/// Ὁ λόγος «οἷον εἰ χρημάτων δεῖ, ταῦτα δὲ μὴ οἷόν τε (Γ.3\n"
                  "/// 1112b25-26)· καὶ «δυνατὰ δὲ ἃ διʼ ἡμῶν»\n"
                  "/// (1112b27).\n")
        [para] = c.paragraphs("x.rs", source)
        found, _ = c.parse(para)
        self.assertEqual([(cited.line, str(cited.locator.start)) for cited in found],
                         [(1, "1112b25"), (2, "1112b27")])
        self.assertEqual(found[0].locator.chapter, (3, 3))

    def test_comment_kind_change_or_blank_breaks_a_paragraph(self):
        source = "/// α Γ.3\n// 1112b25\n///\n/// β\nfn x() {}\n/// γ\n"
        self.assertEqual([para.text for para in c.paragraphs("x.rs", source)], ["α Γ.3", "1112b25", "β", "γ"])

    def test_rust_trailing_and_block_comments_strings_skipped(self):
        source = ('let url = "https://x // Β.9 1109b4"; // Β.9 1109b5\n'
                  'let c = \'"\'; /* Γ.3\n   1112b25 */ let d = 1;\n')
        texts = [para.text for para in c.paragraphs("x.rs", source)]
        self.assertEqual(texts, ["Β.9 1109b5", "Γ.3 1112b25"])

    def test_rust_raw_strings_and_literals_do_not_hide_comments(self):
        source = ('let s = r"x"; // «οἱ νομοθέται» (Β.1 1103b1-5)\n'
                  'let t = r#"a " // Β.9 1109b4\n still raw"#; let u = \'\\u{2019}\'; // Γ.3 1112b25\n'
                  "fn f<'a>(x: &'a str) {} /* α /* β */ γ */ let v = '/';\n")
        texts = [para.text for para in c.paragraphs("x.rs", source)]
        self.assertEqual(texts, ["«οἱ νομοθέται» (Β.1 1103b1-5)", "Γ.3 1112b25", "α /* β */ γ"])
        [para, *_] = c.paragraphs("x.rs", source)
        [cited], _ = c.parse(para)
        texts = {c.EN: text_of(c.EN, FIXTURE)}
        self.assertEqual(c.check(cited, texts).failure.reason, c.Reason.QUOTE_ABSENT)

    def test_lean_comments_only(self):
        source = 'def «x» := "Β.9 1109b4" -- Β.9 1109b5\n/-- Γ.3\n  1112b25 -/\ntheorem t : True := trivial\n'
        texts = [para.text for para in c.paragraphs("x.lean", source)]
        self.assertEqual(texts, ["Β.9 1109b5 Γ.3 1112b25"])

    def test_lean_multiline_strings_and_names_do_not_hide_comments(self):
        source = ('def s := "first\n  second" -- «οἱ νομοθέται» (Β.1 1103b1-5)\n'
                  'def «a--b» := \'"\' /- α /- β -/ γ -/\n')
        texts = [para.text for para in c.paragraphs("x.lean", source)]
        self.assertEqual(texts, ["«οἱ νομοθέται» (Β.1 1103b1-5) α /- β -/ γ"])
        [cited], _ = c.parse(c.paragraphs("x.lean", source).__next__())
        self.assertEqual(c.check(cited, {c.EN: text_of(c.EN, FIXTURE)}).failure.reason, c.Reason.QUOTE_ABSENT)

    def test_docs_join_lines_until_a_blank(self):
        source = "«οἱ γὰρ\nνομοθέται» (II.1\n1103b1-5)\n\nnext"
        paras = list(c.paragraphs("x.adoc", source))
        self.assertEqual(len(paras), 2)
        [found], _ = c.parse(paras[0])
        self.assertEqual((found.line, found.locator.chapter), (1, (2, 1)))

    def test_discovery_reaches_direct_and_nested_sources(self):
        files = set(c.source_files())
        for path in ("crates/ethos/tests/argument.rs", "crates/ethos-cli/tests/citations.rs",
                     "crates/ethos/src/lib.rs", "crates/ethos/src/ἦθος/βούλευσις/αἰτία.rs",
                     "docs/aristotle-fidelity.adoc", "docs/citations/README.adoc", "README.adoc",
                     "proofs/README.adoc", "crates/ethos/README.adoc", "crates/ethica/README.adoc", "DOCS.adoc"):
            self.assertIn(path, files)
        self.assertFalse(any(path.endswith(".tsv") or path == "AGENTS.md" for path in files))

    def test_greek_punctuation_only_guillemets_do_not_crash(self):
        for ch in ("\u0387", "\u1fbd", "\u0375"):
            para = c.Paragraph("test.rs", c.Style.GREEK, f"«{ch}» (Α.1 1094a1)", ((0, 1),))
            citations, failures = c.parse(para)
            self.assertEqual(failures, [])
            self.assertEqual(len(citations), 1)
            self.assertEqual(citations[0].kind, c.Kind.REFERENCE)

    def test_every_split_locator_in_the_tree_parses_whole(self):
        split = re.compile(r"(?<![\w.])(?:[ΑΒΓΔΕΖΗΘΙΚ]\.\d{1,2}|(?:Πολ|Τοπ|Ῥητ|Ποιητ)\.)\s*,?\s*$")
        seen = 0
        for path in c.source_files():
            if not path.endswith(".rs"):
                continue
            items = c.rust_comments((c.ROOT / path).read_text(encoding="utf-8"))
            for (number, first, kind), (_, second, next_kind) in zip(items, items[1:]):
                if kind and kind == next_kind and split.search(first) and re.match(r"\s*\d{2,4}[ab]\d", second):
                    seen += 1
                    joined = c.parse_locators(f"{first.strip()} {second.strip()}", c.Style.GREEK)
                    self.assertTrue(any(found.locator.start and (found.locator.chapter or found.locator.tagged)
                                        for found in joined), f"{path}:{number}")
        self.assertGreater(seen, 0)


class Cache(unittest.TestCase):
    def test_extract_rows_skips_html_comments_and_bare_lt(self):
        html = (
            '<!-- Scaife comment --><!DOCTYPE html>'
            '<text-part class="section leaf o" reference="1.1">'
            '<div class="milestone">1094a</div><t t="w">πᾶσα</t> < <t t="w">τέχνη</t>'
            '</text-part>'
        )
        rows = c.extract_rows(c.EN, "1", html, {})
        self.assertIn("1.1", rows)
        self.assertEqual(rows["1.1"][0].key, "1094a1")
        self.assertIn("πᾶσα", rows["1.1"][0].text)
        self.assertIn("τέχνη", rows["1.1"][0].text)

    def test_extract_lines_chapters_and_dropped_markup(self):
        html = ('<text-part class="section leaf o" reference="1.1"><p><div class="milestone">1094a</div>'
                '<div class="milestone">1</div><t t="w">πᾶσα</t> <t t="w">τέχνη</t><t t="p">,</t> '
                '<cite data-ref="Hom.">Hom. Il.</cite><div class="milestone">5</div><t t="w">ἔργα</t>'
                '<div class="milestone">10a</div><div class="milestone">10</div>τινά</p></text-part>'
                '<text-part class="section leaf o" reference="1.2"><p>εἰ δή</p></text-part>')
        state = {}
        rows = c.extract_rows(c.EN, "1", html, state)
        self.assertEqual({name: [(row.key, row.text) for row in chapter] for name, chapter in rows.items()},
                         {"1.1": [("1094a1", "πᾶσα τέχνη,"), ("1094a5", "ἔργα"), ("1094a10", "τινά")],
                          "1.2": [("1094a10", "εἰ δή")]})
        self.assertEqual(state, {"chapter": "1.2", "key": "1094a10"})

    def test_extract_politics_sections_topics_paragraphs_and_athenian_sections(self):
        html = ('<p><div class="milestone">1252a</div><div class="milestone">1</div>'
                '<div class="milestone">ross_section_1</div>ἐπειδὴ<div class="milestone">ross_section_2</div>'
                'πρῶτον</p>')
        rows = c.extract_rows(c.POL, "1", html, {})
        self.assertEqual(sorted(rows), ["1.1", "1.2"])
        html = ('<text-part class="chapter leaf o" reference="1.1"><div class="head">ΤΟΠΙΚΩΝ Α.</div>'
                '<p>Ἡ μὲν <br>πρόθεσις</p><p>Ἔστι <div class="pb">259</div>δὴ</p></text-part>')
        rows = c.extract_rows(c.TOP, "1", html, {})
        self.assertEqual([(row.key, row.text) for row in rows["1.1"]], [("-", "Ἡ μὲν πρόθεσις"), ("-", "Ἔστι δὴ")])
        html = ('<text-part class="section" reference="43"><text-part class="subsection leaf o" '
                'reference="43.4">κυρία</text-part></text-part>')
        rows = c.extract_rows(c.ATHPOL, "1-69", html, {})
        self.assertEqual([(row.key, row.text) for row in rows["43"]], [("4", "κυρία")])

    def test_text_before_any_milestone_is_refused(self):
        with self.assertRaises(c.CacheError):
            c.extract_rows(c.EN, "1", '<text-part class="section leaf o" reference="1.1">πᾶσα</text-part>', {})

    def write_cache(self, root, data):
        directory = root / "EN"
        directory.mkdir()
        (directory / "2.1.tsv").write_bytes(data)
        manifest = {"schema": c.SCHEMA, "works": {"EN": {"urn": c.EN.urn, "chapters": {
            "2.1": hashlib.sha256(b"1103b1\t\xce\xb1\n").hexdigest()}}}}
        (root / "manifest.json").write_text(json.dumps(manifest))

    def test_cache_digest_is_enforced(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            self.write_cache(root, "1103b1\tα\n".encode())
            self.assertEqual([row.text for row in c.load_rows(c.EN, c.load_manifest(root), root)], ["α"])
            (root / "EN" / "2.1.tsv").write_bytes("1103b1\tβ\n".encode())
            with self.assertRaises(c.CacheError):
                c.load_rows(c.EN, c.load_manifest(root), root)

    def test_unlisted_cache_file_is_refused(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            self.write_cache(root, "1103b1\tα\n".encode())
            (root / "EN" / "2.2.tsv").write_bytes(b"")
            with self.assertRaises(c.CacheError):
                c.load_rows(c.EN, c.load_manifest(root), root)

    def test_out_of_order_loci_are_refused(self):
        with self.assertRaises(c.CacheError):
            text_of(c.EN, [((2, 1), "1103b5", "α"), ((2, 1), "1103b1", "β")])

    def test_refresh_refuses_an_incomplete_extraction_and_keeps_the_cache(self):
        partial = ('<text-part class="section" reference="1"><text-part class="subsection leaf o" '
                   'reference="1.1">τὰ μὲν οὖν</text-part></text-part>')
        for html in ("", partial):
            with tempfile.TemporaryDirectory() as scratch:
                root = Path(scratch)
                (root / "AthPol").mkdir()
                kept = (root / "AthPol" / "43.tsv")
                kept.write_bytes("4\tκυρία\n".encode())
                (root / "manifest.json").write_text('{"schema": 1, "works": {}}')
                with unittest.mock.patch.object(c, "fetch", return_value=html):
                    with self.assertRaises(c.CacheError):
                        c.refresh(c.ATHPOL, "2026-11-08", cache=root)
                self.assertEqual(kept.read_bytes(), "4\tκυρία\n".encode())
                self.assertEqual(json.loads((root / "manifest.json").read_text()), {"schema": 1, "works": {}})

    def test_committed_cache_holds_the_restored_particle(self):
        texts = c.load_texts()
        self.assertEqual(len(texts[c.EN].chapters), 116)
        quote = "οἱ γὰρ νομοθέται τοὺς πολίτας ἐθίζοντες ποιοῦσιν ἀγαθούς"
        self.assertIsNone(c.check(citation("Β.1 1103b1-5", quote), texts).failure)
        dropped = c.check(citation("Β.1 1103b1-5", quote.replace(" γὰρ", "")), texts)
        self.assertEqual(dropped.failure.reason, c.Reason.QUOTE_ABSENT)


if __name__ == "__main__":
    unittest.main()
