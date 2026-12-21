"""Fail-closed reuse of the genuine infer lane's shared domain declarations.

Raw Aeneas bytes remain intact. Only code identifier qualification is rebased;
paired metadata prefixes are pinned exactly, and the pinned Lean parser compares
every shared declaration with SourceInfo erased. No executable body is repaired.
"""

from functools import cache
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unicodedata

from lean_toolchain import TOOLCHAIN
from lean_dependencies import check_unchanged, hydrate_packages
from quote_identifiers import prepare
from reuse_count_declarations import DECLARATION, declarations

PROOFS = Path(__file__).resolve().parent
PROFILE = PROOFS / "stock-sharing.json"
TYPE_BRIDGE = (b"-- Reuse the existing domain payload models; Stock introduces no new model.\n"
               b"import Correction.Types\n")


def check_type_bridge(source: bytes) -> None:
    if source != TYPE_BRIDGE:
        raise ValueError("Stock type bridge must contain only the admitted Correction import")


def _identifier(character: str) -> bool:
    return character.isalnum() or character in "_'" or unicodedata.category(character).startswith("M")


def opaque_spans(source: str):
    """Comments/strings/quoted names are never qualification-rewritten."""
    cursor = 0
    while cursor < len(source):
        start = cursor
        if source.startswith("--", cursor):
            end = source.find("\n", cursor)
            cursor = len(source) if end < 0 else end + 1
            yield start, cursor, "comment"
        elif source.startswith("/-", cursor):
            cursor += 2
            depth = 1
            while depth and cursor < len(source):
                if source.startswith("/-", cursor):
                    depth += 1
                    cursor += 2
                elif source.startswith("-/", cursor):
                    depth -= 1
                    cursor += 2
                else:
                    cursor += 1
            if depth:
                raise ValueError("unterminated Stock block comment")
            yield start, cursor, "comment"
        elif source[cursor] in ('"', '«'):
            close = '"' if source[cursor] == '"' else '»'
            cursor += 1
            while cursor < len(source) and source[cursor] != close:
                if close == '"' and source[cursor] == "\\":
                    cursor += 1
                cursor += 1
            if cursor >= len(source):
                raise ValueError("unterminated Stock string or quoted identifier")
            cursor += 1
            yield start, cursor, "literal"
        else:
            cursor += 1


def normalize_qualification(source: str) -> str:
    result = []
    cursor = 0
    for start, end, _ in [*opaque_spans(source), (len(source), len(source), "end")]:
        code = source[cursor:start]
        offset = 0
        rewritten = []
        prefix = "ethos.ἦθος"
        while (match := code.find(prefix, offset)) >= 0:
            after = match + len(prefix)
            left = match == 0 or not (_identifier(code[match - 1]) or code[match - 1] == ".")
            right = after == len(code) or not _identifier(code[after])
            rewritten.append(code[offset:match])
            rewritten.append("ἦθος" if left and right else prefix)
            offset = after
        rewritten.append(code[offset:])
        result.append("".join(rewritten))
        result.append(source[start:end])
        cursor = end
    return "".join(result)


def parts(declaration):
    match = DECLARATION.search(declaration.text)
    if match is None:
        raise ValueError("missing Stock declaration head")
    code = declaration.text[match.start():]
    return code.split(None, 1)[0], declaration.text[:match.start()], code


def digest(source: str) -> str:
    return hashlib.sha256(source.encode("utf-8")).hexdigest()


@cache
def prepare_parser() -> None:
    snapshot = hydrate_packages(PROOFS)
    # Build only the imported module and its pinned dependency closure, once per
    # parser process. `lake env` alone does not create missing imported oleans.
    run = subprocess.run(["elan", "run", TOOLCHAIN, "lake", "build", "+Aeneas:olean"],
                         cwd=PROOFS, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode:
        raise ValueError("Stock parser dependency build failed: " + run.stdout)
    check_unchanged(PROOFS, snapshot)


@cache
def syntax_trees(codes: tuple[str, ...]) -> tuple[str, ...]:
    prepare_parser()
    with tempfile.TemporaryDirectory(prefix="ethos-stock-syntax-") as temporary:
        input_path = Path(temporary) / "input.json"
        input_path.write_text(json.dumps([prepare(code) for code in codes], ensure_ascii=False), encoding="utf-8")
        command = ["elan", "run", TOOLCHAIN, "lake", "env", "lean", "--run",
                   str(PROOFS / "stock_syntax.lean"), str(input_path)]
        run = subprocess.run(command, cwd=PROOFS, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if run.returncode:
            raise ValueError("Stock Lean syntax parser failed: " + run.stderr + run.stdout)
        try:
            trees = json.loads(run.stdout)
        except json.JSONDecodeError as error:
            raise ValueError("malformed Stock syntax parser output") from error
        if not isinstance(trees, list) or len(trees) != len(codes):
            raise ValueError("unexpected Stock syntax parser result count")
        return tuple(json.dumps(tree, ensure_ascii=False, separators=(",", ":")) for tree in trees)


def load_profile():
    profile = json.loads(PROFILE.read_text(encoding="utf-8"))
    if set(profile) != {"schema", "Types.lean", "Funs.lean", "TypesExternal_Template.lean"} or profile["schema"] != 1:
        raise ValueError("unsupported Stock sharing profile")
    return profile


def reuse_correction_declarations(source: str, owner: str, filename: str, *, profile=None, parse=syntax_trees) -> str:
    profile = load_profile() if profile is None else profile
    lane = profile[filename]
    if set(lane) != {"header", "shared", "local"}:
        raise ValueError("unsupported Stock declaration profile")
    source = normalize_qualification(source)
    actual = declarations(source, scoped=True)
    reference = declarations(owner, scoped=True)
    if digest(source[:min(item.start for item in actual.values())]) != lane["header"]:
        raise ValueError("unexpected Stock declaration preamble")
    shared = set(lane["shared"])
    local = set(lane["local"])
    if set(actual) != shared | local or actual.keys() & reference.keys() != shared:
        raise ValueError("unexpected Stock shared/local declaration set")
    codes = []
    names = sorted(shared)
    for name in names:
        expected = lane["shared"][name]
        if set(expected) != {"kind", "foreign_metadata", "owner_metadata"}:
            raise ValueError("unsupported Stock shared metadata profile")
        foreign_kind, foreign_prefix, foreign_code = parts(actual[name])
        owner_kind, owner_prefix, owner_code = parts(reference[name])
        if foreign_kind != expected["kind"] or owner_kind != expected["kind"]:
            raise ValueError("Stock shared declaration kind differs: " + name)
        if digest(foreign_prefix) != expected["foreign_metadata"] or digest(owner_prefix) != expected["owner_metadata"]:
            raise ValueError("Stock shared declaration metadata differs: " + name)
        foreign_comments = [foreign_code[a:b] for a, b, kind in opaque_spans(foreign_code) if kind == "comment"]
        owner_comments = [owner_code[a:b] for a, b, kind in opaque_spans(owner_code) if kind == "comment"]
        if foreign_comments != owner_comments:
            raise ValueError("Stock shared body comments differ: " + name)
        codes.extend((foreign_code, owner_code))
    for name, kind in lane["local"].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("Stock local declaration kind differs: " + name)
    trees = parse(tuple(codes))
    if len(trees) != len(codes):
        raise ValueError("Stock syntax comparison count differs")
    for index, name in enumerate(names):
        if trees[2 * index] != trees[2 * index + 1]:
            raise ValueError("Stock shared declaration syntax differs: " + name)
    for item in sorted((actual[name] for name in names), key=lambda item: item.start, reverse=True):
        source = source[:item.start] + source[item.end:]
    if filename == "Funs.lean":
        anchor = "import Stock.Types\n"
        if source.count(anchor) != 1 or "import Correction.Funs\n" in source:
            raise ValueError("unexpected Stock function imports")
        source = source.replace(anchor, anchor + "import Correction.Funs\n")
    return source


def check_external_types(source: str, *, profile=None) -> None:
    profile = load_profile() if profile is None else profile
    actual = declarations(normalize_qualification(source), scoped=False)
    expected = profile["TypesExternal_Template.lean"]
    if set(actual) != set(expected):
        raise ValueError("unexpected Stock external type set")
    for name, checksum in expected.items():
        if parts(actual[name])[0] != "axiom" or digest(actual[name].text) != checksum:
            raise ValueError("Stock external type obligation differs: " + name)
