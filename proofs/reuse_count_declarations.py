"""Reuse an exact, closed set of Count declarations in prepared Correction files.

Raw Aeneas files remain unchanged. Canonical comparison includes each complete
declaration's source comment, attributes, type and body; only separating outer
whitespace is ignored. This is independent of Greek identifier quoting.
"""

from dataclasses import dataclass
import re


KEY = "ἦθος.σφραγίς.κλεῖδες.δημοσία.ΔημοσίαΚλείς"
SEAL = "ἦθος.σφραγίς.σημεῖον.Σφραγίς"
KEY_EQ = KEY + ".Insts.CoreCmpPartialEqΔημοσίαΚλείς.eq"
EXTERNAL_KEY_EQ = "ed25519_dalek.verifying.VerifyingKey.Insts.CoreCmpPartialEqVerifyingKey.eq"
SHARED = {"Types.lean": frozenset((KEY, SEAL)), "Funs.lean": frozenset((KEY_EQ,))}

DECLARATION = re.compile(
    r"(?m)^(?:def|impl_def|structure|inductive|axiom|abbrev|opaque|constant|theorem|lemma|instance)"
    r"\s+([^\s(:]+)"
)


@dataclass(frozen=True)
class Declaration:
    start: int
    end: int
    text: str


def declarations(source: str, *, scoped: bool, namespace: str = "ethos") -> dict[str, Declaration]:
    envelope = re.findall(r"(?m)^(?:namespace|end)(?: [^\n]+)?$", source)
    if scoped:
        tail = "\nend " + namespace + "\n"
        if envelope != ["namespace " + namespace, "end " + namespace] or not source.endswith(tail):
            raise ValueError("unexpected generated namespace envelope")
        end = len(source) - len(tail)
    else:
        if envelope:
            raise ValueError("unexpected external-template namespace")
        end = len(source)
    starts = [match.start() for match in re.finditer(r"(?m)^/-- ", source[:end])]
    result = {}
    for start, stop in zip(starts, starts[1:] + [end]):
        block = source[start:stop]
        matches = list(DECLARATION.finditer(block))
        if len(matches) != 1:
            raise ValueError("expected one documented generated declaration")
        name = matches[0].group(1)
        if name in result:
            raise ValueError(f"duplicate generated declaration: {name}")
        result[name] = Declaration(start, stop, block.strip())
    if not result or len(list(DECLARATION.finditer(source))) != len(result):
        raise ValueError("undocumented or malformed generated declaration")
    return result


def matching_shared(source: str, count: str, expected: frozenset[str], *, scoped: bool,
                    source_namespace: str = "ethos") -> dict[str, Declaration]:
    actual = declarations(source, scoped=scoped, namespace=source_namespace)
    reference = declarations(count, scoped=scoped)
    overlap = actual.keys() & reference.keys()
    if overlap != expected:
        raise ValueError(f"unexpected shared declaration set: {sorted(overlap)}")
    for name in expected:
        if actual[name].text != reference[name].text:
            raise ValueError(f"shared declaration differs from Count: {name}")
    return actual


def reuse_count_declarations(source: str, count: str, filename: str) -> str:
    expected = SHARED[filename]
    actual = matching_shared(source, count, expected, scoped=True)
    for declaration in sorted((actual[name] for name in expected), key=lambda item: item.start, reverse=True):
        source = source[:declaration.start] + source[declaration.end:]
    if filename == "Funs.lean":
        anchor = "import Correction.Types\n"
        if source.count(anchor) != 1 or "import Count.Funs\n" in source:
            raise ValueError("unexpected Correction function imports")
        source = source.replace(anchor, anchor + "import Count.Funs\n")
    return source


def check_external_template(source: str, count: str) -> None:
    expected = frozenset((EXTERNAL_KEY_EQ,))
    actual = matching_shared(source, count, expected, scoped=False)
    if actual.keys() != expected:
        raise ValueError("unexpected Correction external function obligation")
