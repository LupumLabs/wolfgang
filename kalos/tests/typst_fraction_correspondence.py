#!/usr/bin/env python3
"""Compare trusted generated fractions through Typst and Pandoc MathML."""

import argparse
from functools import lru_cache
from html.parser import HTMLParser
from itertools import cycle
from pathlib import Path
import shutil
import subprocess
import tempfile
import xml.etree.ElementTree as ET


MAX_BYTES = 2 * 1024 * 1024
MATHML = "http://www.w3.org/1998/Math/MathML"
# Typst emits italic identifiers; Pandoc emits ASCII. No general Unicode folding.
ATOMS = dict(zip("abcd𝑎𝑏𝑐𝑑", "abcdabcd"))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def run(command, directory):
    with tempfile.TemporaryFile() as log:
        result = subprocess.run(
            command, cwd=directory, stdin=subprocess.DEVNULL,
            stdout=log, stderr=subprocess.STDOUT, timeout=60, check=False,
        )
        log.seek(0)
        output = log.read(MAX_BYTES + 1)
    require(len(output) <= MAX_BYTES, f"oversized tool log: {command}")
    require(result.returncode == 0,
            f"command failed: {command}\n{output.decode('utf-8', errors='replace')}")
    return output.decode("utf-8")


def read_output(path):
    with path.open("rb") as output:
        data = output.read(MAX_BYTES + 1)
    require(len(data) <= MAX_BYTES, f"oversized observer output: {path}")
    return data.decode("utf-8")


class MathRoots(HTMLParser):
    """Extract complete MathML roots in document order, without flattening them."""

    def __init__(self):
        super().__init__(convert_charrefs=False)
        self.parts = None
        self.roots = []

    def handle_starttag(self, tag, attrs):
        if tag == "math":
            require(self.parts is None, "nested math root")
            self.parts = []
        if self.parts is not None:
            self.parts.append(self.get_starttag_text())

    def handle_startendtag(self, tag, attrs):
        require(tag != "math", "empty math root")
        if self.parts is not None:
            self.parts.append(self.get_starttag_text())

    def handle_endtag(self, tag):
        if self.parts is not None:
            self.parts.append(f"</{tag}>")
        if tag == "math":
            require(self.parts is not None, "unmatched math closing tag")
            self.roots.append(ET.fromstring("".join(self.parts)))
            self.parts = None

    def handle_data(self, data):
        if self.parts is not None:
            self.parts.append(data)

    def handle_entityref(self, name):
        self.handle_data(f"&{name};")

    def handle_charref(self, name):
        self.handle_data(f"&#{name};")

    def handle_comment(self, data):
        require(self.parts is None, "unexpected comment in math")

    def handle_decl(self, declaration):
        require(self.parts is None, "unexpected declaration in math")

    unknown_decl = handle_decl

    def handle_pi(self, data):
        require(self.parts is None, "unexpected processing instruction in math")


def tag(node):
    if node.tag.startswith("{"):
        namespace, name = node.tag[1:].split("}", 1)
        require(namespace == MATHML, f"unexpected math namespace: {namespace}")
        return name
    return node.tag


def observe(node, depth=0):
    require(depth <= 16, "observer tree exceeds the generated profile")
    name = tag(node)
    children = list(node)
    require(not (node.tail or "").strip(), "unexpected text after math child")
    if name == "mi":
        require(not node.attrib and not children and node.text in ATOMS,
                f"unexpected identifier: {ET.tostring(node, encoding='unicode')}")
        return ("atom", ATOMS[node.text])

    require(not (node.text or "").strip(), f"unexpected text in {name}")
    if name == "math":
        require(node.attrib in ({}, {"display": "inline"}), "unexpected math attributes")
    else:
        require(not node.attrib, f"unexpected attributes on {name}")
    if name == "semantics":
        require(len(children) == 2, "semantics must have one presentation and annotation")
        annotation = children[1]
        require(tag(annotation) == "annotation"
                and annotation.attrib == {"encoding": "application/x-tex"}
                and not list(annotation) and not (annotation.tail or "").strip(),
                "unexpected semantic annotation")
        return observe(children[0], depth + 1)
    if name in ("math", "mrow"):
        require(len(children) == 1, f"{name} must have exactly one tree")
        return observe(children[0], depth + 1)
    require(name == "mfrac" and len(children) == 2, f"unexpected math node: {name}")
    return ("fraction", observe(children[0], depth + 1), observe(children[1], depth + 1))


def corpus(html):
    parser = MathRoots()
    parser.feed(html)
    parser.close()
    require(parser.parts is None, "unfinished math root")
    require(parser.roots, "observer produced no math roots")
    require(all(tag(root) == "math" for root in parser.roots), "unexpected root")
    return [observe(root) for root in parser.roots]


def compare(expected, actual, label):
    require(len(actual) == len(expected),
            f"{label}: expected {len(expected)} equations, got {len(actual)}")
    for index, (left, right) in enumerate(zip(expected, actual)):
        require(left == right, f"{label}: equation {index}: {left!r} != {right!r}")


def rejected_comparison(expected, actual, label):
    try:
        compare(expected, actual, label)
    except AssertionError:
        return
    raise AssertionError(f"{label}: negative control was accepted")


@lru_cache(maxsize=None)
def shapes(depth):
    if depth == 0:
        return (None,)
    smaller = shapes(depth - 1)
    return (None,) + tuple((left, right) for left in smaller for right in smaller)


def assign(shape, atoms):
    if shape is None:
        return ("atom", next(atoms))
    return ("fraction", assign(shape[0], atoms), assign(shape[1], atoms))


def typst_expression(tree):
    if tree[0] == "atom":
        return tree[1]
    operands = [
        typst_expression(child) if child[0] == "atom"
        else f"({typst_expression(child)})"
        for child in tree[1:]
    ]
    return "/".join(operands)


def inventory(tree):
    if tree[0] == "atom":
        return ((tree[1],), 0)
    left, right = inventory(tree[1]), inventory(tree[2])
    return (left[0] + right[0], 1 + left[1] + right[1])


def observer_controls():
    wrapped = ('<math><semantics><mrow><mi>a</mi></mrow>'
               '<annotation encoding="application/x-tex">a</annotation></semantics></math>')
    require(corpus(wrapped) == [("atom", "a")], "harmless wrapper control")
    for invalid in [
        "<math><mi>e</mi></math>",
        "<math><mo>+</mo></math>",
        "<math><mi>a</mi><mi>b</mi></math>",
        "<math><mrow><mi>a</mi><mi>b</mi></mrow></math>",
        "<math><mfrac><mi>a</mi></mfrac></math>",
        "<math><mfrac><mi>a</mi><mi>b</mi><mi>c</mi></mfrac></math>",
        "<math><mi>a</mi>lost</math>",
        '<math><mi mathvariant="bold">a</mi></math>',
        '<math><semantics><mi>a</mi><annotation encoding="text/plain">a</annotation></semantics></math>',
        "<math><!--lost--><mi>a</mi></math>",
        "<math><![CDATA[lost]]><mi>a</mi></math>",
        "<math><?lost?><mi>a</mi></math>",
        "<math><mi>a</mi>",
    ]:
        try:
            corpus(invalid)
        except (AssertionError, ET.ParseError):
            continue
        raise AssertionError(f"observer accepted unexpected math: {invalid}")


def executable_path(name):
    path = shutil.which(name)
    require(path is not None, f"executable not found: {name}")
    return Path(path).absolute()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kalos", required=True, type=Path, help="built Kalos CLI")
    parser.add_argument("--typst", default="typst", help="Typst 0.15.1 executable")
    parser.add_argument("--pandoc", default="pandoc", help="Pandoc executable")
    args = parser.parse_args()
    kalos = str(args.kalos.resolve(strict=True))
    typst = executable_path(args.typst)
    pandoc = executable_path(args.pandoc)
    observer_controls()

    a, b, c, d = (("atom", atom) for atom in "abcd")
    simple = ("fraction", a, b)
    balanced = ("fraction", simple, ("fraction", c, d))
    swapped = ("fraction", b, a)
    regrouped = ("fraction", a, ("fraction", b, ("fraction", c, d)))
    named = {
        "atom": a,
        "simple fraction": simple,
        "nested numerator": ("fraction", simple, c),
        "nested denominator": ("fraction", a, ("fraction", b, c)),
        "nested both": balanced,
        "swapped alternate": swapped,
        "regrouped alternate": regrouped,
    }
    small = shapes(3)
    require(len(small) == 26, "depth-three shape census changed")
    with tempfile.TemporaryDirectory(prefix="kalos-fraction-correspondence-") as temporary:
        directory = Path(temporary)
        version = run([typst, "--version"], directory).strip()
        require(version.split()[:2] == ["typst", "0.15.1"], f"unexpected Typst: {version}")
        pandoc_version = run([pandoc, "--version"], directory).splitlines()[0]

        count = 0
        for label, alphabet in [("mixed", "abcd"), ("repeated", "a")]:
            expected = [assign(shape, cycle(alphabet)) for shape in small]
            if label == "mixed":
                expected = list(named.values()) + expected
            source = directory / f"{label}.typ"
            source.write_text("\n\n".join("$" + typst_expression(tree) + "$" for tree in expected),
                              encoding="utf-8")
            html = directory / f"{label}-typst.html"
            run([typst, "compile", "--features", "html", "--format", "html",
                 "--ignore-system-fonts", str(source), str(html)], directory)
            source_trees = corpus(read_output(html))
            compare(expected, source_trees, f"{label} generated source")
            run([kalos, str(source)], directory)
            target_html = directory / f"{label}-pandoc.html"
            run([pandoc, "--from=latex", "--to=html5", "--mathml",
                 str(source.with_suffix(".tex")), "--output", str(target_html)], directory)
            target_trees = corpus(read_output(target_html))
            compare(source_trees, target_trees, f"{label} source/target")
            count += len(expected)
            if label == "mixed":
                rejected_comparison(source_trees, target_trees[:-1], "missing equation")
                rejected_comparison(source_trees, list(reversed(target_trees)), "reordered corpus")
                # Full corpus checks above establish these alternate actual CLI
                # results have the precise wrong structures, without TeX snapshots.
                source_named = dict(zip(named, source_trees))
                target_named = dict(zip(named, target_trees))
                rejected_comparison([source_named["simple fraction"]],
                                    [target_named["swapped alternate"]], "swapped operands")
                rejected_comparison([source_named["nested both"]],
                                    [target_named["regrouped alternate"]], "regrouped fractions")
                require(inventory(source_named["nested both"])
                        == inventory(target_named["regrouped alternate"]),
                        "regrouping must retain ordered leaves and fraction count")

    print(f"Passed {count} ordered fraction trees, five named controls, "
          f"and negative controls with {version}; {pandoc_version}.")


if __name__ == "__main__":
    main()
