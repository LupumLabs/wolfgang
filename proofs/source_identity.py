"""Canonicalize only typed Charon source filenames before backend translation.

Workspace paths retain their declared Cargo layout. Physical roots are resolved
and checked, while IDs, crate labels, contents, spans and executable data remain
structurally identical. Backend output is never rewritten.
"""

from dataclasses import dataclass
import json
from pathlib import Path, PurePosixPath
import tomllib

CHARON_VERSION = "0.1.232"
PATH_CRATES = {
    "ethos": "crates/ethos",
    "ethos-infer": "crates/ethos-infer",
    "minerva": "../minerva",
}
EXTERNAL_ROOTS = {
    "core": PurePosixPath("/rustc/library/core"),
    "alloc": PurePosixPath("/rustc/library/alloc"),
    "ed25519_dalek": PurePosixPath(
        "/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/ed25519-dalek-2.2.0"),
}


@dataclass(frozen=True)
class SourceRoot:
    physical: Path
    logical: PurePosixPath


def discover_roots(repo: Path) -> dict[str, SourceRoot]:
    workspace = tomllib.loads((repo / "Cargo.toml").read_text(encoding="utf-8"))
    dependencies = workspace["workspace"]["dependencies"]
    roots = {}
    for package, logical in PATH_CRATES.items():
        dependency = dependencies.get(package)
        if not isinstance(dependency, dict) or dependency.get("path") != logical:
            raise ValueError(f"source identity requires the declared {package} path {logical}")
        physical = (repo / logical).resolve(strict=True)
        manifest = tomllib.loads((physical / "Cargo.toml").read_text(encoding="utf-8"))
        if manifest.get("package", {}).get("name") != package:
            raise ValueError(f"source identity package name mismatch: {package}")
        for other in roots.values():
            if physical.is_relative_to(other.physical) or other.physical.is_relative_to(physical):
                raise ValueError("source identity crate roots overlap")
        roots[package.replace("-", "_")] = SourceRoot(physical, PurePosixPath(logical))
    return roots


def canonical_name(crate: str, name: dict, repo: Path, roots: dict[str, SourceRoot]) -> dict:
    if not isinstance(name, dict) or len(name) != 1:
        raise ValueError("unsupported Charon source filename schema")
    variant, spelling = next(iter(name.items()))
    if variant not in ("Local", "Virtual") or not isinstance(spelling, str) or not spelling:
        raise ValueError("unsupported Charon source filename variant")
    if any(ord(character) < 32 for character in spelling) or "\\" in spelling:
        raise ValueError("unsupported source path characters")
    if crate in roots:
        if variant != "Local":
            raise ValueError("workspace source must have a physical Local filename")
        source = Path(spelling)
        try:
            physical = (source if source.is_absolute() else repo / source).resolve(strict=True)
            if not physical.is_file():
                raise ValueError("workspace source is not a file")
            relative = physical.relative_to(roots[crate].physical)
        except (OSError, RuntimeError, ValueError) as error:
            raise ValueError(f"source outside declared {crate} root: {spelling}") from error
        return {variant: (roots[crate].logical / relative.as_posix()).as_posix()}
    external = EXTERNAL_ROOTS.get(crate)
    path = PurePosixPath(spelling)
    if (external is None or not path.is_absolute() or path.as_posix() != spelling
            or any(part in (".", "..") for part in spelling.split("/"))
            or not path.is_relative_to(external) or path == external):
        raise ValueError(f"unaudited external source identity: {crate}: {spelling}")
    return dict(name)


def canonicalize(document: dict, repo: Path, roots: dict[str, SourceRoot]) -> dict:
    if not isinstance(document, dict) or set(document) != {"charon_version", "translated", "has_errors"}:
        raise ValueError("unsupported Charon document schema")
    if document["charon_version"] != CHARON_VERSION:
        raise ValueError("Charon source identity version drift")
    if document["has_errors"] is not False:
        raise ValueError("Charon reported extraction errors")
    translated = document["translated"]
    if not isinstance(translated, dict) or not isinstance(translated.get("files"), list) or not translated["files"]:
        raise ValueError("unsupported Charon source file table")
    files = []
    identities = set()
    for index, source in enumerate(translated["files"]):
        if (not isinstance(source, dict) or set(source) != {"id", "name", "crate_name", "contents"}
                or type(source["id"]) is not int or source["id"] != index
                or not isinstance(source["crate_name"], str)
                or (source["contents"] is not None and not isinstance(source["contents"], str))):
            raise ValueError("unsupported Charon source file record")
        mapped = {**source, "name": canonical_name(source["crate_name"], source["name"], repo, roots)}
        identity = (mapped["crate_name"], next(iter(mapped["name"].values())))
        if identity in identities:
            raise ValueError("colliding canonical source identities")
        identities.add(identity)
        files.append(mapped)
    return {**document, "translated": {**translated, "files": files}}


def unique_object(pairs):
    result = {}
    for name, value in pairs:
        if name in result:
            raise ValueError(f"duplicate Charon JSON field: {name}")
        result[name] = value
    return result


def read_llbc(path: Path) -> dict:
    def invalid_constant(value):
        raise ValueError(f"invalid Charon JSON constant: {value}")
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object,
                      parse_constant=invalid_constant)


def prepare_llbc(original: Path, destination: Path, repo: Path) -> None:
    if original.resolve() == destination.resolve():
        raise ValueError("source identity must retain original Charon bytes")
    canonical = canonicalize(read_llbc(original), repo, discover_roots(repo))
    destination.write_text(json.dumps(canonical, ensure_ascii=False, separators=(",", ":"),
                                     allow_nan=False) + "\n", encoding="utf-8")
