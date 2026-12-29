"""Check repository-wide documentation and release metadata integrity."""

import re
import tomllib
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
MARKDOWN_LINK = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
CITATION_VERSION = re.compile(r"(?m)^version:\s*(\S+)\s*$")


def _documents() -> list[Path]:
    return [
        path
        for path in ROOT.rglob("*.md")
        if not any(part.startswith(".") for part in path.relative_to(ROOT).parts)
    ]


def _local_target(raw: str) -> str | None:
    target = raw.strip()
    if not target:
        return None
    if target.startswith("<"):
        end = target.find(">")
        if end < 0:
            return None
        target = target[1:end]
    else:
        target = target.split(maxsplit=1)[0]
    parsed = urlsplit(target)
    if parsed.scheme or parsed.netloc or parsed.path.startswith("/"):
        return None
    return unquote(parsed.path) or None


def test_markdown_links_exist():
    missing = []
    for document in _documents():
        for raw in MARKDOWN_LINK.findall(document.read_text()):
            target = _local_target(raw)
            if target is not None and not (document.parent / target).exists():
                missing.append(f"{document.relative_to(ROOT)}: {raw}")
    assert not missing, "\n".join(missing)


def _canonical_version(value: str) -> str:
    return value.replace("-rc.", "rc")


def test_release_versions_match():
    pyproject = tomllib.loads((ROOT / "pyproject.toml").read_text())
    lakefile = tomllib.loads((ROOT / "lakefile.toml").read_text())
    citation = CITATION_VERSION.search((ROOT / "CITATION.cff").read_text())
    assert citation is not None
    versions = {
        "pyproject.toml": pyproject["project"]["version"],
        "lakefile.toml": lakefile["version"],
        "CITATION.cff": citation.group(1),
    }
    canonical = {_canonical_version(value) for value in versions.values()}
    assert len(canonical) == 1, f"inconsistent release versions: {versions}"
