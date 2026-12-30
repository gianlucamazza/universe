"""Every fully qualified Lean name cited by Python or the docs must exist."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CITED = re.compile(r"Universe\.([A-Z][A-Za-z]+)((?:\.[A-Za-z_0-9]+)+)")
DECL = re.compile(
    r"^(?:private\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_0-9.']+)",
    re.MULTILINE,
)
NAMESPACE = re.compile(r"^namespace\s+([A-Za-z_.]+)", re.MULTILINE)
EXPORT = re.compile(r"^export\s+\S+\s*\(([^)]*)\)", re.MULTILINE)


def _sources() -> list[Path]:
    return [
        *ROOT.glob("universe/**/*.py"),
        ROOT / "README.md",
        ROOT / "REFERENCE.md",
        *ROOT.glob("papers/*.md"),
        *ROOT.glob("researches/*.md"),
        *ROOT.glob("plans/*.md"),
    ]


def _declared(module: str) -> set[str]:
    path = ROOT / "Universe" / f"{module}.lean"
    if not path.exists():
        return set()
    text = path.read_text()
    names = set(DECL.findall(text))
    for namespace in NAMESPACE.findall(text):
        names.update(namespace.split("."))
    for exported in EXPORT.findall(text):
        names.update(exported.split())
    return names


def test_cited_lean_names_exist():
    missing = []
    for source in _sources():
        for module, path in CITED.findall(source.read_text()):
            # Il nome citato è l'ultima componente; le intermedie sono namespace.
            parts = path.strip(".").split(".")
            declared = _declared(module)
            if any(part not in declared for part in parts):
                missing.append(f"{source.relative_to(ROOT)}: Universe.{module}{path}")
    assert not missing, "\n".join(sorted(set(missing)))


def test_every_research_note_is_reachable():
    linked = set(
        re.findall(r"researches/([a-z\-]+\.md)", (ROOT / "REFERENCE.md").read_text())
    )
    for note in ROOT.glob("researches/*.md"):
        linked.update(re.findall(r"\(([a-z\-]+\.md)\)", note.read_text()))
    notes = {note.name for note in ROOT.glob("researches/*.md")}
    assert notes <= linked, sorted(notes - linked)
