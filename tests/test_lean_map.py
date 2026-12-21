"""Every certificate line is tied to Lean theorems that exist."""

import re
from pathlib import Path

from universe.lean_map import LEAN
from universe.proofs import prove

ROOT = Path(__file__).resolve().parent.parent
DECL = re.compile(
    r"^\s*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_0-9.']+)",
    re.MULTILINE,
)


def _declared(module: str) -> set[str]:
    path = ROOT / "Universe" / f"{module}.lean"
    return set(DECL.findall(path.read_text())) if path.exists() else set()


def test_every_line_is_mapped():
    names = [theorem.name for theorem in prove()]
    assert sorted(LEAN) == sorted(names)
    assert all(LEAN[name] for name in names)


def test_every_lean_name_exists():
    missing = []
    for line, theorems in LEAN.items():
        for full in theorems:
            _, module, *rest = full.split(".")
            if rest[-1] not in _declared(module):
                missing.append(f"{line}: {full}")
    assert not missing, "\n".join(missing)


def _check_contracts(text: str):
    claims = re.findall(r"^-- claim (.+)\n-- refs (.+)$", text, re.MULTILINE)
    assert len(claims) == len(LEAN)
    assert {line: tuple(refs.split()) for line, refs in claims} == LEAN
    names = re.findall(r"^contract ([\w.]+) :$", text, re.MULTILINE)
    assert sorted(names) == sorted({ref for refs in LEAN.values() for ref in refs})


def test_lean_contracts_match_reviewed_map():
    _check_contracts((ROOT / "Contracts.lean").read_text())


def test_existing_but_unrelated_theorem_does_not_pass():
    import pytest

    source = (ROOT / "Contracts.lean").read_text()
    changed = source.replace(
        "-- refs Universe.Qubit.hamiltonian_dagger",
        "-- refs Universe.Qubit.hamiltonian_sq",
        1,
    )
    assert changed != source
    with pytest.raises(AssertionError):
        _check_contracts(changed)
