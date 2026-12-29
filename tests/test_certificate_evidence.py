"""The review index must trace each shared key to the right certificate row."""

import re
from pathlib import Path

import pytest

from universe.batch_points import CLAIMS
from universe.certificate.evidence import RESEARCH, STABLE, evidence, point_links
from universe.certificate.research import RESEARCH_LINES
from universe.lean_map import LEAN

ROOT = Path(__file__).resolve().parents[1]


def test_exact_coverage():
    rows = list(evidence())
    assert len(rows) == len({row.name for row, *_ in rows}) == len(LEAN)
    actual = [key for *_, keys in rows for key in keys]
    expected = [
        line.split()[0] for line in (ROOT / "points.txt").read_text().splitlines()
    ]
    assert sorted(actual) == sorted(expected)
    assert len(set(actual)) == len(actual)
    assert all(keys for row, _, _, keys in rows if row.section == "Ricerca 2.0")


def test_labels_match_point_contracts():
    assert RESEARCH.keys() == RESEARCH_LINES.keys()
    for name, label in RESEARCH_LINES.items():
        assert f"Universe.ResearchPoints.{name}" in LEAN[label]
    for key, (label, _) in CLAIMS.items():
        assert f"Universe.BatchPoints.{key}_point" in LEAN[label]


def test_stable_sources_match_calculations():
    source = (ROOT / "universe/points.py").read_text()
    pairs = re.findall(r'# (Universe\.\S+)\s+"([^"]+)":', source)
    assert sorted(pairs) == sorted((t, k) for t, keys in STABLE.items() for k in keys)


def _check_research_bindings(source: str):
    # A key may have the same value as another. Also check the proof used
    # by its Lean table entry, independently of numerical agreement.
    entries = dict(re.findall(r'\("(research\.[^"]+)", (\w+)\)', source))
    for theorem, keys in point_links().items():
        for key in keys:
            if key.startswith("research.batch."):
                suffix = key.split(".")[-1]
                assert f'("{key}", ⟨BatchPoints.{suffix}Value, 0⟩)' in source
            elif key.startswith("research."):
                block = source.split(f"def {entries[key]} :", 1)[1].split("\ndef ", 1)[
                    0
                ]
                refs = set(re.findall(r"ResearchPoints\.(\w+_point)", block))
                assert refs == {theorem.split(".")[-1]}, key


def test_research_bindings_detect_wrong_proof():
    source = (ROOT / "Universe/Points.lean").read_text()
    _check_research_bindings(source)
    altered = source.replace(
        "ResearchPoints.visibility_point", "ResearchPoints.gain_point"
    )
    with pytest.raises(AssertionError, match="research.visibility"):
        _check_research_bindings(altered)
