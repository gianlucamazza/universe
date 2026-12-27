"""Regression and fault injection for the fourteen RC4 modules."""

from fractions import Fraction as F
from pathlib import Path

import pytest

from universe import batch_points as batch
from universe.points import points
from universe.proofs import batch_theorems, prove

ROOT = Path(__file__).resolve().parents[1]


def test_rc4_preserved():
    old = (ROOT / "tests/data/certificate-rc4.txt").read_text().splitlines()
    current = [f"{r.section}: {r.name}" for r in prove()]
    assert len(old) == 113 and current[:113] == old
    assert current[113:] == [f"Ricerca 2.0: {v[0]}" for v in batch.CLAIMS.values()]
    before = (ROOT / "tests/data/points-rc4.txt").read_text().splitlines()
    after = (ROOT / "points.txt").read_text().splitlines()
    assert len(before) == 177 and len(after) == 191
    assert before == [s for s in after if not s.startswith("research.batch.")]


def test_batch_values():
    table = points()
    assert len(batch.CLAIMS) == 14
    assert {k: v for k, v in table.items() if k.startswith("research.batch.")} == {
        "research.batch." + k: (v, F()) for k, (_, v) in batch.CLAIMS.items()
    }


@pytest.mark.parametrize("key", batch.CLAIMS)
def test_one_bad_output_fails_one_claim(monkeypatch, key):
    values = batch.batch_points()
    values[key] += 1
    monkeypatch.setattr(batch, "batch_points", lambda: values)
    assert [r.name for r in batch_theorems() if not r.holds] == [batch.CLAIMS[key][0]]
