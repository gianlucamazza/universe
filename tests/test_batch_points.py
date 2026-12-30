"""Regression and fault injection for the checked instances of the batch."""

from fractions import Fraction as F
from pathlib import Path

import pytest
from rc5_labels import corrected

from universe import batch_points as batch
from universe.points import points
from universe.proofs import batch_theorems, prove

ROOT = Path(__file__).resolve().parents[1]


def test_rc4_preserved():
    old = corrected((ROOT / "tests/data/certificate-rc4.txt").read_text()).splitlines()
    current = [f"{r.section}: {r.name}" for r in prove()]
    assert len(old) == 113 and current[:113] == old
    assert current[113:] == [f"Ricerca 2.0: {v[0]}" for v in batch.CLAIMS.values()]
    before = (ROOT / "tests/data/points-rc4.txt").read_text().splitlines()
    after = (ROOT / "points.txt").read_text().splitlines()
    assert len(before) == 177 and len(after) == 201
    assert before == [s for s in after if not s.startswith("research.batch.")]


def test_rc4b_preserved():
    # The 127 lines and 191 points of the tree before the ten modules added
    # after RC4: same names, same order of lines, same values.
    old = corrected((ROOT / "tests/data/certificate-rc4b.txt").read_text()).splitlines()
    current = [f"{r.section}: {r.name}" for r in prove()]
    assert len(old) == 127 and current[:127] == old
    assert len(batch.AFTER_RC4) == 10
    assert current[127:] == [
        f"Ricerca 2.0: {batch.CLAIMS[k][0]}" for k in batch.AFTER_RC4
    ]
    before = (ROOT / "tests/data/points-rc4b.txt").read_text().splitlines()
    after = (ROOT / "points.txt").read_text().splitlines()
    assert len(before) == 191 and len(after) == 201
    added = {f"research.batch.{k}" for k in batch.AFTER_RC4}
    assert before == [s for s in after if s.split()[0] not in added]
    assert {s.split()[0] for s in after} - {s.split()[0] for s in before} == added


def test_batch_values():
    table = points()
    assert len(batch.CLAIMS) == 24
    assert {k: v for k, v in table.items() if k.startswith("research.batch.")} == {
        "research.batch." + k: (v, F()) for k, (_, v) in batch.CLAIMS.items()
    }


@pytest.mark.parametrize("key", batch.CLAIMS)
def test_one_bad_output_fails_one_claim(monkeypatch, key):
    values = batch.batch_points()
    values[key] += 1
    monkeypatch.setattr(batch, "batch_points", lambda: values)
    assert [r.name for r in batch_theorems() if not r.holds] == [batch.CLAIMS[key][0]]
