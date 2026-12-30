"""Compatibility with v2.0.0-rc.5 (d1c03a9), captured before extraction."""

import subprocess
import sys
from pathlib import Path

from rc5_labels import CORRECTIONS, corrected

from universe import proofs

DATA = Path(__file__).parent / "data"


def test_rc5_lines_and_points():
    rows = proofs.prove()
    published = (DATA / "certificate-rc5.txt").read_text()
    labels = corrected(published).splitlines()
    assert len(labels) == 137 and len(CORRECTIONS) == 4
    assert all(published.count(old) == 1 for old in CORRECTIONS)
    changed = zip(published.splitlines(), labels, strict=True)
    assert [i for i, (a, b) in enumerate(changed, 1) if a != b] == [102, 103, 124, 136]
    assert [f"{r.section}: {r.name}" for r in rows] == labels
    assert all(r.holds for r in rows)
    snapshot = (DATA / "points-rc5.txt").read_bytes()
    assert len(snapshot.splitlines()) == 201
    assert (DATA.parents[1] / "points.txt").read_bytes() == snapshot


def test_rc5_cli():
    published = (DATA / "cli-rc5.txt").read_bytes().decode()
    result = subprocess.run(
        [sys.executable, "-m", "universe"], capture_output=True, check=True
    )
    assert result.stdout == corrected(published).encode()
    assert not result.stderr


def test_failed_line_exits_nonzero(monkeypatch, capsys):
    row = proofs.Theorem("Calcolo", "test", False, "diagnosi")
    monkeypatch.setattr(proofs, "prove", lambda world: [row])
    assert proofs.main() == 1
    output = capsys.readouterr().out
    assert "[FALLITO] test" in output and "diagnosi" in output
