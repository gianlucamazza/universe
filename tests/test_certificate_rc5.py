"""Compatibility with v2.0.0-rc.5 (d1c03a9), captured before extraction."""

import subprocess
import sys
from pathlib import Path

from universe import proofs

DATA = Path(__file__).parent / "data"


def test_rc5_lines_and_points():
    rows = proofs.prove()
    labels = (DATA / "certificate-rc5.txt").read_text().splitlines()
    assert len(labels) == 137
    assert [f"{r.section}: {r.name}" for r in rows] == labels
    assert all(r.holds for r in rows)
    snapshot = (DATA / "points-rc5.txt").read_bytes()
    assert len(snapshot.splitlines()) == 201
    assert (DATA.parents[1] / "points.txt").read_bytes() == snapshot


def test_rc5_cli():
    result = subprocess.run(
        [sys.executable, "-m", "universe"], capture_output=True, check=True
    )
    assert result.stdout == (DATA / "cli-rc5.txt").read_bytes()
    assert not result.stderr


def test_failed_line_exits_nonzero(monkeypatch, capsys):
    row = proofs.Theorem("Calcolo", "test", False, "diagnosi")
    monkeypatch.setattr(proofs, "prove", lambda world: [row])
    assert proofs.main() == 1
    output = capsys.readouterr().out
    assert "[FALLITO] test" in output and "diagnosi" in output
