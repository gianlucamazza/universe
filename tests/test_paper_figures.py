"""Recompute the plotted examples over exact fractions."""

from fractions import Fraction as F
from pathlib import Path

PAPERS = Path(__file__).resolve().parents[1] / "papers"


def figure(name):
    return (PAPERS / name / "figure.tex").read_text()


def test_rational_gates():
    diagram = figure("arithmetic-attainment")
    previous = F(0)
    for p in (F(0), F(1, 4), F(1, 3), F(4, 11)):
        x = y = 2 * p / (1 + 2 * p**2)
        z = (1 - 2 * p**2) / (1 + 2 * p**2)
        assert x**2 + y**2 + z**2 == 1
        value = (x + y + z) ** 2 / 4
        assert previous < value < F(3, 4)
        assert str(p) in diagram and str(value) in diagram
        previous = value


def test_reversal():
    diagram = figure("recovery-objectivity")

    def flip(word, source, target):
        return word ^ (((word >> source) & 1) << target)

    for bit in (0, 1):
        friend = flip(bit << 2, 2, 1)
        copied = flip(friend, 1, 0)
        partial = flip(copied, 2, 1)
        full = flip(flip(copied, 1, 0), 2, 1)
        assert partial == 5 * bit and full == 4 * bit
        assert f"{partial:03b}" in diagram and f"{full:03b}" in diagram
    assert str(F(3, 5) ** 4 + F(4, 5) ** 4) in diagram


def test_affinity_boundary():
    diagram = figure("minimum-joint-affinity")
    for j in range(151):
        e = F(j, 300)
        left, right = 4 * e**2, e * (1 - 2 * e)
        assert (left <= right) == (e <= F(1, 6))
        assert 0 <= min(left, right) <= 4 * e * (1 - e) <= 1
    e = F(9, 25)
    assert e * (1 - 2 * e) == F(".1008") and ".1008" in diagram
    assert 4 * e * (1 - e) == F(".9216") and ".9216" in diagram
