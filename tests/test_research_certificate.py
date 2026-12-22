from fractions import Fraction as F

from universe.points import points
from universe.proofs import prove


def test_research_certificate_spans_three_filoni_and_exact_points():
    results = {r.name: r.holds for r in prove()}
    for label in (
        "2.0: visibilità entangled ottima 576/625",
        "2.0: copie e parità, errori dei lettori",
        "2.0: le fasi +i e −i sono distinguibili con XX e XY",
        "2.0: errore esatto di una quadratura e limite sui campioni",
    ):
        assert results.get(label) is True
    table = points()
    assert table["research.visibility"] == (F(576, 625), F(0))
    assert table["research.copies.left"] == (F(0), F(0))
    assert table["research.parity.left"] == (F(1, 2), F(0))
    assert table["research.parity.xor"] == (F(0), F(0))
    assert table["research.phase.plus"] == (F(0), F(1))
    assert table["research.phase.minus"] == (F(0), F(-1))
    assert table["research.samples.error"] == (F(2, 5), F(0))
