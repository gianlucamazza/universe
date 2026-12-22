from fractions import Fraction as F

import pytest

from universe import research_points as research
from universe.effects_general import Hermitian
from universe.points import points
from universe.proofs import prove, research_theorems
from universe.research_points import EXAMPLE
from universe.ring import Gauss, g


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


JOINT = "2.0: due lettori a errore 9/25, limite congiunto minimo 63/625 mai raggiunto"
EFFECTS = "2.0: quattro calibrazioni fissano la risposta su un effetto non diagonale"
OPTIMUM = "2.0: ottimo con due parole accessibili, massimo 576/625 raggiunto"
OBSTRUCTED = "2.0: matrice ostruita, estremo 3/4 mai raggiunto e porta a 121/162"
TRIPLE = "2.0: tre lettori a errore 9/25, limite congiunto zero e informazione uno"
DECODER = "2.0: decodificatore a errore 1/5, il tetto 4e(1−e) = 16/25 è raggiunto"
SECOND = (JOINT, EFFECTS, OPTIMUM, OBSTRUCTED, TRIPLE, DECODER)


def _failed() -> set[str]:
    return {r.name for r in research_theorems() if not r.holds}


def test_second_batch_lines_and_points():
    results = {r.name: r.holds for r in research_theorems()}
    assert all(results.get(label) is True for label in SECOND)
    table = points()
    expected = {
        "research.joint.least": F(63, 625),
        "research.joint.near": F(63, 625) - F(18, 600625),
        "research.effects.response": F(11, 125),
        "research.effects.y.zero": F(1, 2),
        "research.effects.y.one": F(1),
        "research.optimum.value": F(576, 625),
        "research.obstructed.value": F(121, 162),
        "research.triple.overlap": F(0),
        "research.triple.error": F(9, 25),
        "research.triple.information": F(1),
        "research.decoder.error": F(1, 5),
        "research.decoder.information": F(9, 25),
        "research.decoder.visibility": F(16, 25),
    }
    for key, value in expected.items():
        assert table[key] == (value, F(0))
    assert len([key for key in table if key.startswith("research.")]) == 20


def test_second_batch_evidence():
    joint = research.joint_point()
    assert joint.bound == joint.least == F(63, 625) < joint.mirrored
    assert not joint.norm and joint.gap == F(18, 600625)
    assert research.effects_point().calibrations == (1, F(9, 25), F(1, 2), F(1, 50))
    blocked = research.obstructed_point()
    assert blocked.point.attained is None and blocked.cut == (True, False)
    # The witness state has the amplitudes of Universe.TripleReaders.witness.
    u, v = research.triple_state()
    assert u[0] == g(F(6, 10), F(3, 10)) and u[8] == g(F(1, 10))
    assert v[7] == u[0] and v[15] == u[8] and v[1] == v[2] == v[4] == u[3]


def test_a_farther_state_fails_the_joint_line(monkeypatch):
    # (5/2, 1/2) is on the conic but its state stays below 62/625.
    monkeypatch.setattr(research, "NEAR", (F(5, 2), F(1, 2)))
    assert research.joint_point().near == F(63, 625) - F(18, 2500)
    assert _failed() == {JOINT}


def test_a_point_off_the_conic_is_rejected(monkeypatch):
    monkeypatch.setattr(research, "NEAR", (F(1), F(1)))
    with pytest.raises(ValueError):
        research.joint_point()
    assert JOINT in _failed()


def test_another_effect_or_state_fails_the_effects_line(monkeypatch):
    flipped = Hermitian(F(3, 5), F(2, 5), Gauss(F(1, 5), F(2, 5)))
    monkeypatch.setattr(research, "EFFECT", flipped)
    assert research.effects_point().response == F(107, 125)
    assert _failed() == {EFFECTS}
    monkeypatch.undo()
    monkeypatch.setattr(research, "BLOCH", (F(0), F(24, 25), F(-7, 25)))
    assert _failed() == {EFFECTS}


def test_a_formula_that_drops_y_fails_the_effects_line(monkeypatch):
    def without_y(unit, up, x_plus, y_plus):
        return original(unit, up, x_plus, unit / 2)

    original = research.effects.linear_response
    monkeypatch.setattr(research.effects, "linear_response", without_y)
    assert _failed() == {EFFECTS}


def test_another_gate_fails_the_optimum_line(monkeypatch):
    # With ω = i in place of −i the construction is not a unitary gate.
    monkeypatch.setattr(research, "OPTIMUM_GATE", (g(0, 1), g(F(24, 25))))
    assert not research.optimum_point().unitary
    assert _failed() == {OPTIMUM}
    monkeypatch.undo()
    # The identity is unitary and reaches only F = 288/625.
    identity = ((g(1), g()), (g(), g(1)))
    monkeypatch.setattr(research.optimal, "gate", lambda m, omega, c: identity)
    monkeypatch.setattr(research.optimal, "optimum", lambda m: None)
    assert research.optimum_point().value == F(288, 625)
    assert _failed() == {OPTIMUM}


def test_a_gate_that_is_not_unitary_fails_the_obstructed_line(monkeypatch):
    omega, x, y = research.OBSTRUCTED_GATE
    monkeypatch.setattr(research, "OBSTRUCTED_GATE", (omega, g(0, F(-8, 9)), y))
    assert not research.obstructed_point().point.unitary
    assert _failed() == {OBSTRUCTED}
    monkeypatch.undo()
    # A unitary gate with a smaller value fails as well.
    monkeypatch.setattr(research, "OBSTRUCTED_GATE", (g(1), x, y))
    assert research.obstructed_point().point.unitary
    assert _failed() == {OBSTRUCTED}


def test_an_attained_bound_fails_the_obstructed_line(monkeypatch):
    # For the example matrix the bound is a maximum: no obstruction to certify.
    monkeypatch.setattr(research, "OBSTRUCTED", research.optimal.cross(*EXAMPLE, 1))
    assert research.obstructed_point().point.attained == F(576, 625)
    assert _failed() == {OBSTRUCTED}


def test_another_witness_fails_the_triple_line(monkeypatch):
    # Moving one word to the wrong parity keeps the norm and breaks the law.
    word, seen, hidden = research.TRIPLE[1]
    moved = (research.TRIPLE[0], ((0, 0, 1), seen, hidden), *research.TRIPLE[2:])
    monkeypatch.setattr(research, "TRIPLE", moved)
    assert research.triple_point().overlap != g()
    assert _failed() == {TRIPLE}


def test_another_table_or_gain_fails_the_decoder_line(monkeypatch):
    table = {False: (F(3, 4), F(1, 4)), True: (F(1, 4), F(3, 4))}
    monkeypatch.setattr(research, "DECODER_TABLE", table)
    assert research.decoder_point().error == F(1, 4)
    assert _failed() == {DECODER}
    monkeypatch.undo()
    # A gain above √(PQ) is not compatible with the two laws.
    gain = {False: g(F(1, 2)), True: g(F(1, 2))}
    monkeypatch.setattr(research, "DECODER_GAIN", gain)
    assert not research.decoder_point().compatible
    assert _failed() == {DECODER}
    monkeypatch.undo()
    # A smaller compatible gain does not meet the ceiling.
    gain = {False: g(F(1, 5)), True: g(F(1, 5))}
    monkeypatch.setattr(research, "DECODER_GAIN", gain)
    assert research.decoder_point().compatible
    assert _failed() == {DECODER}


def test_the_research_section_is_the_tail_of_the_certificate():
    assert prove()[-10:] == research_theorems()
