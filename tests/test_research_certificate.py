from fractions import Fraction as F
from pathlib import Path

import pytest

from universe import research_points as research
from universe.effects_general import Hermitian
from universe.effects_qutrit import Hermitian3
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
    assert prove()[-55:] == research_theorems()


TWO = "2.0: due lettori diseguali, il taglio minimo è 16/81 misto e 16/125 speculare"
THREE = "2.0: tre lettori diseguali, affinità zero e 9/25 a errore congiunto 1/10"
SHAPLEY = "2.0: copie e parità, stessa quota di Shapley 49/1250 e dividendi ∓49/625"
GAIN = "2.0: guadagno ignoto, rischi 41/25 e 41/50 e visibilità stimata 9/25"
NOISE = "2.0: canali di rumore, fattori 9/25 e 16/25 e tetto 576/625 raggiunto"
QUTRIT = "2.0: nove calibrazioni fissano la risposta 13/81 su un effetto del qutrit"
THIRD = (TWO, THREE, SHAPLEY, GAIN, NOISE, QUTRIT)


def test_third_batch_lines_and_points():
    results = {r.name: r.holds for r in research_theorems()}
    assert all(results.get(label) is True for label in THIRD)
    table = points()
    expected = {
        "research.unequal.two.mixed": F(16, 81),
        "research.unequal.two.specular": F(16, 125),
        "research.unequal.three.information": F(1),
        "research.unequal.three.error": F(1, 10),
        "research.unequal.three.affinity": F(9, 25),
        "research.shapley.share": F(49, 1250),
        "research.shapley.redundancy": F(-49, 625),
        "research.shapley.synergy": F(49, 625),
        "research.shapley.triple": F(8677, 10000),
        "research.gain.risk.one": F(41, 25),
        "research.gain.risk.two": F(41, 50),
        "research.gain.second": F(59, 50),
        "research.gain.visibility": F(9, 25),
        "research.noise.phase": F(9, 25),
        "research.noise.depolarize": F(16, 25),
        "research.noise.purified": F(576, 625),
        "research.noise.majority": F(7, 250),
        "research.qutrit.response": F(13, 81),
        "research.qutrit.y.mixed": F(1, 3),
        "research.qutrit.y.tilted": F(0),
    }
    for key, value in expected.items():
        assert table[key] == (value, F(0))


def test_third_batch_evidence():
    # The cut decides both ways: the mixed corner for one pair of errors,
    # the specular corner for the other.
    mixed = research.two_unequal_point(research.TWO_MIXED)
    specular = research.two_unequal_point(research.TWO_SPECULAR)
    assert mixed.mixed < mixed.specular < mixed.far
    assert specular.specular < specular.mixed < specular.far
    # 16/125 is not a rational square: the helper uses the common product.
    assert research.optimal.rational_sqrt(specular.least) is None
    a, b = research.TWO_SPECULAR
    corner = research.two_corner(a, b, F(0), F(0))
    assert sorted(p * q for p, q in corner.values()) == [0, 0, a * b, a * b]
    assert research.squared_affinity(research.two_corner(a, b, F(0), a / 2)) is None
    # The three errors are outside the triangle inequalities.
    x, y, z = research.THREE_ERRORS
    assert x + y < z
    assert research.gain_point().formula == (F(41, 25), F(41, 50))
    assert research.noise_point().product == F(729, 15625)
    state = research.qutrit.projector(research.QUTRIT_STATE)
    assert state == Hermitian3(
        F(1, 9), F(4, 9), F(4, 9), g(0, F(-2, 9)), g(F(2, 9)), g(0, F(4, 9))
    )


def test_other_errors_fail_the_two_readers_line(monkeypatch):
    # With the errors of the specular pair the mixed corner does not decide.
    monkeypatch.setattr(research, "TWO_MIXED", research.TWO_SPECULAR)
    assert _failed() == {TWO}
    monkeypatch.undo()
    monkeypatch.setattr(research, "TWO_SPECULAR", (F(2, 9), F(5, 18)))
    assert _failed() == {TWO}
    monkeypatch.undo()
    # Errors out of order are rejected.
    monkeypatch.setattr(research, "TWO_MIXED", (F(5, 18), F(2, 9)))
    with pytest.raises(ValueError):
        research.two_unequal_point(research.TWO_MIXED)
    assert TWO in _failed()


def test_a_wrong_minimizer_fails_the_two_readers_line(monkeypatch):
    # Always taking the specular corner is wrong where the mixed one decides.
    def specular(errors):
        a, b = errors
        return research.two_corner(a, b, F(0), F(0))

    monkeypatch.setattr(research.unequal, "two_reader_minimum_table", specular)
    assert research.two_unequal_point(research.TWO_MIXED).least == F(20, 81)
    assert not research.two_unequal_point(research.TWO_MIXED).interior
    assert _failed() == {TWO}


def test_other_errors_fail_the_three_readers_line(monkeypatch):
    monkeypatch.setattr(research, "THREE_DELTA", F(1, 5))
    with pytest.raises(ValueError):
        research.three_unequal_point()
    assert THREE in _failed()
    monkeypatch.undo()
    monkeypatch.setattr(research, "THREE_DELTA", F(1, 50))
    assert research.three_unequal_point().affinity == F(49, 625)
    assert _failed() == {THREE}
    monkeypatch.undo()
    monkeypatch.setattr(research, "THREE_ERRORS", (F(1, 5), F(1, 4), F(9, 20)))
    assert research.three_unequal_point().affinity == F(9, 25)
    assert _failed() == {THREE}


def test_other_tables_fail_the_shapley_line(monkeypatch):
    monkeypatch.setattr(research, "SHAPLEY_MASSES", (F(1, 2), F(1, 2)))
    assert research.shapley_point().joint == (0, 0)
    assert _failed() == {SHAPLEY}
    monkeypatch.undo()
    monkeypatch.setattr(research, "SHAPLEY_ERROR", F(1, 5))
    assert research.shapley_point().triple == (F(1, 3),) * 3
    assert _failed() == {SHAPLEY}
    monkeypatch.undo()
    # Copies in place of the parity pair: no synergy.
    monkeypatch.setattr(
        research.shapley, "parity_pair_table", research.shapley.copies_table
    )
    assert research.shapley_point().synergy == F(-49, 625)
    assert _failed() == {SHAPLEY}


def test_another_coherence_fails_the_gain_line(monkeypatch):
    monkeypatch.setattr(research, "GAIN_COHERENCE", g(F(4, 5)))
    assert research.gain_point().risks == (F(34, 25), F(17, 25))
    assert _failed() == {GAIN}
    monkeypatch.undo()
    # A factor that is not a phase changes the modulus and the risk.
    monkeypatch.setattr(research, "GAIN_PHASE", g(F(1, 2)))
    assert research.gain_point().rotated != research.gain_point().risks
    assert _failed() == {GAIN}


def test_a_biased_visibility_fails_the_gain_line(monkeypatch):
    # Without the correction the estimator of |a|² is E|â|² = 59/50.
    monkeypatch.setattr(
        research.gains, "expected_visibility", research.gains.enumerated_second_moment
    )
    assert _failed() == {GAIN}


def test_other_channels_fail_the_noise_line(monkeypatch):
    monkeypatch.setattr(research, "NOISE_FLIP", F(1, 10))
    assert research.noise_point().phase == F(16, 25)
    assert _failed() == {NOISE}
    monkeypatch.undo()
    monkeypatch.setattr(research, "NOISE_ANCILLA", (F(5, 13), F(12, 13)))
    assert research.noise_point().realized
    assert _failed() == {NOISE}
    monkeypatch.undo()
    monkeypatch.setattr(research, "NOISE_MAJORITY", F(1, 5))
    assert research.noise_point().majority == F(13, 125)
    assert _failed() == {NOISE}
    monkeypatch.undo()
    # The mirrored ancilla is the flip 16/25 and reaches the same value.
    monkeypatch.setattr(research, "NOISE_ANCILLA", (F(3, 5), F(4, 5)))
    assert _failed() == set()


def test_an_ancilla_left_alone_fails_the_noise_line(monkeypatch):
    def unswapped(a, b):
        u, v = research.noise.purified_branches(a, b)
        return sum((x.conj() * y for x, y in zip(u, v, strict=True)), g())

    monkeypatch.setattr(research.noise, "purified_gain", unswapped)
    assert research.noise_point().purified == 0
    assert _failed() == {NOISE}


def test_another_state_or_effect_fails_the_qutrit_line(monkeypatch):
    state = (g(F(1, 3)), g(F(2, 3)), g(F(2, 3)))
    monkeypatch.setattr(research, "QUTRIT_STATE", state)
    assert research.qutrit_point().response == F(25, 81)
    assert _failed() == {QUTRIT}
    monkeypatch.undo()
    monkeypatch.setattr(research, "QUTRIT_EFFECT", (g(F(1, 3)), g(F(1, 3)), g()))
    assert research.qutrit_point().effect
    assert _failed() == {QUTRIT}
    monkeypatch.undo()
    # A projector of norm above one is not an effect.
    monkeypatch.setattr(research, "QUTRIT_EFFECT", (g(F(2, 3)),) * 3)
    with pytest.raises(ValueError):
        research.qutrit_point()
    assert QUTRIT in _failed()


def test_a_formula_that_drops_a_calibration_fails_the_qutrit_line(monkeypatch):
    def without_x12(values):
        return original([*values[:7], values[0] / 2, values[8]])

    original = research.qutrit.linear_response
    monkeypatch.setattr(research.qutrit, "linear_response", without_x12)
    assert _failed() == {QUTRIT}


MAXIMUM = "2.0: porta massima allineata sull'esempio, traccia 24/25 e valore 576/625"
POLAR = "2.0: certificato polare, tetto 576/625 raggiunto e 3/4 non è una norma"
COLLECTIVE = (
    "2.0: due copie, effetto collettivo a errore 11/16 e limite 25/256 raggiunto"
)
NCOPIES = (
    "2.0: tre copie a maggioranza, somma errori 26/125, guadagno² sotto 11529/15625"
)
TIGHTNESS = (
    "2.0: moduli diversi, infedeltà 1/10; su altra coppia guadagno² 9/16 sotto 3/4"
)
RECORDS = "2.0: rumore su due registri, masse 9/100 e 144/625, smorzamento a 16/25"
KRAUS = "2.0: canali di Kraus, flip correlato a 16/25 e rotazione 49/50 contro 1/2"
ADAPTIVE = "2.0: guadagno ignoto, il rischio della direzione scalata va da 9/5 a 41/50"
BLOCKS = "2.0: blocchi contro ogni effetto, errore minimo 72/25 e frammento cieco a 4"
REDUNDANCY = (
    "2.0: ridondanza dei blocchi (2, 2, 1), zero sotto 9/25, tre da lì e 5 da 1/2"
)
DIMENSION = (
    "2.0: sedici calibrazioni fissano la risposta 1/2 su un effetto di due qubit"
)
STATE = "2.0: stato normalizzato, la traccia rende la calibrazione diagonale 2/5"
MINIMAL = (
    "2.0: due stati di un qubit diversi su una sola calibrazione, 11/20 contro 1/2"
)
PSD = "2.0: decisione di positività, pivot −3 rifiutato e pivot singolare 0 ammesso"
REALIZATION = "2.0: la legge (1/4, 3/4) è realizzata con un bit ancillare e non senza"
FOURTH = (
    MAXIMUM,
    POLAR,
    COLLECTIVE,
    NCOPIES,
    TIGHTNESS,
    RECORDS,
    KRAUS,
    ADAPTIVE,
    BLOCKS,
    REDUNDANCY,
    DIMENSION,
    STATE,
    MINIMAL,
    PSD,
    REALIZATION,
)


def test_fourth_batch_lines_and_points():
    results = {r.name: r.holds for r in research_theorems()}
    assert all(results.get(label) is True for label in FOURTH)
    table = points()
    expected = {
        "research.maximum.gain": F(24, 25),
        "research.maximum.value": F(576, 625),
        "research.polar.upper": F(576, 625),
        "research.polar.obstructed": F(3, 4),
        "research.collective.error": F(11, 16),
        "research.collective.gain": F(25, 256),
        "research.collective.antipodal": F(2, 5),
        "research.ncopies.vote": F(26, 125),
        "research.ncopies.bound": F(11529, 15625),
        "research.ncopies.four": F(7, 8),
        "research.tightness.infidelity": F(1, 10),
        "research.tightness.loose": F(9, 50),
        "research.tightness.gain": F(9, 16),
        "research.tightness.bound": F(3, 4),
        "research.records.flip": F(9, 100),
        "research.records.damp": F(144, 625),
        "research.records.purified": F(16, 25),
        "research.records.during": F(1, 10),
        "research.kraus.correlated": F(16, 25),
        "research.kraus.rotation.plus": F(49, 50),
        "research.kraus.rotation.mixed": F(1, 2),
        "research.kraus.damp": F(9, 25),
        "research.adaptive.risk.one": F(9, 5),
        "research.adaptive.risk.best": F(41, 50),
        "research.blocks.trace": F(4),
        "research.blocks.error": F(72, 25),
        "research.blocks.blind": F(4),
        "research.redundancy.threshold": F(9, 25),
        "research.redundancy.blocks": F(3),
        "research.redundancy.bits": F(5),
        "research.dimension.response": F(1, 2),
        "research.dimension.x": F(2, 5),
        "research.dimension.y": F(7, 10),
        "research.state.trace": F(1),
        "research.state.diagonal": F(2, 5),
        "research.minimal.bumped": F(11, 20),
        "research.minimal.flat": F(1, 2),
        "research.minimal.count": F(3),
        "research.psd.pivot.indefinite": F(-3),
        "research.psd.pivot.singular": F(0),
        "research.realization.mass.zero": F(1, 4),
        "research.realization.mass.one": F(3, 4),
    }
    assert len(expected) == 42
    for key, value in expected.items():
        assert table[key] == (value, F(0))
    assert len([key for key in table if key.startswith("research.")]) == 106
    assert len(table) == 201


def test_fourth_batch_keeps_the_earlier_points():
    # The 135 points of the release candidate keep their names and values.
    root = Path(__file__).resolve().parent.parent
    before = (root / "tests" / "data" / "points-rc2.txt").read_text().splitlines()
    after = (root / "tests" / "data" / "points-rc4.txt").read_text().splitlines()
    assert len(before) == 135 and len(after) == 177
    assert set(before) <= set(after)
    added = sorted(set(after) - set(before))
    assert len(added) == 42 and all(line.startswith("research.") for line in added)


def test_fourth_batch_keeps_the_earlier_lines():
    root = Path(__file__).resolve().parent.parent
    before = (root / "tests" / "data" / "certificate-rc2.txt").read_text().splitlines()
    names = [f"{r.section}: {r.name}" for r in prove()]
    assert len(before) == 98 and names[:98] == before
    assert [name.split(": ", 1)[1] for name in names[98:113]] == list(FOURTH)


def test_fourth_batch_evidence():
    # The example matrix is diagonal with equal moduli: the root is I/2.
    best = research.maximum_point()
    assert best.gain == g(F(24, 25)) and best.value == research.MAXIMUM_VALUE
    # The adaptive policy reaches the collective optimum of two copies.
    pair = research.collective_point()
    assert pair.adaptive == pair.error and (1 - pair.error) ** 2 == pair.bound
    # Three copies beat the bound for one and for two copies, 9/25.
    copies = research.joint_copies_point()
    assert F(9, 25) < (1 - copies.vote) ** 2 < copies.bound
    # The correlated ceiling is above the product ceiling of independent flips.
    channel = research.kraus_point()
    assert channel.product < channel.ceiling
    # Normalization returns the calibration that was left out.
    state = research.state_point()
    assert state.diagonal == state.measured
    # The effect of two qubits is a normalized projector outside the grid.
    effect = research.dimension_effect()
    n = len(effect)
    assert research.dimension.trace(effect, research.dimension.identity(n)) == 1
    grid = {research.dimension.calibration(n, k, j) for k in range(n) for j in range(n)}
    assert effect not in grid
    # 3/4 is a sum of four rational squares and not of two.
    assert sum(x * x for x in (F(1, 2), F(1, 2), F(1, 2), F(0))) == F(3, 4)
    assert research.optimal.two_squares(F(3, 4)) is None


def test_another_gate_fails_the_maximum_line(monkeypatch):
    # The identity is unitary and not aligned with the example matrix.
    monkeypatch.setattr(research, "MAXIMUM_GATE", ((g(1), g()), (g(), g(1))))
    point = research.maximum_point()
    assert (point.gain, point.value) == (g(F(12, 25), F(12, 25)), F(288, 625))
    assert point.unitary and not point.aligned
    assert _failed() == {MAXIMUM}
    monkeypatch.undo()
    # Twice the gate has the alignment and is not unitary.
    monkeypatch.setattr(research, "MAXIMUM_GATE", ((g(2), g()), (g(), g(0, -2))))
    assert research.maximum_point().aligned and not research.maximum_point().unitary
    assert _failed() == {MAXIMUM}


def test_a_wrong_root_is_rejected(monkeypatch):
    root = ((g(F(1, 4)), g()), (g(), g(F(3, 4))))
    monkeypatch.setattr(research, "MAXIMUM_ROOT", root)
    with pytest.raises(ValueError):
        research.polar_point()
    assert {MAXIMUM, POLAR} <= _failed()


def test_another_value_fails_the_polar_line(monkeypatch):
    # The example matrix in place of the obstructed one: 576/625 is a norm.
    monkeypatch.setattr(
        research, "POLAR_OBSTRUCTED", research.optimal.cross(*research.EXAMPLE, 1)
    )
    assert research.polar_point().norm
    assert _failed() == {POLAR}


def test_other_coherences_fail_the_collective_line(monkeypatch):
    monkeypatch.setattr(research, "COLLECTIVE_ANTIPODAL", g(F(4, 5)))
    assert research.collective_point().antipodal == F(1, 5)
    assert _failed() == {COLLECTIVE}
    monkeypatch.undo()
    # The pair is shared with the four-outcome measurement on one copy.
    monkeypatch.setattr(research, "COLLECTIVE", (g(F(3, 5)), g(F(-3, 5))))
    assert _failed() == {COLLECTIVE, NCOPIES}


def test_a_product_effect_fails_the_collective_line(monkeypatch):
    def product(a, b):
        return research.collective.projector((g(1),) * 4)

    monkeypatch.setattr(research.collective, "optimal_effect", product)
    assert research.collective_point().error > F(11, 16)
    assert _failed() == {COLLECTIVE}


def test_two_copies_fail_the_joint_copies_line(monkeypatch):
    monkeypatch.setattr(research, "JOINT_COPIES", (g(F(3, 5)), 2))
    assert research.joint_copies_point().vote == F(2, 5)
    assert _failed() == {NCOPIES}


def test_another_multiplier_fails_the_tightness_line(monkeypatch):
    monkeypatch.setattr(research, "TIGHT", (g(F(3, 5)), g(), F(1)))
    assert research.tightness_point().infidelity == F(9, 50)
    assert _failed() == {TIGHTNESS}
    monkeypatch.undo()
    # A multiplier above 5/4 has negative slack: no certificate.
    monkeypatch.setattr(research, "TIGHT", (g(F(3, 5)), g(), F(3, 2)))
    with pytest.raises(ValueError):
        research.tightness_point()
    assert TIGHTNESS in _failed()


def test_other_noise_fails_the_records_line(monkeypatch):
    monkeypatch.setattr(research, "RECORDS_FLIP", F(1, 5))
    assert research.records_point().flip == F(4, 25)
    assert _failed() == {RECORDS}
    monkeypatch.undo()
    monkeypatch.setattr(research, "RECORDS_DAMP", (F(4, 5), F(3, 5)))
    assert research.records_point().purified == F(9, 25)
    assert _failed() == {RECORDS}
    monkeypatch.undo()
    monkeypatch.setattr(research, "RECORDS_DURING", F(1, 10))
    assert research.records_point().during == g(F(1, 20))
    assert _failed() == {RECORDS}


def test_other_channels_fail_the_kraus_line(monkeypatch):
    monkeypatch.setattr(research, "KRAUS_FLIP", F(1, 10))
    assert research.kraus_point().ceiling == F(9, 25)
    assert _failed() == {KRAUS}
    monkeypatch.undo()
    monkeypatch.setattr(research, "KRAUS_DAMP", F(4, 5))
    assert research.kraus_point().damp == F(16, 25)
    assert _failed() == {KRAUS}
    monkeypatch.undo()

    # Independent flips in place of the joint one: the product ceiling holds.
    def independent(p):
        return research.kraus.on_each(research.kraus.flip_terms(p))

    monkeypatch.setattr(research.kraus, "joint_flip_terms", independent)
    assert research.kraus_point().correlated == F(256, 625)
    assert _failed() == {KRAUS}


def test_another_scale_fails_the_adaptive_line(monkeypatch):
    monkeypatch.setattr(research, "ADAPTIVE_SCALE", F(1, 2))
    assert research.adaptive_point().risks == (F(9, 5), F(9, 10))
    assert not research.adaptive_point().least
    assert _failed() == {ADAPTIVE}
    monkeypatch.undo()
    monkeypatch.setattr(research, "ADAPTIVE", (g(F(4, 5)), g(1)))
    assert _failed() == {ADAPTIVE}


def test_other_fragments_fail_the_blocks_line(monkeypatch):
    # With a whole block in view the second fragment is not blind.
    monkeypatch.setattr(research, "BLOCKS_BLIND", ((1, 1, 0), (1, 1, 1)))
    assert research.blocks_point().blind_optimum < research.blocks_point().blind
    assert _failed() == {BLOCKS}
    monkeypatch.undo()
    # The amplitudes are shared with the redundancy count.
    monkeypatch.setattr(research, "BLOCKS", (F(12, 13), F(5, 13)))
    assert research.redundancy_point().threshold == F(25, 169)
    assert _failed() == {BLOCKS, REDUNDANCY}


def test_other_blocks_fail_the_redundancy_line(monkeypatch):
    monkeypatch.setattr(research, "REDUNDANCY_SIZES", (2, 2))
    assert research.redundancy_point().counts == (0, 2, 4)
    assert _failed() == {REDUNDANCY}


def test_a_wrong_count_fails_the_redundancy_line(monkeypatch):
    # Counting the fragments without asking that they be disjoint.
    monkeypatch.setattr(research.counting, "packing", len)
    assert research.redundancy_point().counts[1] > 3
    assert _failed() == {REDUNDANCY}


def test_another_effect_fails_the_dimension_line(monkeypatch):
    vector = (g(1), g(1), g(), g(1))
    monkeypatch.setattr(research, "DIMENSION_VECTOR", vector)
    assert research.dimension_point().response == F(3, 10)
    assert _failed() == {DIMENSION}


def test_another_state_fails_the_dimension_lines(monkeypatch):
    # An indefinite matrix of trace one: Hermitian, with a coherence too large.
    rows = [list(row) for row in research.DIMENSION_STATE]
    rows[0][3], rows[3][0] = g(0, F(-1, 2)), g(0, F(1, 2))
    monkeypatch.setattr(research, "DIMENSION_STATE", tuple(map(tuple, rows)))
    assert not research.state_point().state
    assert _failed() == {DIMENSION, STATE, PSD}


def test_another_missing_diagonal_fails_the_state_line(monkeypatch):
    monkeypatch.setattr(research, "STATE_MISSING", 1)
    assert research.state_point().diagonal == F(1, 10)
    assert _failed() == {STATE}


def test_a_grid_without_the_trace_fails_the_state_line(monkeypatch):
    def unnormalized(values, missing):
        return tuple(tuple(v or F(0) for v in row) for row in values)

    monkeypatch.setattr(research.dimension, "complete_normalized_grid", unnormalized)
    assert research.state_point().diagonal == 0
    assert _failed() == {STATE}


def test_another_dimension_fails_the_minimal_line(monkeypatch):
    monkeypatch.setattr(research, "MINIMAL", (3, 2, 0, 1))
    point = research.minimal_point()
    assert (point.bumped, point.flat, point.count) == (F(16, 45), F(1, 3), 8)
    assert point.states and point.agree
    assert _failed() == {MINIMAL}
    monkeypatch.undo()
    # The omitted diagonal is fixed by normalization: no displacement there.
    monkeypatch.setattr(research, "MINIMAL", (2, 1, 1, 1))
    with pytest.raises(ValueError):
        research.minimal_point()
    assert MINIMAL in _failed()


def test_other_matrices_fail_the_psd_line(monkeypatch):
    half = g(F(1, 2))
    monkeypatch.setattr(research, "PSD_INDEFINITE", ((g(1), half), (half, g(1))))
    assert research.psd_point().indefinite
    assert research.psd_point().pivot == F(3, 4)
    assert _failed() == {PSD}
    monkeypatch.undo()
    monkeypatch.setattr(research, "PSD_SKEW", research.PSD_INDEFINITE)
    assert _failed() == set()
    monkeypatch.setattr(research, "PSD_SKEW", ((g(1), g()), (g(), g(1))))
    assert _failed() == {PSD}


def test_a_test_without_hermiticity_fails_the_psd_line(monkeypatch):
    monkeypatch.setattr(research.dimension, "is_hermitian", lambda a: True)
    assert research.psd_point().skew
    assert _failed() == {PSD}


def test_another_state_or_law_fails_the_realization_line(monkeypatch):
    flat = {False: (g(F(1, 2)), g()), True: (g(F(1, 2), F(1, 2)), g())}
    monkeypatch.setattr(research, "REALIZATION_STATE", flat)
    assert research.realization_point().masses == (F(1, 4), F(1, 2))
    assert _failed() == {REALIZATION}
    monkeypatch.undo()
    # (1/2, 1/2) needs no ancilla: both masses are sums of two squares.
    monkeypatch.setattr(research, "REALIZATION_LAW", {False: F(1, 2), True: F(1, 2)})
    assert research.realization_point().flat == (True, True)
    assert _failed() == {REALIZATION}
