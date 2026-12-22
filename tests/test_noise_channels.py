"""Canali di rumore: formule chiuse contro il calcolo sulla matrice densità."""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.decoder_robustness import decoder_error, visibility_ceiling
from universe.noise_channels import (
    IDENTITY,
    PAULI_X,
    PAULI_Z,
    bit_flip,
    bit_flip_terms,
    branch_blocks,
    copy_state,
    dephased_ceiling,
    dephased_gain,
    dephased_risk,
    depolarize,
    depolarize_terms,
    flip_law,
    gain,
    independent_ceiling,
    majority,
    majority_error,
    mix,
    mixture,
    on_site,
    outer,
    phase_flip,
    phase_flip_terms,
    purified_branches,
    purified_gain,
    reading,
    reading_ceiling,
    trace,
    trace_ancilla,
)
from universe.phase_estimator import risk
from universe.ring import g, norm_sq

PROBABILITIES = (F(0), F(1, 10), F(1, 5), F(9, 25), F(1, 2), F(3, 4), F(1))
STATES = (
    (g(1), g(0)),
    (g(F(3, 5)), g(F(4, 5))),
    (g(F(3, 5)), g(0, F(4, 5))),
    (g(F(5, 13)), g(F(-12, 13))),
    (g(F(1, 3), F(2, 3)), g(F(2, 3))),
)
RHOS = [outer(u, v) for u in STATES for v in STATES]
GATES = (
    IDENTITY,
    PAULI_X,
    PAULI_Z,
    ((g(F(3, 5)), g(F(4, 5))), (g(F(-4, 5)), g(F(3, 5)))),
    ((g(0, F(3, 5)), g(F(4, 5))), (g(F(4, 5)), g(0, F(3, 5)))),
)


@pytest.mark.parametrize("p", PROBABILITIES)
def test_closed_forms_match_the_pauli_mixtures(p):
    for rho in RHOS:
        assert bit_flip(p, rho) == mixture(bit_flip_terms(p), rho)
        assert phase_flip(p, rho) == mixture(phase_flip_terms(p), rho)
        assert depolarize(p, rho) == mixture(depolarize_terms(p), rho)
        for channel in (bit_flip, phase_flip, depolarize):
            assert trace(channel(p, rho)) == trace(rho)


@pytest.mark.parametrize("p", PROBABILITIES)
def test_reading_laws(p):
    for u in STATES:
        rho = outer(u, u)
        a, b = reading(rho)
        assert reading(bit_flip(p, rho)) == (mix(p, a, b), mix(p, b, a))
        assert reading(phase_flip(p, rho)) == (a, b)
        assert reading(depolarize(p, rho)) == (mix(p / 2, a, b), mix(p / 2, b, a))


@pytest.mark.parametrize("p", PROBABILITIES)
def test_bit_flip_on_a_copy_is_the_symmetric_mixing(p):
    # Sistema e un registro: il canale agisce sulla matrice densità intera.
    joint = mixture(on_site(bit_flip_terms(p), 1, 2), copy_state(g(1), g(1), 1))
    zero, one, cross = branch_blocks(joint)
    assert reading(zero) == (1 - p, p)
    assert reading(one) == (p, 1 - p)
    table = {False: (1 - p, p), True: (p, 1 - p)}
    assert decoder_error(table, bool) == p
    # Registro non accessibile: nessuna coerenza. Accessibile: la porta X.
    assert trace(cross) == g(0)
    assert gain(PAULI_X, cross) == g(1)
    if p <= F(1, 2):
        assert reading_ceiling(p) == visibility_ceiling(p)


@pytest.mark.parametrize("p", PROBABILITIES)
def test_recovery_factors_on_a_copy(p):
    clean = branch_blocks(copy_state(g(1), g(1), 1))[2]
    for terms, factor in (
        (bit_flip_terms(p), None),
        (phase_flip_terms(p), 1 - 2 * p),
        (depolarize_terms(p), 1 - p),
    ):
        noisy = branch_blocks(mixture(on_site(terms, 1, 2), copy_state(g(1), g(1), 1)))[
            2
        ]
        if factor is None:
            assert gain(PAULI_X, noisy) == gain(PAULI_X, clean)
            continue
        for gate in GATES:
            assert gain(gate, noisy) == g(factor) * gain(gate, clean)


@pytest.mark.parametrize("p", PROBABILITIES)
def test_perturbation_bound_for_any_states_and_gates(p):
    for u, v in product(STATES, repeat=2):
        clean = outer(u, v)
        size = sum(norm_sq(x) for x in u) * sum(norm_sq(x) for x in v)
        for terms in (bit_flip_terms(p), phase_flip_terms(p)):
            noisy = mixture(terms, clean)
            for gate in GATES:
                shift = gain(gate, noisy) - gain(gate, clean)
                assert norm_sq(shift) <= 4 * p * p * size
                assert norm_sq(gain(gate, noisy)) <= size
    # Il limite è raggiunto dal phase flip sulla copia con la porta X.
    cross = outer(STATES[0], (g(0), g(1)))
    shift = gain(PAULI_X, phase_flip(p, cross)) - gain(PAULI_X, cross)
    assert norm_sq(shift) == 4 * p * p


@pytest.mark.parametrize(("a", "b"), [(F(4, 5), F(3, 5)), (F(3, 5), F(4, 5))])
def test_purified_bit_flip_reaches_the_ceiling(a, b):
    p = b * b
    u, v = purified_branches(a, b)
    zero, one, cross = branch_blocks(copy_state(g(1), g(1), 1))
    assert trace_ancilla(u, u) == bit_flip(p, zero)
    assert trace_ancilla(v, v) == bit_flip(p, one)
    assert trace_ancilla(u, v) == bit_flip(p, cross)
    assert purified_gain(a, b) == g(2 * a * b)
    assert norm_sq(purified_gain(a, b)) == 4 * p * (1 - p) == F(576, 625)


@pytest.mark.parametrize("p", PROBABILITIES)
@pytest.mark.parametrize("records", [1, 2, 3])
def test_independent_flips_give_the_product_law(p, records):
    joint = copy_state(g(1), g(1), records)
    for site in range(1, records + 1):
        joint = mixture(on_site(bit_flip_terms(p), site, records + 1), joint)
    zero, one, _ = branch_blocks(joint)
    words = list(product((False, True), repeat=records))
    law0, law1 = flip_law(p, False, records), flip_law(p, True, records)
    assert reading(zero) == tuple(law0[w] for w in words)
    assert reading(one) == tuple(law1[w] for w in words)
    assert sum(law0.values()) == 1
    assert all(law0[w] * law1[w] == (p * (1 - p)) ** records for w in words)
    assert independent_ceiling(p, records) == (2**records) ** 2 * (
        (p * (1 - p)) ** records
    )


@pytest.mark.parametrize("p", [F(0), F(1, 10), F(1, 5), F(9, 25), F(1, 2)])
def test_majority_of_three(p):
    law0, law1 = flip_law(p, False, 3), flip_law(p, True, 3)
    table = {w: (law0[w], law1[w]) for w in law0}
    e = decoder_error(table, majority)
    assert e == majority_error(p) <= F(1, 2)
    assert independent_ceiling(p, 3) <= visibility_ceiling(e)


def test_independent_flips_are_not_a_symmetric_mixing():
    clean0, clean1 = flip_law(0, False, 2), flip_law(0, True, 2)
    word = (False, True)
    assert clean0[word] == clean1[word] == 0
    assert flip_law(F(1, 5), False, 2)[word] == F(4, 25)


@pytest.mark.parametrize("p", PROBABILITIES)
def test_system_noise(p):
    for u in STATES:
        rho = outer(u, u)
        assert phase_flip(p, rho)[0][1] == g(1 - 2 * p) * rho[0][1]
        assert depolarize(p, rho)[0][1] == g(1 - p) * rho[0][1]
        assert bit_flip(p, rho)[0][1] == g(1 - p) * rho[0][1] + g(p) * rho[1][0]
    gain_value = g(F(3, 5), F(4, 5))
    assert norm_sq(dephased_gain(gain_value, p)) == dephased_ceiling(F(1), p)
    assert dephased_gain(gain_value, 1 - p) == -dephased_gain(gain_value, p)


def test_dephased_risk_and_unknown_noise():
    gain_value, z = g(F(3, 5)), g(F(3, 5), F(4, 5))
    p = F(1, 10)
    v2 = F(16, 25) * F(9, 25)
    assert dephased_risk(gain_value, z, p, 5) == (2 - v2) / (5 * v2)
    assert dephased_risk(gain_value, z, p, 5) > risk(gain_value, z, 5)
    # Rumore ignoto: p = 1/10 con guadagno 1 e p = 0 con guadagno 4/5.
    assert dephased_gain(g(1), p) == dephased_gain(g(F(4, 5)), 0)


def test_regression_points():
    assert [reading_ceiling(p) for p in (F(1, 10), F(1, 5), F(9, 25))] == [
        F(9, 25),
        F(16, 25),
        F(576, 625),
    ]
    assert [dephased_ceiling(F(1), p) for p in (F(1, 10), F(1, 5), F(9, 25))] == [
        F(16, 25),
        F(9, 25),
        F(49, 625),
    ]
    assert majority_error(F(1, 10)) == F(7, 250)
    assert independent_ceiling(F(1, 10), 3) == F(729, 15625)
    assert visibility_ceiling(F(7, 250)) == F(1701, 15625)


def test_validation():
    with pytest.raises(ValueError):
        bit_flip(F(3, 2), RHOS[0])
    with pytest.raises(TypeError):
        phase_flip(0.5, RHOS[0])  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        reading_ceiling(F(3, 4))
    with pytest.raises(ValueError):
        purified_branches(F(1, 2), F(1, 2))
    with pytest.raises(ValueError):
        mixture([(F(1), ((g(2), g(0)), (g(0), g(1))))], RHOS[0])


def test_mixture_rejects_rectangular_isometry():
    # K†K = I₂, but K maps into a larger space. Truncating KρK† loses trace.
    k = ((g(), g()), (g(1), g()), (g(), g(1)))
    rho = ((g(), g()), (g(), g(1)))
    with pytest.raises(ValueError):
        mixture([(F(1), k)], rho)


@pytest.mark.parametrize(
    "rho", [(), ((g(1), g(), g()), (g(), g(1), g())), ((g(1),), (g(), g(1)))]
)
def test_mixture_rejects_non_square_operator(rho):
    with pytest.raises(ValueError):
        mixture([(F(1), IDENTITY)], rho)


@pytest.mark.parametrize("weight", [1.0, True])
def test_mixture_rejects_inexact_weights(weight):
    with pytest.raises(TypeError):
        mixture([(weight, IDENTITY)], RHOS[0])


def test_mixture_rejects_inexact_matrix_components():
    from universe.ring import Gauss

    rho = ((Gauss(1.0, 0), g()), (g(), g()))
    with pytest.raises(TypeError):
        mixture([(F(1), IDENTITY)], rho)


def test_mixture_rejects_inexact_gate_components():
    from universe.ring import Gauss

    gate = ((Gauss(1.0, 0), g()), (g(), g(1)))
    with pytest.raises(TypeError):
        mixture([(F(1), gate)], RHOS[0])


def test_mixture_preserves_trace_of_arbitrary_cross_block():
    # Off-diagonal branch block: no positivity, Hermiticity or trace-one
    # requirement is appropriate here.
    rho = ((g(0, 2), g(3)), (g(), g(1, -1)))
    result = mixture([(F(1, 3), IDENTITY), (F(2, 3), PAULI_X)], rho)
    assert trace(result) == g(1, 1)
    assert result == (
        (g(F(2, 3), 0), g(1)),
        (g(2), g(F(1, 3), 1)),
    )
