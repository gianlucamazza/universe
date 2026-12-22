"""Canali di Kraus: i teoremi di `Universe.KrausChannels` contro il calcolo diretto."""

import random
from fractions import Fraction as F
from itertools import product

import pytest

from universe import noise_channels, noise_records
from universe.kraus_channels import (
    IDENTITY,
    KET0,
    KET1,
    PAULI_X,
    PAULI_Y,
    PAULI_Z,
    ROTATION,
    act,
    affinity_sq,
    apply,
    best_copy_gain,
    ceiling,
    check_channel,
    check_matrix,
    classical_terms,
    cogram,
    copies,
    dagger,
    damp_terms,
    depol_terms,
    dot,
    environment_ceiling,
    error,
    flip_table,
    flip_terms,
    form,
    gain,
    gram,
    identity,
    is_complete,
    is_hermitian,
    is_isometry,
    is_unital,
    joint_damp_terms,
    joint_flip_terms,
    kron,
    matmul,
    norm,
    on_each,
    outer,
    parity_mass,
    phase_split_terms,
    phase_terms,
    pieces,
    raw_apply,
    reading,
    reading_ceiling,
    trace,
    weights,
)
from universe.ring import g, norm_sq

PROBABILITIES = (F(0), F(1, 10), F(1, 5), F(9, 25), F(1, 2), F(3, 4), F(1))
AMPLITUDES = (F(0), F(3, 5), F(4, 5), F(5, 13), F(-3, 5), F(1, 2), F(1))
PHASE = ((g(1), g(0)), (g(0), g(F(3, 5), F(4, 5))))
TURN = ((g(F(5, 13)), g(F(-12, 13))), (g(F(12, 13)), g(F(5, 13))))
GATES = (
    IDENTITY,
    PAULI_X,
    PAULI_Y,
    PAULI_Z,
    ROTATION,
    PHASE,
    TURN,
    matmul(ROTATION, PHASE),
    matmul(TURN, PAULI_X),
    matmul(PHASE, matmul(TURN, ROTATION)),
)
CNOT = (
    (g(1), g(0), g(0), g(0)),
    (g(0), g(1), g(0), g(0)),
    (g(0), g(0), g(0), g(1)),
    (g(0), g(0), g(1), g(0)),
)
SWAP = (
    (g(1), g(0), g(0), g(0)),
    (g(0), g(0), g(1), g(0)),
    (g(0), g(1), g(0), g(0)),
    (g(0), g(0), g(0), g(1)),
)
GATES2 = (
    identity(4),
    kron(PAULI_X, PAULI_X),
    kron(PAULI_X, IDENTITY),
    kron(ROTATION, TURN),
    CNOT,
    SWAP,
    matmul(CNOT, kron(ROTATION, PHASE)),
    matmul(kron(TURN, PAULI_X), matmul(SWAP, CNOT)),
    matmul(CNOT, matmul(kron(PAULI_X, ROTATION), CNOT)),
)
VECTORS = (
    KET0,
    KET1,
    (g(F(3, 5)), g(F(4, 5))),
    (g(F(3, 5)), g(0, F(4, 5))),
    (g(F(5, 13)), g(F(-12, 13))),
    (g(F(1, 3), F(2, 3)), g(F(2, 3))),
)
CROSS = outer(KET0, KET1)
PLUS = tuple(tuple(g(F(1, 2)) for _ in range(2)) for _ in range(2))
MIXED = ((g(F(1, 2)), g(0)), (g(0), g(F(1, 2))))


def _channels():
    out = []
    for p in PROBABILITIES:
        out += [flip_terms(p), phase_terms(p), depol_terms(p)]
        if 2 * p <= 1:
            out.append(phase_split_terms(p))
    out += [damp_terms(s) for s in AMPLITUDES]
    out += [classical_terms(flip_table(p)) for p in PROBABILITIES]
    out.append([(F(1), ROTATION)])
    out.append([(F(1, 3), ROTATION), (F(2, 3), TURN)])
    return out


def _random_vector(rng, n):
    return tuple(
        g(F(rng.randint(-5, 5), 3), F(rng.randint(-5, 5), 4)) for _ in range(n)
    )


def _random_matrix(rng, n):
    return tuple(_random_vector(rng, n) for _ in range(n))


def _states():
    states = [outer(v, v) for v in VECTORS]
    states.append(MIXED)
    a, b = outer(VECTORS[2], VECTORS[2]), outer(VECTORS[5], VECTORS[5])
    states.append(
        tuple(
            tuple(g(F(1, 4)) * a[r][c] + g(F(3, 4)) * b[r][c] for c in range(2))
            for r in range(2)
        )
    )
    return states


def test_gates_are_isometries():
    assert all(is_isometry(u) for u in GATES)
    assert all(is_isometry(u) for u in GATES2)


def test_a_state_goes_to_a_state():
    # Universe.KrausChannels.apply_state: hermitiano, positivo, traccia uno.
    rng = random.Random(92)
    probes = [_random_vector(rng, 2) for _ in range(12)]
    for terms in _channels():
        assert is_complete(terms)
        for rho in _states():
            out = apply(terms, rho)
            assert is_hermitian(out)
            assert trace(out) == g(1)
            for v in probes:
                value = form(v, out)
                assert value.im == 0 and value.re >= 0


def test_trace_is_preserved_on_every_operator_exactly_when_complete():
    # Universe.KrausChannels.trace_preserving_iff, trace_unit.
    rng = random.Random(7)
    for terms in _channels():
        for _ in range(4):
            m = _random_matrix(rng, 2)
            assert trace(apply(terms, m)) == trace(m)
    broken = [(F(1, 2), IDENTITY), (F(1, 3), PAULI_X)]
    assert not is_complete(broken)
    units = [outer(a, b) for a in (KET0, KET1) for b in (KET0, KET1)]
    assert any(trace(raw_apply(broken, m)) != trace(m) for m in units)
    # La traccia delle unità di matrice legge Σ w K†K, elemento per elemento.
    lopsided = [(F(1), ROTATION), (F(1, 2), outer(KET0, KET1))]
    kets = (KET0, KET1)
    for a, b in product(range(2), repeat=2):
        unit = outer(kets[a], kets[b])
        assert trace(raw_apply(lopsided, unit)) == gram(lopsided)[b][a]


def test_positivity_needs_non_negative_weights():
    # Completo, ma con un peso negativo: la traccia resta, la positività no.
    signed = [(F(2), IDENTITY), (F(-1), PAULI_X)]
    assert is_complete(signed)
    out = raw_apply(signed, outer(KET0, KET0))
    assert trace(out) == g(1)
    assert form(KET1, out).re == -1
    with pytest.raises(ValueError):
        apply(signed, outer(KET0, KET0))


def test_lists_agree_with_the_closed_forms():
    # flip_kraus, phase_kraus, phase_split, depol_kraus, damp_kraus.
    rng = random.Random(3)
    operators = [_random_matrix(rng, 2) for _ in range(8)]
    for m in operators:
        for p in PROBABILITIES:
            assert apply(flip_terms(p), m) == noise_channels.mixture(
                noise_channels.bit_flip_terms(p), m
            )
            assert apply(phase_terms(p), m) == noise_channels.mixture(
                noise_channels.phase_flip_terms(p), m
            )
            assert apply(depol_terms(p), m) == noise_channels.mixture(
                noise_channels.depolarize_terms(p), m
            )
            if 2 * p <= 1:
                assert apply(phase_split_terms(p), m) == apply(phase_terms(p), m)
        for s in AMPLITUDES:
            assert apply(damp_terms(s), m) == noise_records.damp(s, m)


def test_unital_channels_and_the_non_unital_one():
    # kraus_unital, apply_one.
    for p in PROBABILITIES:
        for terms in (flip_terms(p), phase_terms(p), depol_terms(p)):
            assert is_unital(terms)
            assert apply(terms, IDENTITY) == cogram(terms)
    for s in AMPLITUDES:
        assert is_unital(damp_terms(s)) == (s * s == 1)
        assert apply(damp_terms(s), IDENTITY) == cogram(damp_terms(s))


def test_reading_is_compatible_after_every_channel():
    # reading_compatible: |E(|u><v|)_xx|² ≤ P(x) Q(x).
    for terms in _channels():
        for u, v in product(VECTORS[1:5], repeat=2):
            block = apply(terms, outer(u, v))
            p = reading(apply(terms, outer(u, u)))
            q = reading(apply(terms, outer(v, v)))
            assert sum(p) == norm(u) and sum(q) == norm(v)
            for x in range(2):
                assert p[x] >= 0 and q[x] >= 0
                assert norm_sq(block[x][x]) <= p[x] * q[x]
            # overlap_ceiling: il prodotto scalare sta sotto il tetto di lettura.
            assert trace(block) == dot(v, u)
            assert norm_sq(dot(v, u)) <= reading_ceiling(terms, u, v)


def test_gain_is_a_sum_of_compatible_kraus_pieces():
    # gain_pieces, piece_compatible, weight_total, gain_ceiling.
    for terms in _channels()[::2]:
        for u, v in product(VECTORS[:3], repeat=2):
            p, q = weights(terms, u), weights(terms, v)
            assert sum(p) == norm(u) == 1 and sum(q) == norm(v) == 1
            block = apply(terms, outer(u, v))
            for gate in GATES:
                parts = pieces(terms, gate, u, v)
                assert sum(parts, g(0)) == gain(gate, block)
                assert all(
                    norm_sq(z) <= a * b for z, a, b in zip(parts, p, q, strict=True)
                )
                assert norm_sq(gain(gate, block)) <= 1
                # environment_ceiling
                assert norm_sq(gain(gate, block)) <= environment_ceiling(terms, u, v)


def test_isometry_is_needed_for_the_gate_ceiling():
    doubled = tuple(tuple(g(2) * z for z in row) for row in PAULI_X)
    assert not is_isometry(doubled)
    assert norm_sq(gain(doubled, CROSS)) == 4
    for p in PROBABILITIES:
        block = apply(flip_terms(p), CROSS)
        assert norm_sq(gain(doubled, block)) == 4


def test_best_gain_over_all_gates_on_the_copy():
    # copy_best_gain, flip_best_gain, copy_gain_attained.
    cases = [("bit", p, flip_terms(p)) for p in PROBABILITIES]
    cases += [("phase", p, phase_terms(p)) for p in PROBABILITIES]
    cases += [("depol", p, depol_terms(p)) for p in PROBABILITIES]
    cases += [("damp", s, damp_terms(s)) for s in AMPLITUDES]
    for kind, x, terms in cases:
        block = apply(terms, CROSS)
        best = best_copy_gain(kind, x)
        assert norm_sq(gain(PAULI_X, block)) == best
        assert all(norm_sq(gain(u, block)) <= best for u in GATES)


def test_best_gain_over_all_gates_on_two_records():
    # records_best_gain, flip_gate_isometry: anche porte non prodotto.
    u, v = copies(False, 2), copies(True, 2)
    both = kron(PAULI_X, PAULI_X)
    for kind, x, terms in (
        ("phase", F(1, 5), phase_terms(F(1, 5))),
        ("phase", F(3, 4), phase_terms(F(3, 4))),
        ("depol", F(9, 25), depol_terms(F(9, 25))),
        ("damp", F(3, 5), damp_terms(F(3, 5))),
        ("damp", F(-3, 5), damp_terms(F(-3, 5))),
        ("bit", F(1, 5), flip_terms(F(1, 5))),
    ):
        block = apply(on_each(terms), outer(u, v))
        best = best_copy_gain(kind, x, 2)
        assert norm_sq(gain(both, block)) == best
        assert all(norm_sq(gain(gate, block)) <= best for gate in GATES2)


def test_index_ceiling_depends_on_the_representation():
    # phase_representations.
    for p in (F(0), F(1, 10), F(1, 5), F(9, 25), F(1, 2)):
        plain, split = phase_terms(p), phase_split_terms(p)
        assert weights(plain, KET0) == weights(plain, KET1) == (1 - p, p)
        assert weights(split, KET0) == (1 - 2 * p, 2 * p, 0)
        assert weights(split, KET1) == (1 - 2 * p, 0, 2 * p)
        assert affinity_sq(weights(plain, KET0), weights(plain, KET1)) == 1
        tight = affinity_sq(weights(split, KET0), weights(split, KET1))
        assert tight == best_copy_gain("phase", p)
        # Il tetto dell'errore è più largo dell'affinità: 1 − 4p².
        assert environment_ceiling(split, KET0, KET1) == 1 - 4 * p * p
        assert tight <= environment_ceiling(split, KET0, KET1)
    for s in AMPLITUDES:
        terms = damp_terms(s)
        assert affinity_sq(weights(terms, KET0), weights(terms, KET1)) == s * s


def test_reading_ceilings_do_not_bound_gates():
    # reading_ceilings, reading_ceiling_not_gate.
    p, s = F(1, 5), F(3, 5)
    flipped, damped = apply(flip_terms(p), CROSS), apply(damp_terms(s), CROSS)
    assert trace(flipped) == g(0) and trace(damped) == g(0)
    assert reading_ceiling(flip_terms(p), KET0, KET1) == F(16, 25)
    assert norm_sq(gain(PAULI_X, flipped)) == 1 > F(16, 25)
    assert all(norm_sq(gain(u, damped)) <= F(9, 25) < 1 - s * s for u in GATES)


def test_a_mixture_of_classical_laws_keeps_the_reading_and_loses_the_recovery():
    # classical_complete, classical_entry, classical_gain, classical_same_reading.
    rng = random.Random(11)
    operators = [_random_matrix(rng, 2) for _ in range(6)]
    for p in PROBABILITIES:
        terms = classical_terms(flip_table(p))
        assert is_complete(terms)
        for m in operators:
            out = apply(terms, m)
            assert out[0][1] == g(0) and out[1][0] == g(0)
            assert reading(out) == reading(apply(flip_terms(p), m))
        dead = apply(terms, CROSS)
        assert all(gain(u, dead) == g(0) for u in GATES)
        assert gain(PAULI_X, apply(flip_terms(p), CROSS)) == g(1)
    skew = classical_terms([[F(1), F(16, 25)], [F(0), F(9, 25)]])
    assert not is_unital(skew)
    assert reading(apply(skew, outer(KET1, KET1))) == (F(16, 25), F(9, 25))


def test_a_physical_channel_reads_the_coherence():
    # rotation_reads_coherence.
    terms = [(F(1), ROTATION)]
    assert is_complete(terms)
    assert reading(PLUS) == reading(MIXED)
    assert reading(apply(terms, PLUS)) == (F(49, 50), F(1, 50))
    assert reading(apply(terms, MIXED)) == (F(1, 2), F(1, 2))
    # Nessuna miscela di leggi classiche distingue due stati di uguale legge.
    for p in PROBABILITIES:
        table = classical_terms(flip_table(p))
        assert reading(apply(table, PLUS)) == reading(apply(table, MIXED))


def test_correlated_flips_mix_the_joint_law_and_keep_the_parity():
    # joint_kraus_complete, correlated_reading, correlated_copies, correlated_parity.
    rng = random.Random(5)
    for p in PROBABILITIES:
        joint = joint_flip_terms(p)
        assert is_complete(joint) and is_unital(joint)
        for _ in range(3):
            m = _random_matrix(rng, 4)
            before, after = reading(m), reading(apply(joint, m))
            assert after == tuple(
                (1 - p) * before[k] + p * before[3 - k] for k in range(4)
            )
        for branch in (False, True):
            state = outer(copies(branch, 2), copies(branch, 2))
            same, other = (3, 0) if branch else (0, 3)
            law = reading(apply(joint, state))
            assert law[same] == 1 - p and law[other] == p
            assert parity_mass(law) == 0
            independent = reading(apply(on_each(flip_terms(p)), state))
            assert parity_mass(independent) == 2 * p * (1 - p)


def test_correlated_ceiling_stays_at_one_record():
    # correlated_ceiling, correlated_sharp, correlated_recovery.
    p = F(1, 5)
    states = [outer(copies(b, 2), copies(b, 2)) for b in (False, True)]
    joint = [reading(apply(joint_flip_terms(p), s)) for s in states]
    apart = [reading(apply(on_each(flip_terms(p)), s)) for s in states]
    assert affinity_sq(*joint) == F(16, 25) == 4 * p * (1 - p)
    assert affinity_sq(*apart) == F(256, 625) == (4 * p * (1 - p)) ** 2
    cross = outer(copies(False, 2), copies(True, 2))
    for q in PROBABILITIES:
        block = apply(joint_flip_terms(q), cross)
        assert gain(kron(PAULI_X, PAULI_X), block) == g(1)
        assert gain(kron(PAULI_X, IDENTITY), block) == g(0)
        assert all(norm_sq(gain(u, block)) <= 1 for u in GATES2)


def test_joint_damping_is_the_non_unital_correlated_case():
    # joint_damp_complete, joint_damp_not_unital, joint_damp_copies,
    # joint_damp_parity, joint_damp_ceiling, joint_damp_point.
    for s in AMPLITUDES:
        terms = joint_damp_terms(s)
        assert is_complete(terms)
        assert is_unital(terms) == (s * s == 1)
        zero = reading(apply(terms, outer(copies(False, 2), copies(False, 2))))
        one = reading(apply(terms, outer(copies(True, 2), copies(True, 2))))
        assert zero == (1, 0, 0, 0)
        assert one == (1 - s * s, 0, 0, s * s)
        assert parity_mass(zero) == parity_mass(one) == 0
        apart = reading(
            apply(on_each(damp_terms(s)), outer(copies(True, 2), copies(True, 2)))
        )
        assert parity_mass(apart) == 2 * s * s * (1 - s * s)
        # Le leggi si sovrappongono solo sulla parola 00: il tetto è P·Q lì.
        assert [a * b for a, b in zip(zero, one, strict=True)] == [1 - s * s, 0, 0, 0]
        assert affinity_sq(zero, apart) == (1 - s * s) ** 2
    assert 1 - F(3, 5) ** 2 == F(16, 25) and (1 - F(3, 5) ** 2) ** 2 == F(256, 625)


def test_errors_and_ceilings():
    assert error((F(1), F(0)), (F(0), F(1))) == 0
    assert error((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))) == F(1, 2)
    assert ceiling(F(1, 5)) == F(16, 25)
    assert affinity_sq((F(1, 2), F(1, 2)), (F(1), F(0))) is None
    with pytest.raises(ValueError):
        ceiling(F(3, 4))
    with pytest.raises(ValueError):
        affinity_sq((F(-1),), (F(1),))


def test_inputs_that_are_not_channels_are_rejected():
    rho = outer(KET0, KET0)
    rectangular = ((g(1), g(0), g(0)), (g(0), g(1), g(0)))
    with pytest.raises(ValueError):
        apply([(F(1), rectangular)], rho)  # non quadrata
    with pytest.raises(ValueError):
        apply([(F(1), IDENTITY)], identity(4))  # dimensioni diverse
    with pytest.raises(ValueError):
        apply([(F(1), IDENTITY), (F(1), identity(4))], rho)
    with pytest.raises(ValueError):
        apply([], rho)
    with pytest.raises(ValueError):
        apply([(F(1, 2), IDENTITY)], rho)  # non conserva la traccia
    with pytest.raises(ValueError):
        apply([(F(1), IDENTITY), (F(1, 2), PAULI_X)], rho)
    with pytest.raises(ValueError):
        apply([(F(2), IDENTITY), (F(-1), PAULI_Z)], rho)  # peso negativo
    with pytest.raises(TypeError):
        apply([(0.5, IDENTITY), (0.5, PAULI_X)], rho)  # peso non esatto
    with pytest.raises(TypeError):
        apply([(True, IDENTITY)], rho)
    inexact = ((g(1), g(0)), (g(0), type(g(1))(0.5, 0)))
    with pytest.raises(TypeError):
        apply([(F(1), IDENTITY)], inexact)
    with pytest.raises(TypeError):
        apply([(F(1), inexact)], rho)
    with pytest.raises(TypeError):
        apply([(F(1), ((1, 0), (0, 1)))], rho)  # interi nudi, non Gauss
    with pytest.raises(TypeError):
        apply([(F(1), [[g(1), g(0)], [g(0), g(1)]])], rho)  # liste, non tuple
    with pytest.raises(TypeError):
        apply([(F(1), IDENTITY, IDENTITY)], rho)
    with pytest.raises(TypeError):
        check_matrix("identity")
    with pytest.raises(ValueError):
        check_matrix(())
    with pytest.raises(ValueError):
        check_channel([(F(1), ((g(1),), (g(0),)))])


def test_parameters_outside_their_range_are_rejected():
    for bad in (F(-1, 10), F(11, 10)):
        for build in (flip_terms, phase_terms, depol_terms, joint_flip_terms):
            with pytest.raises(ValueError):
                build(bad)
    with pytest.raises(ValueError):
        phase_split_terms(F(3, 4))
    with pytest.raises(ValueError):
        damp_terms(F(6, 5))
    with pytest.raises(ValueError):
        joint_damp_terms(F(-6, 5))
    with pytest.raises(TypeError):
        flip_terms(0.2)
    with pytest.raises(TypeError):
        damp_terms(True)
    with pytest.raises(ValueError):
        classical_terms([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 4)]])
    with pytest.raises(ValueError):
        classical_terms([[F(3, 2), F(1)], [F(-1, 2), F(0)]])
    with pytest.raises(ValueError):
        classical_terms([[F(1)], [F(0)]])
    with pytest.raises(ValueError):
        best_copy_gain("thermal", F(1, 2))
    with pytest.raises(ValueError):
        best_copy_gain("bit", F(1, 2), 0)
    with pytest.raises(ValueError):
        parity_mass((F(1), F(0)))
    with pytest.raises(ValueError):
        weights(flip_terms(F(1, 5)), (g(1), g(0), g(0)))
    with pytest.raises(ValueError):
        gain(identity(4), CROSS)


def test_vectors_are_checked():
    with pytest.raises(TypeError):
        weights(flip_terms(F(1, 5)), (g(1), 0))
    assert act(PAULI_X, KET0) == KET1
    assert dagger(CROSS) == outer(KET1, KET0)
