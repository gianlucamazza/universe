"""Da Choi a Kraus: `Universe.ChoiKraus` contro il calcolo diretto."""

import random
from fractions import Fraction as F

import pytest

from universe.channel_optimum import HALVED, KICKED
from universe.choi_kraus import (
    THIRD,
    VEE,
    channel_from_map,
    factor,
    from_choi,
    kraus_from_choi,
    partial_trace,
    preserves_trace,
    single_operator,
    spread,
    unweighted,
)
from universe.complete_positivity import choi, transpose
from universe.effects_dimension import is_psd
from universe.kraus_channels import (
    IDENTITY,
    PAULI_X,
    PAULI_Y,
    PAULI_Z,
    ROTATION,
    check_channel,
    classical_terms,
    dagger,
    damp_terms,
    depol_terms,
    flip_table,
    flip_terms,
    gram,
    identity,
    is_complete,
    is_unital,
    joint_damp_terms,
    joint_flip_terms,
    matmul,
    outer,
    phase_terms,
    raw_apply,
)
from universe.ring import g, norm_sq

CHANNELS = [
    flip_terms(F(1, 5)),
    phase_terms(F(3, 10)),
    depol_terms(F(1, 2)),
    damp_terms(F(3, 5)),
    classical_terms(flip_table(F(1, 4))),
    [(F(1), ROTATION)],
    [(F(1, 3), ROTATION), (F(2, 3), PAULI_X)],
    KICKED,
    HALVED,
    THIRD,
]
CHANNELS2 = [joint_flip_terms(F(1, 5)), joint_damp_terms(F(3, 5))]
#: Completamente positiva, non conserva la traccia: ρ ↦ ρ/2 + XρX.
SCALED = [(F(1, 2), IDENTITY), (F(1), PAULI_X)]


def _vector(rng, n):
    return tuple(
        g(F(rng.randint(-4, 4), 3), F(rng.randint(-4, 4), 5)) for _ in range(n)
    )


def _matrix(rng, n):
    return tuple(_vector(rng, n) for _ in range(n))


def _positive(rng, n, rank):
    total = tuple(tuple(g(0) for _ in range(n)) for _ in range(n))
    for _ in range(rank):
        v = _vector(rng, n)
        p = outer(v, v)
        total = tuple(
            tuple(a + b for a, b in zip(r, s, strict=True))
            for r, s in zip(total, p, strict=True)
        )
    return total


def _map(terms):
    return lambda b: raw_apply(terms, b)


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_factor_recomposes_positive_matrices(n):
    """`factor_positive`: pesi positivi, vettori razionali, somma esatta."""
    rng = random.Random(920 + n)
    for rank in range(n + 1):
        m = _positive(rng, n, rank)
        terms = factor(m)
        assert all(w > 0 for w, _ in terms)
        assert len(terms) <= n  # `factor_length`
        assert len(terms) == min(rank, n) or rank > n
        assert spread(terms, n) == m


def test_factor_handles_zero_pivots():
    # diag(0, 1): pivot nullo con colonna nulla.
    m = ((g(0), g(0)), (g(0), g(1)))
    assert factor(m) == [(F(1), (g(0), g(1)))]
    # La matrice nulla non ha termini.
    assert factor(((g(0), g(0)), (g(0), g(0)))) == []
    # Singolare: tutti uno, un solo termine.
    ones = tuple(tuple(g(1) for _ in range(3)) for _ in range(3))
    assert len(factor(ones)) == 1 and spread(factor(ones), 3) == ones


def test_factor_agrees_with_the_psd_decision():
    """Oracolo indipendente: `is_psd` non costruisce i termini."""
    rng = random.Random(7)
    accepted = rejected = 0
    for _ in range(300):
        n = rng.randint(1, 4)
        raw = _matrix(rng, n)
        m = tuple(
            tuple(
                g(raw[r][r].re)
                if r == c
                else (raw[r][c] if r < c else raw[c][r].conj())
                for c in range(n)
            )
            for r in range(n)
        )
        try:
            terms = factor(m)
        except ValueError:
            assert not is_psd(m)
            rejected += 1
        else:
            assert is_psd(m) and spread(terms, n) == m
            accepted += 1
    assert accepted > 20 and rejected > 20


def test_factor_rejects_what_is_not_positive():
    with pytest.raises(ValueError):  # non hermitiana
        factor(((g(1), g(0, 1)), (g(0, 1), g(1))))
    with pytest.raises(ValueError):  # pivot negativo
        factor(((g(-1), g(0)), (g(0), g(1))))
    with pytest.raises(ValueError):  # pivot nullo, colonna non nulla
        factor(((g(0), g(1)), (g(1), g(0))))
    with pytest.raises(ValueError):  # determinante negativo
        factor(((g(1), g(2)), (g(2), g(1))))
    with pytest.raises(ValueError):  # non quadrata
        factor(((g(1), g(0)),))
    with pytest.raises(TypeError):  # float
        factor(((1.0,),))
    with pytest.raises(TypeError):
        factor([[g(1)]])
    with pytest.raises(ValueError):
        factor(())


@pytest.mark.parametrize("terms", CHANNELS + [SCALED])
def test_choi_gives_back_the_map_on_one_qubit(terms):
    """`choi_kraus`: la lista letta dalla matrice di Choi è la mappa."""
    rng = random.Random(len(terms))
    j = choi(_map(terms), 2)
    rebuilt = kraus_from_choi(j)
    assert all(w > 0 for w, _ in rebuilt) and len(rebuilt) <= 4
    assert spread(factor(j), 4) == j
    for _ in range(6):
        m = _matrix(rng, 2)
        assert raw_apply(rebuilt, m) == raw_apply(terms, m)
        assert from_choi(j)(m) == raw_apply(terms, m)  # `apply_linear`
    # `choi_trace`: la traccia parziale è Σ w K†K, per le due liste.
    assert partial_trace(j) == gram(terms) == gram(rebuilt)
    assert preserves_trace(j) == is_complete(terms) == is_complete(rebuilt)


@pytest.mark.parametrize("terms", CHANNELS2)
def test_choi_gives_back_the_map_on_two_records(terms):
    rng = random.Random(41)
    j = choi(_map(terms), 4)
    rebuilt = kraus_from_choi(j)
    check_channel(rebuilt)
    assert len(rebuilt) <= 16
    for _ in range(3):
        m = _matrix(rng, 4)
        assert raw_apply(rebuilt, m) == raw_apply(terms, m)


def test_non_unital_channel_is_recovered():
    """Lo smorzamento non è unitale: la lista ricostruita è completa e non
    unitale, come quella di partenza."""
    terms = damp_terms(F(3, 5))
    rebuilt = channel_from_map(_map(terms), 2)
    check_channel(rebuilt)
    assert not is_unital(terms) and not is_unital(rebuilt)
    two = joint_damp_terms(F(3, 5))
    assert not is_unital(channel_from_map(_map(two), 4))


def test_trace_preservation_is_a_separate_condition():
    """`choi_channel`: positiva senza conservare la traccia."""
    j = choi(_map(SCALED), 2)
    assert is_psd(j) and not preserves_trace(j)
    assert kraus_from_choi(j)  # la lista esiste
    with pytest.raises(ValueError):
        channel_from_map(_map(SCALED), 2)
    # Conserva la traccia senza essere positiva: la trasposta.
    t = choi(transpose, 2)
    assert preserves_trace(t) and not is_psd(t)


@pytest.mark.parametrize("n", [2, 3])
def test_transpose_has_no_kraus_list(n):
    """`choi_iff`, verso negativo: la trasposta non ha lista di Kraus."""
    with pytest.raises(ValueError):
        kraus_from_choi(choi(transpose, n))
    with pytest.raises(ValueError):
        channel_from_map(transpose, n)


def test_negative_weight_list_is_rejected():
    """½(ρ + XρX + ZρZ − YρY) è la trasposta: nessuna lista a pesi ≥ 0."""
    half = F(1, 2)
    signed = [(half, IDENTITY), (half, PAULI_X), (half, PAULI_Z), (-half, PAULI_Y)]
    with pytest.raises(ValueError):
        kraus_from_choi(choi(_map(signed), 2))


def test_choi_of_a_non_square_size_is_rejected():
    three = tuple(tuple(g(1) if r == c else g(0) for c in range(3)) for r in range(3))
    with pytest.raises(ValueError):
        kraus_from_choi(three)
    with pytest.raises(ValueError):
        preserves_trace(three)
    with pytest.raises(TypeError):
        kraus_from_choi("J")


@pytest.mark.parametrize("terms", CHANNELS + CHANNELS2 + [SCALED])
def test_unweighted_list_is_the_same_map(terms):
    """`unweighted`: pesi uno, il doppio degli operatori, stessa mappa."""
    n = len(terms[0][1])
    rng = random.Random(n)
    plain = unweighted(terms)
    assert all(w == 1 for w, _ in plain) and len(plain) == 2 * len(terms)
    for _ in range(3):
        m = _matrix(rng, n)
        assert raw_apply(plain, m) == raw_apply(terms, m)
    with pytest.raises(ValueError):
        unweighted([(F(-1), IDENTITY)])


def test_third_needs_two_unweighted_operators():
    """`third_complete`, `third_no_single`, `third_two`, `third_rank`."""
    assert matmul(dagger(VEE), VEE) == tuple(
        tuple(g(3) if r == c else g(0) for c in range(2)) for r in range(2)
    )
    check_channel(THIRD)
    assert is_unital(THIRD)
    # La matrice di Choi ha rango uno: un solo termine pesato.
    assert len(kraus_from_choi(choi(_map(THIRD), 2))) == 1
    # Nessun operatore solo: 1/3 non è somma di due quadrati razionali.
    assert single_operator(THIRD) is None
    bound = 60
    assert not any(
        9 * (a * a + b * b) == 3 * d * d
        for d in range(1, bound)
        for a in range(bound)
        for b in range(bound)
    )
    # Due operatori senza peso: 1/3 = |(1 + i)/3|² + |1/3|².
    c1, c2 = g(F(1, 3), F(1, 3)), g(F(1, 3))
    assert norm_sq(c1) + norm_sq(c2) == F(1, 3)
    pair = [(F(1), tuple(tuple(c * z for z in row) for row in VEE)) for c in (c1, c2)]
    rng = random.Random(3)
    for _ in range(5):
        m = _matrix(rng, 2)
        assert raw_apply(pair, m) == raw_apply(THIRD, m)


def test_single_operator_exists_when_the_weight_is_a_norm():
    # 1/2 = |(1 + i)/2|²: un solo operatore basta.
    terms = [(F(1, 2), ((g(1), g(1)), (g(1), g(-1))))]
    k = single_operator(terms)
    assert k is not None
    rng = random.Random(5)
    m = _matrix(rng, 2)
    assert raw_apply([(F(1), k)], m) == raw_apply(terms, m)
    with pytest.raises(ValueError):
        single_operator(flip_terms(F(1, 5)))
    with pytest.raises(ValueError):
        single_operator([(F(-1), IDENTITY)])


def test_identity_channel_has_one_operator():
    j = choi(lambda b: b, 3)
    terms = kraus_from_choi(j)
    assert len(terms) == 1 and preserves_trace(j)
    w, k = terms[0]
    assert w == 1 and k == identity(3)
