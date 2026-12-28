"""Da Choi a Kraus: `Universe.ChoiKraus` contro il calcolo diretto."""

import random
from fractions import Fraction as F
from itertools import product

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


def _form(m, v):
    """re⟨v, M v⟩, entrata per entrata su coppie di razionali."""
    total = F(0)
    for r, row in enumerate(m):
        for c, z in enumerate(row):
            # re(conj(v_r) · z · v_c)
            a, b = v[r]
            x = z.re * v[c][0] - z.im * v[c][1]
            y = z.re * v[c][1] + z.im * v[c][0]
            total += a * x + b * y
    return total


_UNITS = [(F(0), F(0)), (F(1), F(0)), (F(-1), F(0)), (F(0), F(1)), (F(0), F(-1))]


def _negative_by_search(m):
    """Un vettore con entrate in {0, ±1, ±i} e forma negativa, se c'è. La
    prima entrata non nulla è 1: la forma non vede una fase comune."""
    for v in product(_UNITS, repeat=len(m)):
        first = next((z for z in v if z != _UNITS[0]), None)
        if first == _UNITS[1] and _form(m, v) < 0:
            return v
    return None


def _negative_by_congruence(m):
    """Un vettore con forma negativa per una hermitiana non positiva, o
    `None` se è positiva. Tiene una base b con R = b† M b e la rende
    diagonale un passo alla volta; il vettore viene dalla base, e la sua
    forma è poi ricalcolata su M da `_form`."""
    n = len(m)
    zero, one = (F(0), F(0)), (F(1), F(0))

    def mul(s, t):
        return (s[0] * t[0] - s[1] * t[1], s[0] * t[1] + s[1] * t[0])

    def axpy(k, u, w):  # w + k u
        return tuple(
            (b[0] + mul(k, a)[0], b[1] + mul(k, a)[1])
            for a, b in zip(u, w, strict=True)
        )

    def entry(u, w):  # ⟨u, M w⟩
        total = zero
        for r in range(n):
            for c in range(n):
                z = mul((u[r][0], -u[r][1]), mul((m[r][c].re, m[r][c].im), w[c]))
                total = (total[0] + z[0], total[1] + z[1])
        return total

    base = [tuple(one if i == k else zero for i in range(n)) for k in range(n)]
    for k in range(n):
        pivot = entry(base[k], base[k])[0]
        if pivot < 0:
            return base[k]
        for r in range(k + 1, n):
            a = entry(base[r], base[k])  # ⟨b_r, M b_k⟩
            if a == zero:
                continue
            if pivot == 0:
                # ⟨b_r + λ b_k, M (b_r + λ b_k)⟩ = d + 2 re(λ a), λ = −(|d|+1)/a.
                d = entry(base[r], base[r])[0]
                size = a[0] * a[0] + a[1] * a[1]
                lam = (-(abs(d) + 1) * a[0] / size, (abs(d) + 1) * a[1] / size)
                return axpy(lam, base[k], base[r])
            # b_r ← b_r − (⟨b_k, M b_r⟩ / pivot) b_k
            base[r] = axpy((-a[0] / pivot, a[1] / pivot), base[k], base[r])
    return None


def test_factor_agrees_with_the_psd_decision():
    """`is_psd` non costruisce i termini ma usa la stessa eliminazione:
    l'accettazione è confermata dalla ricomposizione, il rifiuto da un
    vettore razionale esplicito con forma quadratica negativa."""
    rng = random.Random(7)
    accepted = rejected = searched = 0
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
            # Due vie al vettore; la forma è ricalcolata su M in entrambe.
            v = _negative_by_search(m)
            searched += v is not None
            assert v is None or _form(m, v) < 0
            u = _negative_by_congruence(m)
            assert u is not None and _form(m, u) < 0
            rejected += 1
        else:
            assert is_psd(m) and spread(terms, n) == m
            # Nessun vettore negativo, né piccolo né dalla congruenza.
            assert _negative_by_congruence(m) is None
            if n <= 3:
                assert _negative_by_search(m) is None
            accepted += 1
    assert accepted > 20 and rejected > 20
    # I vettori piccoli non bastano sempre: alcuni rifiuti chiedono la congruenza.
    assert 20 < searched < rejected


def test_factor_rejects_what_is_not_positive():
    with pytest.raises(ValueError):  # non hermitiana
        factor(((g(1), g(0, 1)), (g(0, 1), g(1))))
    with pytest.raises(ValueError):  # pivot negativo
        factor(((g(-1), g(0)), (g(0), g(1))))
    with pytest.raises(ValueError):  # pivot nullo, colonna non nulla
        factor(((g(0), g(1)), (g(1), g(0))))
    # I due rifiuti per positività, ciascuno con il suo vettore negativo.
    negative = ((g(-1), g(0)), (g(0), g(1)))
    assert _form(negative, ((F(1), F(0)), (F(0), F(0)))) == -1
    swap = ((g(0), g(1)), (g(1), g(0)))
    assert _form(swap, ((F(1), F(0)), (F(-1), F(0)))) == -2
    # Il pivot nullo non si vede sulla diagonale: serve la congruenza.
    hidden = ((g(0), g(0, 1), g(0)), (g(0, -1), g(5), g(0)), (g(0), g(0), g(1)))
    with pytest.raises(ValueError):
        factor(hidden)
    v = _negative_by_congruence(hidden)
    assert v is not None and _form(hidden, v) < 0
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
