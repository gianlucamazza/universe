"""Completa positività: `Universe.CompletePositivity` contro il calcolo diretto."""

import random
from fractions import Fraction as F

import pytest

from universe.complete_positivity import (
    BELL,
    SINGLET,
    ampliate,
    choi,
    is_completely_positive,
    lifts,
    transpose,
    unit,
)
from universe.effects_dimension import is_psd
from universe.kraus_channels import (
    IDENTITY,
    PAULI_X,
    ROTATION,
    check_channel,
    classical_terms,
    damp_terms,
    depol_terms,
    flip_table,
    flip_terms,
    form,
    is_hermitian,
    joint_damp_terms,
    joint_flip_terms,
    outer,
    phase_terms,
    raw_apply,
    trace,
)
from universe.ring import g

CHANNELS = [
    flip_terms(F(1, 5)),
    phase_terms(F(3, 10)),
    depol_terms(F(1, 2)),
    damp_terms(F(3, 5)),
    classical_terms(flip_table(F(1, 4))),
    [(F(1), ROTATION)],
    [(F(1, 3), ROTATION), (F(2, 3), PAULI_X)],
]
CHANNELS2 = [joint_flip_terms(F(1, 5)), joint_damp_terms(F(3, 5))]


def _vector(rng, n):
    return tuple(
        g(F(rng.randint(-4, 4), 3), F(rng.randint(-4, 4), 5)) for _ in range(n)
    )


def _positive(rng, n, rank):
    """Somma di proiettori pesati: positivo per costruzione."""
    total = tuple(tuple(g(0) for _ in range(n)) for _ in range(n))
    for _ in range(rank):
        v = _vector(rng, n)
        p = outer(v, v)
        total = tuple(
            tuple(a + b for a, b in zip(r, s, strict=True))
            for r, s in zip(total, p, strict=True)
        )
    return total


@pytest.mark.parametrize("ancilla", [1, 2, 3])
def test_ampliate_is_the_lifted_channel(ancilla):
    """`ampliate_lift`: E ⊗ id è il canale con operatori K ⊗ 1."""
    rng = random.Random(92 + ancilla)
    for terms in CHANNELS:
        check_channel(lifts(terms, ancilla))
        for _ in range(3):
            m = tuple(_vector(rng, 2 * ancilla) for _ in range(2 * ancilla))
            direct = ampliate(lambda b, t=terms: raw_apply(t, b), m, 2, ancilla)
            assert direct == raw_apply(lifts(terms, ancilla), m)


@pytest.mark.parametrize("ancilla", [1, 2, 3])
def test_kraus_maps_are_completely_positive(ancilla):
    """`kraus_completely_positive`, `ampliate_state`."""
    rng = random.Random(7 * ancilla)
    for terms in CHANNELS:
        for rank in (1, 2, 4):
            m = _positive(rng, 2 * ancilla, rank)
            image = ampliate(lambda b, t=terms: raw_apply(t, b), m, 2, ancilla)
            assert is_psd(image)
            assert is_hermitian(image)
            assert trace(image) == trace(m)
            for _ in range(4):
                assert form(_vector(rng, 2 * ancilla), image).re >= 0


def test_two_record_channels_with_an_ancilla():
    rng = random.Random(4)
    for terms in CHANNELS2:
        m = _positive(rng, 8, 3)
        image = ampliate(lambda b, t=terms: raw_apply(t, b), m, 4, 2)
        assert is_psd(image) and trace(image) == trace(m)
        assert image == raw_apply(lifts(terms, 2), m)


def test_choi_criterion_agrees():
    """Controllo indipendente, non in Lean: la matrice di Choi è positiva."""
    for terms in CHANNELS:
        assert is_completely_positive(lambda b, t=terms: raw_apply(t, b), 2)
    for terms in CHANNELS2:
        assert is_completely_positive(lambda b, t=terms: raw_apply(t, b), 4)
    assert not is_completely_positive(transpose, 2)
    assert not is_completely_positive(transpose, 3)


def test_transpose_is_positive_and_trace_preserving():
    """`transpose_state`."""
    rng = random.Random(11)
    for n in (2, 3, 4):
        for rank in (1, 2, n):
            m = _positive(rng, n, rank)
            image = transpose(m)
            assert is_psd(image) and is_hermitian(image)
            assert trace(image) == trace(m)
            v = _vector(rng, n)
            conj = tuple(z.conj() for z in v)
            assert form(v, image) == form(conj, m)


def test_transpose_is_not_completely_positive():
    """`transpose_bell`, `transpose_not_completely_positive`."""
    assert is_psd(BELL) and is_hermitian(BELL) and trace(BELL) == g(1)
    image = ampliate(transpose, BELL, 2, 2)
    assert form(SINGLET, image) == g(-1)
    assert not is_psd(image)
    # L'immagine è lo scambio diviso due.
    swap = tuple(
        tuple(
            g(F(1, 2)) if (r, c) in ((0, 0), (1, 2), (2, 1), (3, 3)) else g(0)
            for c in range(4)
        )
        for r in range(4)
    )
    assert image == swap


def test_transpose_has_no_small_kraus_list():
    """`transpose_not_kraus`, su liste a pesi non negativi con operatori di
    Pauli e unità di matrice: nessuna riproduce la trasposta sulle unità."""
    pieces = [IDENTITY, PAULI_X, ((g(1), g(0)), (g(0), g(-1)))]
    pieces += [unit(2, i, j) for i in range(2) for j in range(2)]
    weights = (F(0), F(1, 2), F(1))
    units = [unit(2, i, j) for i in range(2) for j in range(2)]
    for a in range(len(pieces)):
        for b in range(a, len(pieces)):
            for wa in weights:
                for wb in weights:
                    terms = [(wa, pieces[a]), (wb, pieces[b])]
                    assert any(raw_apply(terms, m) != transpose(m) for m in units)


def test_negative_weights_break_complete_positivity():
    """Senza l'ipotesi sui pesi il teorema è falso: la trasposta è
    ½(ρ + XρX + ZρZ − YρY), una lista completa con un peso negativo."""
    y = ((g(0), g(0, -1)), (g(0, 1), g(0)))
    z = ((g(1), g(0)), (g(0), g(-1)))
    terms = [(F(1, 2), IDENTITY), (F(1, 2), PAULI_X), (F(1, 2), z), (F(-1, 2), y)]
    for i in range(2):
        for j in range(2):
            assert raw_apply(terms, unit(2, i, j)) == transpose(unit(2, i, j))
    with pytest.raises(ValueError):
        check_channel(terms)
    assert not is_psd(ampliate(lambda b: raw_apply(terms, b), BELL, 2, 2))


def test_choi_of_identity_and_bad_input():
    assert choi(lambda b: b, 2) == tuple(
        tuple(g(1) if r in (0, 3) and c in (0, 3) else g(0) for c in range(4))
        for r in range(4)
    )
    with pytest.raises(ValueError):
        ampliate(transpose, BELL, 2, 3)
    with pytest.raises(ValueError):
        ampliate(transpose, BELL, 0, 4)
    with pytest.raises(ValueError):
        lifts(flip_terms(F(1, 5)), 0)
    with pytest.raises(ValueError):
        ampliate(lambda b: IDENTITY + IDENTITY, BELL, 2, 2)
