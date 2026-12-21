from fractions import Fraction as F
from itertools import product

import pytest

from universe.dynamics import pauli
from universe.epistemology import expectation
from universe.interference import error, overlap, packing, readable_fragments, weight
from universe.ontology import Operator, State
from universe.ring import g, law_ring

H = g(F(1, 2), F(1, 2))
A, B = g(F(3, 5)), g(F(4, 5))
ZERO, ONE, IMAG = g(), g(1), g(0, 1)


def test_signal_against_full_pauli_measurements():
    law = law_ring()
    x, y, _ = pauli(law)
    r = law.ring
    eye = Operator.eye(r, 4)
    u, v = (A, ZERO, ZERO, IMAG * B), (B, ZERO, ZERO, A)
    signals = []
    for z in [ONE, IMAG, A + IMAG * B]:
        joint = State(tuple(r.constant(H * a) for a in u + tuple(z * b for b in v)))
        xx, yy = [expectation(joint, op.tensor(eye)).evaluate({}) for op in (x, y)]
        assert xx.im == yy.im == 0
        signal = g(xx.re, yy.re)
        assert signal == overlap(u, v) * z
        signals.append((z, signal))
    for (z, s), (w, t) in product(signals, repeat=2):
        assert weight(s - t) == weight(overlap(u, v)) * weight(z - w)


def test_all_two_bit_decoders_against_grouped_optimum():
    for u, v in product(
        [(A, ZERO, ZERO, B), (IMAG * B, ZERO, ZERO, A), (H, H, ZERO, ZERO)],
        repeat=2,
    ):
        for mask in range(4):
            scores = []
            for decisions in product([False, True], repeat=4):
                loss = sum(
                    weight(a if decisions[i & mask] else b)
                    for i, (a, b) in enumerate(zip(u, v, strict=True))
                )
                assert (1 - loss) ** 2 + weight(overlap(u, v)) <= 1
                scores.append(loss / 2)
            assert error(u, v, mask) == min(scores)


def test_correlated_records_saturate_but_do_not_multiply():
    # The same noisy record is copied into every bit. No independence.
    for n in range(1, 6):
        middle = (ZERO,) * (2**n - 2)
        u, v = (A, *middle, B), (B, *middle, A)
        eps = F(9, 25)
        assert error(u, v, 0) == F(1, 2)
        assert packing(readable_fragments(u, v, eps)) == n
        assert readable_fragments(u, v, eps - F(1, 1000)) == []
        gain = weight(overlap(u, v))
        assert gain == 4 * eps * (1 - eps) == F(576, 625)
        if n > 1:
            assert gain > (4 * eps * (1 - eps)) ** n


def test_partial_reversal_preserves_untouched_readers():
    u, v = (ONE,) + (ZERO,) * 7, (ZERO,) * 7 + (ONE,)
    assert packing(readable_fragments(u, v, F(0))) == 3
    for touched in range(8):
        hot = tuple(v[i ^ touched] for i in range(8))
        for mask in range(8):
            if mask & touched == 0:
                assert error(u, hot, mask) == error(u, v, mask)
        assert overlap(u, hot) == (ONE if touched == 7 else ZERO)


def test_reject_invalid_inputs():
    for u, v in [([], []), ([ONE], [ZERO]), ([ONE], [ONE, ZERO])]:
        with pytest.raises(ValueError):
            overlap(u, v)
    for mask in [-1, 2]:
        with pytest.raises(ValueError):
            error([ONE, ZERO], [ZERO, ONE], mask)
    with pytest.raises(ValueError):
        error([ONE, ZERO, ZERO], [ZERO, ONE, ZERO], 1)
    with pytest.raises(ValueError):
        readable_fragments([ONE], [ONE], F(1, 2))
    with pytest.raises(ValueError):
        packing([0])
