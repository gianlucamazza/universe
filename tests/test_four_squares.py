"""Four squares: the executed descent against independent brute-force oracles."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

import pytest

from universe.four_squares import (
    amplitudes,
    descend,
    euler,
    four_squares,
    proper_divisor,
    rational_four_squares,
    small_multiple,
)
from universe.ring import norm_sq


def _oracle_prime(n: int) -> bool:
    """Independent sieve-free primality by counting divisors."""
    return n > 1 and sum(1 for k in range(1, n + 1) if n % k == 0) == 2


def _oracle_two_squares(n: int) -> bool:
    return any(isqrt(n - x * x) ** 2 == n - x * x for x in range(isqrt(n) + 1))


def _oracle_three_squares(n: int) -> bool:
    return any(
        _oracle_two_squares(n - x * x) for x in range(isqrt(n) + 1) if x * x <= n
    )


def test_every_small_natural():
    for n in range(4000):
        four = four_squares(n)
        assert len(four) == 4 and all(type(x) is int for x in four)
        assert sum(x * x for x in four) == n


def test_four_are_needed_exactly_where_three_fail():
    # Legendre's exceptions 4^a (8b + 7), found here by exhaustive search:
    # on them every decomposition must use four nonzero squares.
    for n in range(1, 400):
        if not _oracle_three_squares(n):
            assert all(four_squares(n))
            m = n
            while m % 4 == 0:
                m //= 4
            assert m % 8 == 7


def test_proper_divisor_against_oracle():
    for n in range(2, 600):
        k = proper_divisor(n)
        assert (k is None) == _oracle_prime(n)
        if k is not None:
            assert 1 < k < n and n % k == 0


def test_small_multiple_against_exhaustive_search():
    for n in (p for p in range(3, 400) if _oracle_prime(p)):
        x, y, m = small_multiple(n)
        assert 0 < m < n and x * x + y * y + 1 == m * n
        half = (n - 1) // 2
        assert 0 <= x <= half and 0 <= y <= half
        # The squares of 0..half are distinct modulo n, as the proof uses.
        assert len({z * z % n for z in range(half + 1)}) == half + 1
    for bad in (0, 1, 2, 9, 15, 16):
        with pytest.raises(ValueError):
            small_multiple(bad)


def test_descent_strictly_decreases():
    for n in (7, 23, 103, 1009, 10007, 1000003):
        x, y, m = small_multiple(n)
        four = (x, y, 1, 0)
        steps = 0
        while m > 1:
            four, r = descend(four, m, n)
            assert 0 < r < m and sum(z * z for z in four) == r * n
            m, steps = r, steps + 1
        assert sum(z * z for z in four) == n
        assert steps <= n.bit_length()


def test_descent_rejects_a_divisor():
    # m = 3 divides n = 9: the residues vanish and the step must refuse.
    with pytest.raises(ValueError):
        descend((3, 3, 3, 0), 3, 9)
    with pytest.raises(ValueError):
        descend((1, 1, 1, 0), 1, 3)
    with pytest.raises(ValueError):
        descend((1, 1, 1, 1), 2, 3)


def test_euler_identity():
    rng = Random(90)
    for _ in range(300):
        p = tuple(rng.randint(-50, 50) for _ in range(4))
        q = tuple(rng.randint(-50, 50) for _ in range(4))
        left = sum(x * x for x in p) * sum(x * x for x in q)
        assert sum(x * x for x in euler(p, q)) == left


def test_large_and_composite():
    rng = Random(7)
    # The search for the small multiple is linear in the largest prime factor.
    for n in (1000003, 999983 * 1000003, 2**40, 3**20 * 7**5, 104729**2):
        assert sum(x * x for x in four_squares(n)) == n
    for _ in range(200):
        n = rng.randrange(10**6)
        assert sum(x * x for x in four_squares(n)) == n


def test_rationals_and_amplitudes():
    rng = Random(11)
    for p in (F(0), F(1), F(3, 4), F(7, 15), F(1, 7), F(9, 25), F(22, 7)):
        assert sum(x * x for x in rational_four_squares(p)) == p
        z, w = amplitudes(p)
        assert norm_sq(z) + norm_sq(w) == p
    for _ in range(200):
        p = F(rng.randint(0, 3000), rng.randint(1, 300))
        assert sum(x * x for x in rational_four_squares(p)) == p


def test_normalized_law_becomes_a_state():
    # The masses 3/28 and 3/14 are not sums of two rational squares.
    masses = (F(3, 28), F(1, 4), F(3, 14), F(3, 7))
    law = dict(zip(product((0, 1), repeat=2), masses, strict=True))
    assert sum(law.values()) == 1
    state = {w: amplitudes(p) for w, p in law.items()}
    assert all(norm_sq(z) + norm_sq(a) == law[w] for w, (z, a) in state.items())
    assert sum(norm_sq(z) + norm_sq(a) for z, a in state.values()) == 1


def test_validation():
    for bad in (-1, F(-1, 2)):
        with pytest.raises(ValueError):
            rational_four_squares(bad)
    with pytest.raises(ValueError):
        four_squares(-3)
    for bad in (0.5, True, "3"):
        with pytest.raises(TypeError):
            four_squares(bad)
        with pytest.raises(TypeError):
            rational_four_squares(bad)
