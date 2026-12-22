"""The recovery levels on the same branches, across the two representations."""

import random
from fractions import Fraction as Q

from universe.local_recovery import apply_pauli, gram, submasks, witness
from universe.rational_recovery import _columns, synthesize
from universe.ring import ZERO_G, g

VALUES = (g(0), g(0), g(1), g(-1), g(0, 1), g(Q(1, 2), Q(1, 2)))


def _branches(rng, size):
    while True:
        u = [rng.choice(VALUES) for _ in range(size)]
        v = [rng.choice(VALUES) for _ in range(size)]
        if any(not x.is_zero() for x in u) and any(not x.is_zero() for x in v):
            return u, v


def _cross(u, v, access):
    """Σ_b conj(u_b i) v_b j from the columns of RationalRecovery."""
    cu, cv = _columns(u, access), _columns(v, access)
    words = submasks(access)
    out = {}
    for i, a in enumerate(words):
        for j, b in enumerate(words):
            total = ZERO_G
            for x, y in zip(cu, cv, strict=True):
                total = total + x[i].conj() * y[j]
            out[a, b] = total
    return out


def _reduced(columns):
    return [
        [sum((y[i].conj() * x[i] for i in range(len(x))), ZERO_G) for y in columns]
        for x in columns
    ]


def test_gram_is_the_cross_matrix():
    rng = random.Random(11)
    for _ in range(200):
        u, v = _branches(rng, 8)
        for access in range(8):
            assert gram(u, v, access) == _cross(u, v, access)


def test_levels_are_nested():
    # u normalizzato su tre siti. Una stringa di Pauli sull'accesso lascia
    # uguali i ridotti: recupero integrale, quindi anche segnale. Un flip
    # su un sito nascosto li rende diversi: niente recupero integrale.
    rng = random.Random(12)
    full = blocked = 0
    for _ in range(60):
        u = [ZERO_G] * 8
        w1, w2 = rng.sample(range(8), 2)
        u[w1], u[w2] = g(Q(3, 5)), g(0, Q(4, 5))
        for access in range(1, 8):
            hidden = 7 ^ access
            x, z = rng.choice(submasks(access)), rng.choice(submasks(access))
            v = apply_pauli(u, x, z)
            assert synthesize(u, v, access) is not None
            assert witness(u, v, access) is not None
            full += 1
            if hidden:
                flipped = apply_pauli(u, rng.choice(submasks(hidden)[:-1]), 0)
                if _reduced(_columns(u, access)) != _reduced(_columns(flipped, access)):
                    assert synthesize(u, flipped, access) is None
                    blocked += 1
    assert full == 60 * 7 and blocked > 0
