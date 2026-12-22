from dataclasses import replace
from fractions import Fraction as Q

import pytest

from universe.local_recovery import signal, strings
from universe.ring import Gauss, g
from universe.visibility_bounds import Certificate, Term, direct, identity

ZERO, ONE, IM = g(), g(1), g(0, 1)


def test_two_entangled_branches_exact_optimum():
    # Due pesi di Schmidt diversi e una fase sul secondo cammino.
    a, b = g(Q(3, 5)), g(Q(4, 5))
    u, v = (a, ZERO, ZERO, b), (b, ZERO, ZERO, IM * a)
    w = ((ONE, ZERO), (ZERO, -IM))
    e, f = (ONE, ZERO), (ZERO, ONE)
    terms = (Term(e, e, Q(12, 25)), Term(f, (ZERO, IM), Q(12, 25)))
    proof = Certificate(w, terms)
    result = proof.verify(u, v, 1)
    assert result.gain == g(Q(24, 25))
    assert result.lower == result.upper == Q(576, 625)
    assert direct(u, v, 1, w).verify(u, v, 1).upper == 1
    assert Certificate(identity(2), terms).verify(u, v, 1).gap > 0


def test_noncontiguous_access_against_all_pauli_signals():
    u = [g(Q(i, 2)) for i in (0, 1, 1, 0, 1, 0, 0, -1)]
    v = [g(0, Q(i, 2)) for i in (1, 0, 1, 0, 0, 1, 0, 1)]
    for mask in range(8):
        words = [i for i in range(8) if i & mask == i]
        for x, z in strings(mask):
            w = tuple(
                tuple(
                    g((-1) ** ((j & z).bit_count())) if i == j ^ x else ZERO
                    for j in words
                )
                for i in words
            )
            assert direct(u, v, mask, w).verify(u, v, mask).gain == signal(u, v, x, z)


def test_blind_zero_certificate_and_invalid_inputs():
    u, v = (ONE, ZERO), (ZERO, ONE)
    proof = Certificate(identity(1), ())
    assert proof.verify(u, v, 0).upper == 0
    with pytest.raises(ValueError, match="fattorizzazione"):
        proof.verify(u, u, 0)
    good = direct(u, v, 1, identity(2))
    t = good.terms[0]
    for bad in (
        replace(t, d=Q(-1)),
        replace(t, d=0.5),
        replace(t, x=(ONE,)),
        replace(t, y=(ONE, ZERO)),
        replace(t, d=Q(2)),
    ):
        with pytest.raises(ValueError):
            replace(good, terms=(bad,)).verify(u, v, 1)
    for gate in (identity(1), ((ONE, ONE), (ZERO, ZERO)), ((Gauss(1.0), ZERO), v)):
        with pytest.raises(ValueError):
            replace(good, gate=gate).verify(u, v, 1)
    with pytest.raises(ValueError):
        proof.verify((ONE, ONE), u, 0)
