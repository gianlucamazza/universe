"""Traccia esplicita sullo stato congiunto, indipendente dalla prova Lean."""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.ring import g, norm_sq

ZERO, ONE = g(), g(1)
ALPHA, BETA = g(F(3, 5)), g(0, F(4, 5))
# Righe: parola nascosta. Colonne: parola accessibile.
U = ((g(F(3, 5)), ZERO), (ZERO, g(F(4, 5))))
V = ((g(F(4, 5)), ZERO), (ZERO, g(0, F(3, 5))))
MIX = ((g(F(1, 3)), g(F(2, 3))), (g(0, F(2, 3)), ZERO))
GATES = [
    ((ONE, ZERO), (ZERO, ONE)),
    ((ONE, ZERO), (ZERO, g(0, -1))),
    ((ZERO, ONE), (ONE, ZERO)),
    ((g(F(3, 5)), g(0, F(4, 5))), (g(0, F(4, 5)), g(F(3, 5)))),
]


def dot(x, y):
    return sum((a.conj() * b for a, b in zip(x, y, strict=True)), ZERO)


def act(gate, col):
    return tuple(sum((w * x for w, x in zip(r, col, strict=True)), ZERO) for r in gate)


def system(gate, u, v):
    psi = [
        [tuple(ALPHA * x for x in col) for col in u],
        [act(gate, tuple(BETA * x for x in col)) for col in v],
    ]
    return [
        [
            sum(
                (
                    psi[s][b][a] * psi[t][b][a].conj()
                    for b, a in product(range(2), repeat=2)
                ),
                ZERO,
            )
            for t in range(2)
        ]
        for s in range(2)
    ]


@pytest.mark.parametrize("gate", GATES)
@pytest.mark.parametrize(("u", "v"), list(product([U, V, MIX], repeat=2)))
def test_gain_is_system_coherence(gate, u, v):
    rho = system(gate, u, v)
    gain = sum((dot(a, act(gate, b)) for a, b in zip(u, v, strict=True)), ZERO)
    assert rho[1][0] == BETA * ALPHA.conj() * gain == rho[0][1].conj()
    assert (rho[0][0], rho[1][1]) == (g(F(9, 25)), g(F(16, 25)))
    p, q = F(9, 25), F(16, 25)
    purity = sum((rho[s][t] * rho[t][s] for s in (0, 1) for t in (0, 1)), ZERO)
    assert purity == g(p * p + q * q + 2 * p * q * norm_sq(gain))


@pytest.mark.parametrize(("u", "v"), list(product([U, V, MIX], repeat=2)))
def test_cross_weight_is_trace_of_reduced_product(u, v):
    cross = sum(
        norm_sq(sum((u[b][i].conj() * v[b][j] for b in range(2)), ZERO))
        for i, j in product(range(2), repeat=2)
    )
    rho = [[[dot(w[c], w[b]) for c in range(2)] for b in range(2)] for w in (u, v)]
    trace = sum(
        (rho[0][b][c] * rho[1][c][b] for b, c in product(range(2), repeat=2)), ZERO
    )
    assert trace == g(cross)
