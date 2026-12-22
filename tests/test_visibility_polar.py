from dataclasses import replace
from fractions import Fraction as F

import pytest

from universe.ring import g, norm_sq
from universe.visibility_bounds import adjoint, identity, multiply
from universe.visibility_polar import (
    align_columns,
    certify,
    positive_terms,
    transpose,
)


def diagonal(*xs):
    return tuple(
        tuple(g(x) if i == j else g() for j in range(len(xs))) for i, x in enumerate(xs)
    )


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5, 8])
@pytest.mark.parametrize("singular", [False, True])
def test_general_dimension(n, singular):
    weights = [F(i + 1) if not singular or i % 2 else F(0) for i in range(n)]
    if not sum(weights):
        weights[0] = F(1)
    r = diagonal(*(x / sum(weights) for x in weights))
    # complex rational unitary with nontrivial mixing
    w = [list(row) for row in identity(n)]
    if n >= 2:
        w[0][:2] = [g(F(3, 5)), g(0, F(4, 5))]
        w[1][:2] = [g(0, F(4, 5)), g(F(3, 5))]
    w = tuple(map(tuple, w))
    r = multiply(multiply(w, r), adjoint(w))
    c = g(F(2, 7), F(3, 7))
    cross = transpose(
        multiply(adjoint(w), tuple(tuple(c * z for z in row) for row in r))
    )
    example = certify(cross, r, norm_sq(c))
    assert example is not None
    assert example.verify(cross) == norm_sq(c)
    assert multiply(adjoint(example.gate), example.gate) == identity(n)
    with pytest.raises(ValueError):
        replace(example, gain=g(9)).verify(cross)


def test_obstruction_padded_singular():
    # 2x2 rational cross with C* C = (3/16) I, embedded in dimension 4.
    q = F(1, 4)
    cross = (
        (g(q, q), g(-q), g(), g()),
        (g(q), g(q, -q), g(), g()),
        (g(),) * 4,
        (g(),) * 4,
    )
    r = diagonal(F(1, 2), F(1, 2), 0, 0)
    assert certify(cross, r, F(3, 4)) is None
    with pytest.raises(ValueError):
        certify(cross, r, F(1, 2))


def test_zero_and_invalid():
    cross = diagonal(0, 0, 0)
    r = diagonal(F(1, 2), F(1, 2), 0)
    w = certify(cross, r, F(0))
    assert w is not None and w.verify(cross) == 0
    with pytest.raises(ValueError):
        certify(cross, diagonal(1, 1, 1), F(0))
    with pytest.raises(ValueError):
        certify(cross, diagonal(2, -1, 0), F(0))
    with pytest.raises(ValueError):
        positive_terms(((g(), g(1)), (g(1), g(1))))
    with pytest.raises(ValueError):
        positive_terms(((g(1), g(1)), (g(), g(1))))
    with pytest.raises(ValueError):
        align_columns(identity(2), diagonal(1, 0))


def test_rank_one_three_dimensional_obstruction():
    # C has one column of squared length 3/4. The supremum is rational
    # but not a Gaussian-rational norm; no rational unitary attains it.
    cross = ((g(F(1, 2)),) * 3, (g(),) * 3, (g(),) * 3)
    assert certify(cross, diagonal(1, 0, 0), F(3, 4)) is None


def test_reject_bad_factor_certificate():
    cross = diagonal(F(1, 3), F(1, 3), F(1, 3))
    witness = certify(cross, cross, F(1))
    assert witness is not None
    with pytest.raises(ValueError):
        replace(witness, terms=witness.terms[:-1]).verify(cross)


def test_integer_components_are_exact():
    from universe.ring import Gauss

    # Direct dataclass construction is accepted by the existing verifier.
    # An integer pivot of 3 must not take a binary-float reciprocal.
    terms = positive_terms(((Gauss(3, 0), Gauss(1, 0)), (Gauss(1, 0), Gauss(1, 0))))
    assert terms[0][1][1] == g(F(1, 3))
    assert terms[1][0] == F(2, 3)


def test_generic_certificate_not_clamped():
    # A matrix need not represent normalized pure branches. Its optimum may
    # exceed one, unlike the physical Certificate.verify entry point.
    cross = diagonal(2, 1)
    w = certify(cross, diagonal(F(2, 3), F(1, 3)), F(9))
    assert w is not None
    assert w.verify(cross) == 9


def test_reject_inexact_gain():
    from universe.ring import Gauss

    cross = diagonal(1, 0)
    w = certify(cross, cross, F(1))
    assert w is not None
    with pytest.raises(ValueError):
        replace(w, gain=Gauss(1.0, 0.0)).verify(cross)
