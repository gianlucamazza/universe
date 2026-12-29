"""Independent examples for general rational upper certificates."""

from fractions import Fraction as F

import pytest

from universe.general_certificate import exact_certificate, threshold_certificate
from universe.ring import g
from universe.visibility_bounds import Certificate, identity
from universe.visibility_polar import transpose


def diag(*z):
    return tuple(
        tuple(z[i] if i == j else g() for j in range(len(z))) for i in range(len(z))
    )


def cost(cross, terms):
    return Certificate(identity(len(cross)), terms).verify_matrix(cross).upper


def test_exact_obstructed_singular():
    c = ((g(1), g(), g()), (g(1), g(), g()), (g(1), g(), g()))
    cross = transpose(c)
    terms = exact_certificate(cross, diag(g(1), g(), g()), F(3))
    assert cost(cross, terms) == 3


def test_exact_obstructed_full_rank():
    c = ((g(F(1, 4), F(1, 4)), g(F(1, 4))), (g(-F(1, 4)), g(F(1, 4), -F(1, 4))))
    cross = transpose(c)
    assert cost(
        cross, exact_certificate(cross, diag(g(F(1, 2)), g(F(1, 2))), F(3, 4))
    ) == F(3, 4)


def test_irrational_3x3_cut():
    cross = diag(g(1), g(1, 1), g(2))  # t = (3 + sqrt(2))^2 = 11 + 6 sqrt(2)
    q = F(194853, 10000)
    terms = threshold_certificate(cross, q)
    assert terms is not None
    u = cost(cross, terms)
    assert u < q and u >= 11 and (u - 11) ** 2 >= 72
    assert threshold_certificate(cross, F(19), bits=(16,)) is None


def test_exact_root_rejects_bad_gram():
    with pytest.raises(ValueError):
        exact_certificate(diag(g(1), g(1)), diag(g(1), g()), F(1))


def test_zero():
    cross = diag(g(), g(), g())
    assert cost(cross, threshold_certificate(cross, F(1))) == 0
    assert threshold_certificate(cross, F(0)) is None


def test_nondiagonal_full_and_rank_two():
    examples = (
        (((g(1), g(0, 1), g(2)), (g(), g(1, 1), g(1)), (g(1), g(1), g(0, -1))), F(26)),
        (
            ((g(1), g(2), g(3)), (g(0, 1), g(1), g(1, 1)), (g(1, 1), g(3), g(4, 1))),
            F(60),
        ),
    )
    for c, threshold in examples:
        cross = transpose(c)
        terms = threshold_certificate(cross, threshold)
        assert terms is not None
        assert cost(cross, terms) < threshold


def test_strict_threshold_at_rational_nonattainment():
    # A rank-one matrix with squared trace norm 3. No rational gate reaches
    # that value, but rational factor certificates reach it exactly.
    cross = ((g(1), g(1), g(1)), (g(),) * 3, (g(),) * 3)
    assert threshold_certificate(cross, F(3), bits=(16,)) is None
    terms = threshold_certificate(cross, F(301, 100), bits=(16,))
    assert terms is not None
    assert 3 <= cost(cross, terms) < F(301, 100)
