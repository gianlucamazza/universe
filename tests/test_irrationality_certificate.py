from dataclasses import replace
from fractions import Fraction as F

import pytest

from universe.attainment import Status, classify
from universe.ring import g
from universe.visibility_bounds import identity


def diag(*z):
    return tuple(
        tuple(z[i] if i == j else g() for j in range(len(z))) for i in range(len(z))
    )


def test_irrational_certificate_replays_and_rejects_tampering():
    cross = diag(g(1), g(1, 1), g(2))
    v = classify(cross)
    assert v.status is Status.SUPREMUM_ONLY and v.value is None
    witness = v.irrationality
    assert witness is not None
    assert witness.verify(cross) == (v.lower, v.upper)
    with pytest.raises(ValueError):
        witness.verify(diag(g(1), g(1), g(2)))
    with pytest.raises(ValueError):
        replace(witness, denominator=witness.denominator + 1).verify(cross)
    with pytest.raises(ValueError):
        e = replace(witness.enclosures[0], lower_matrix=identity(3))
        replace(witness, enclosures=(e,)).verify(cross)


def test_rational_and_inconclusive_do_not_carry_irrational_witness():
    assert classify(diag(g(F(1, 10**4)), g())).irrationality is None
    k = 10**9
    cross = ((g(1), g(), g()), (g(), g(k), g(1)), (g(), g(), g()))
    v = classify(cross, bits=(16,))
    assert v.status is Status.UNDETERMINED and v.irrationality is None


def test_irrationality_singular_fractional_gram():
    cross = diag(g(F(1, 7)), g(F(1, 3), F(1, 3)), g())
    v = classify(cross)
    witness = v.irrationality
    assert witness is not None and witness.denominator == 441
    assert witness.verify(cross) == (v.lower, v.upper)
    with pytest.raises(ValueError):
        replace(witness, enclosures=()).verify(cross)
