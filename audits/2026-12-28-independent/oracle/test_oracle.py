"""Regression tests for the independent audit, not the Universe classifier."""

from fractions import Fraction as Fr

from oracle import G, classify, eye, mat, mul, tr


def test_exact_attainable_large_denominator():
    c = mat([[Fr(1, 10**4), 0, 0], [0, 0, 0], [0, 0, 0]])
    assert tr(mul(eye(3), c)).n() == Fr(1, 10**8)
    status, t, u = classify(c)
    assert status == "ATTAINED" and t == Fr(1, 10**8) and u is not None


def test_tiny_nonzero_never_divides_by_zero_or_claims_irrational():
    c = mat([[Fr(1, 10**21), 0, 0], [0, 0, 0], [0, 0, 0]])
    status, t, _ = classify(c)
    assert status in {"ATTAINED", "UNDETERMINED"}
    if status == "ATTAINED":
        assert t == Fr(1, 10**42)


def test_exact_irrational_case():
    c = mat([[1, 0, 0], [0, G(1, 1), 0], [0, 0, 2]])
    assert classify(c)[0] == "IRRATIONAL"
