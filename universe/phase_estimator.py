"""Exact two-quadrature estimator with a known nonzero gain."""

from fractions import Fraction

from universe.ring import Gauss, g, norm_sq
from universe.sampling import Word, score


def estimate(gain: Gauss, x: Word, y: Word) -> Gauss:
    """Divide the measured complex mean by the calibrated gain."""
    v2 = norm_sq(gain)
    if not 0 < v2 <= 1 or not x or len(x) != len(y):
        raise ValueError("servono guadagno non nullo e due campioni di uguale taglia")
    signal = g(Fraction(score(x), len(x)), Fraction(score(y), len(y)))
    return signal * gain.conj() * g(1 / v2)


def risk(gain: Gauss, z: Gauss, n: int) -> Fraction:
    """Expected squared phase error for n fresh samples of each quadrature."""
    v2 = norm_sq(gain)
    if not 0 < v2 <= 1 or norm_sq(z) != 1 or n <= 0:
        raise ValueError("servono fase unitaria, guadagno non nullo e campioni")
    return (2 - v2) / (n * v2)
