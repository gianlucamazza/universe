"""Rational diagonal effects with an explicitly calibrated projector."""

from fractions import Fraction


def diagonal_weight(p: Fraction, x: Fraction, y: Fraction) -> Fraction:
    """Universe.Effects.calibrated on the rational unit interval."""
    for value in (p, x, y):
        if not isinstance(value, (int, Fraction)):
            raise TypeError("expected an exact rational")
        if not 0 <= value <= 1:
            raise ValueError("outside the unit interval")
    return Fraction(p) * x + (1 - Fraction(p)) * y
