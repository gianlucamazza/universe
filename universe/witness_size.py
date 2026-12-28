"""Grandezza dei testimoni espliciti: una misura, non un teorema.

Per una soglia a distanza `10⁻ᵏ` dall'estremo `F + 2√D`, si contano i bit del
più grande numeratore o denominatore della porta di
`universe.visibility_rational_cut.threshold_gate` e del certificato di
`universe.certificate_cut.threshold_certificate`. Per queste formule nessun
limite è dimostrato: i numeri dipendono dalle formule scelte, non dal problema.
Il limite dimostrato è per la costruzione di `universe.witness_bound`.
"""

from fractions import Fraction
from math import isqrt

from universe.certificate_cut import threshold_certificate
from universe.visibility_bounds import Matrix
from universe.visibility_optimum import det_norm, frobenius
from universe.visibility_rational_cut import threshold_gate


def bits(x: Fraction) -> int:
    """Bit del più grande fra numeratore, in valore assoluto, e denominatore."""
    return max(abs(x.numerator).bit_length(), x.denominator.bit_length())


def bracket(m: Matrix, digits: int) -> tuple[Fraction, Fraction]:
    """Due razionali `lo < F + 2√D < hi` con `hi − lo = 3 · 10⁻ᵏ`, `k = digits`."""
    if isinstance(digits, bool) or not isinstance(digits, int) or digits < 0:
        raise ValueError("expected a natural number of digits")
    scale = 10**digits
    f, d = frobenius(m), det_norm(m)
    root = Fraction(isqrt(d.numerator * scale * scale // d.denominator), scale)
    return f + 2 * root - Fraction(1, scale), f + 2 * root + Fraction(2, scale)


def gate_bits(m: Matrix, digits: int) -> int:
    """Bit della porta che supera la soglia inferiore di `bracket`."""
    gate = threshold_gate(m, bracket(m, digits)[0])
    if gate is None:
        raise ArithmeticError("threshold not below the supremum")
    return max(bits(x) for row in gate for z in row for x in (z.re, z.im))


def certificate_bits(m: Matrix, digits: int) -> int:
    """Bit del certificato che sta sotto la soglia superiore di `bracket`."""
    ts = threshold_certificate(m, bracket(m, digits)[1])
    if ts is None:
        raise ArithmeticError("threshold not above the supremum")
    return max(
        max(bits(t.d), *(bits(x) for v in (t.x, t.y) for z in v for x in (z.re, z.im)))
        for t in ts
    )
