"""Certificati razionali del limite superiore vicini a `F + 2√D`.

Per `G` due per due su ℚ(i) e `s > 0` razionale con `D ≤ s²`, quattro termini
espliciti ricostruiscono `G` e costano al più `F + 2s`
(`Universe.CertificateCut.certificate`). Sono le due colonne di `G` con peso
`1/Δ` e i due vettori di base con peso `s/Δ`, dove `Δ = D + sF + s²` e
`y = x N` con `N = s G + det G · conj(cof G)`. Un razionale sta sopra il taglio
esattamente quando un certificato costa meno (`Universe.CertificateCut.cut`).

Nessuna radice reale, nessuna decomposizione numerica.
"""

from fractions import Fraction

from universe.ring import ONE_G, ZERO_G, g
from universe.visibility_bounds import Matrix, Row, Term
from universe.visibility_optimum import det, det_norm, frobenius
from universe.visibility_rational_cut import square_between


def _rat(x: int | Fraction) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(x)


def above(m: Matrix, q: int | Fraction) -> bool:
    """Taglio superiore stretto: `F + 2√D < q`, senza radici."""
    q = _rat(q)
    f = frobenius(m)
    return f < q and 4 * det_norm(m) < (q - f) ** 2


def scale(m: Matrix, s: int | Fraction) -> Fraction:
    """`Δ = D + sF + s²`."""
    s = _rat(s)
    return det_norm(m) + s * frobenius(m) + s * s


def numer(m: Matrix, s: int | Fraction) -> Matrix:
    """`N = s G + det G · conj(cof G)`."""
    s = _rat(s)
    z = det(m)
    (a, b), (c, d) = m
    cof = ((d, -c), (-b, a))
    return tuple(
        tuple(g(s) * m[i][j] + z * cof[i][j].conj() for j in range(2)) for i in range(2)
    )


def terms(m: Matrix, s: int | Fraction) -> tuple[Term, ...]:
    """I quattro termini di `Universe.CertificateCut.terms`, per `s > 0`."""
    s = _rat(s)
    if s <= 0:
        raise ValueError("expected a positive rational")
    n = numer(m, s)
    weight = 1 / scale(m, s)

    def image(x: Row) -> Row:
        return tuple(x[0] * n[0][j] + x[1] * n[1][j] for j in range(2))

    columns = tuple((m[0][k].conj(), m[1][k].conj()) for k in range(2))
    basis = ((ONE_G, ZERO_G), (ZERO_G, ONE_G))
    return (
        *(Term(x, image(x), weight) for x in columns),
        *(Term(x, image(x), s * weight) for x in basis),
    )


def cost(ts: tuple[Term, ...]) -> Fraction:
    """Il prodotto `A B` dei due costi."""
    a = sum((t.d * sum(z.re**2 + z.im**2 for z in t.x) for t in ts), Fraction())
    b = sum((t.d * sum(z.re**2 + z.im**2 for z in t.y) for t in ts), Fraction())
    return a * b


def threshold_certificate(m: Matrix, q: int | Fraction) -> tuple[Term, ...] | None:
    """Termini di costo minore di `q`, o `None` se e solo se `q` non sta sopra."""
    q = _rat(q)
    if not above(m, q):
        return None
    f = frobenius(m)
    s = square_between(det_norm(m), ((q - f) / 2) ** 2)
    ts = terms(m, s)
    if not cost(ts) <= f + 2 * s < q:
        raise ArithmeticError("certificate above the threshold")
    return ts
