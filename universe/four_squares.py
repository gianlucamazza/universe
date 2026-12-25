"""Quattro quadrati: la discesa di `Universe.FourSquares.lagrange`, eseguita.

Ogni naturale è somma di quattro quadrati interi. La funzione segue la prova
Lean passo per passo: un divisore proprio riduce ai fattori con l'identità di
Eulero (`Universe.StateRealization.euler`); un dispari senza divisori propri ha
un multiplo `x² + y² + 1`, e da lì si scende con i residui bilanciati
(`Universe.FourSquares.descend`). I razionali non negativi seguono da
`Universe.StateRealization.clear`.

La divisione per tentativi costa la radice del numero e la ricerca del
multiplo piccolo è lineare nel più grande fattore primo: è un testimone esatto,
non un algoritmo efficiente.
"""

from fractions import Fraction
from math import isqrt

from universe.ring import Gauss, g

Four = tuple[int, int, int, int]


def _natural(n: int) -> int:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an exact integer")
    if n < 0:
        raise ValueError("expected a natural number")
    return n


def euler(p: Four, q: Four) -> Four:
    """Le quattro radici del prodotto, come in `Universe.StateRealization.euler`."""
    a, b, c, d = p
    e, f, k, h = q
    return (
        a * e - b * f - c * k - d * h,
        a * f + b * e + c * h - d * k,
        a * k - b * h + c * e + d * f,
        a * h + b * k - c * f + d * e,
    )


def proper_divisor(n: int) -> int | None:
    """Il più piccolo divisore `g` con `1 < g < n`, se esiste."""
    n = _natural(n)
    for k in range(2, isqrt(n) + 1):
        if n % k == 0:
            return k
    return None


def small_multiple(n: int) -> tuple[int, int, int]:
    """`(x, y, m)` con `x² + y² + 1 = m n` e `0 < m < n`.

    Vale per `n` dispari, maggiore di uno e senza divisori propri: i quadrati
    di `0, …, (n−1)/2` sono distinti modulo `n`, e così i valori `−1 − y²`.
    """
    n = _natural(n)
    if n < 3 or n % 2 == 0 or proper_divisor(n) is not None:
        raise ValueError("expected an odd number without proper divisors")
    half = (n - 1) // 2
    squares = {x * x % n: x for x in range(half + 1)}
    for y in range(half + 1):
        x = squares.get((-1 - y * y) % n)
        if x is not None:
            m = (x * x + y * y + 1) // n
            if not 0 < m < n or x * x + y * y + 1 != m * n:
                raise ArithmeticError("small multiple failed")
            return x, y, m
    raise ArithmeticError("pigeonhole failed")


def _balanced(a: int, m: int) -> tuple[int, int]:
    r = a % m
    if 2 * r > m:
        r -= m
    return r, (a - r) // m


def descend(four: Four, m: int, n: int) -> tuple[Four, int]:
    """Un passo: da quattro quadrati di `m n` a quattro quadrati di `r n`, `r < m`.

    Richiede `1 < m` e che `m` non divida `n`.
    """
    if sum(x * x for x in four) != m * n or m <= 1:
        raise ValueError("expected four squares of m*n with m > 1")
    (a, al), (b, be), (c, ga), (d, de) = (_balanced(x, m) for x in four)
    total = a * a + b * b + c * c + d * d
    r, rest = divmod(total, m)
    if rest or not 0 < r < m:
        raise ValueError("m divides n")
    out = (
        r + a * al + b * be + c * ga + d * de,
        a * be - b * al + c * de - d * ga,
        a * ga - b * de - c * al + d * be,
        a * de + b * ga - c * be - d * al,
    )
    if sum(x * x for x in out) != r * n:
        raise ArithmeticError("descent step failed")
    return out, r


def four_squares(n: int) -> Four:
    """Quattro interi i cui quadrati sommano a `n`."""
    n = _natural(n)
    if n <= 2:
        return ((0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0))[n]
    k = proper_divisor(n)
    if k is not None:
        result = euler(four_squares(k), four_squares(n // k))
    else:
        x, y, m = small_multiple(n)
        result = (x, y, 1, 0)
        while m > 1:
            result, m = descend(result, m, n)
    if sum(x * x for x in result) != n:
        raise ArithmeticError("four-square decomposition failed")
    return result


def rational_four_squares(
    p: int | Fraction,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Quattro razionali i cui quadrati sommano a `p ≥ 0`."""
    if isinstance(p, bool) or not isinstance(p, (int, Fraction)):
        raise TypeError("expected an exact rational")
    p = Fraction(p)
    if p < 0:
        raise ValueError("a negative rational is not a sum of squares")
    a, b, c, d = four_squares(p.numerator * p.denominator)
    q = p.denominator
    return Fraction(a, q), Fraction(b, q), Fraction(c, q), Fraction(d, q)


def amplitudes(p: int | Fraction) -> tuple[Gauss, Gauss]:
    """Due ampiezze di ℚ(i) di massa totale `p`: la parola e il bit ancillare."""
    a, b, c, d = rational_four_squares(p)
    return g(a, b), g(c, d)
