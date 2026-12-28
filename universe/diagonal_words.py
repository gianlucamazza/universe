"""Matrici incrociate diagonali, con un numero qualsiasi di parole.

Per `G = diag g` l'estremo superiore dei guadagni è `(Σ |gᵢ|)²`. È descritto
da due tagli razionali senza radici: sotto con razionali `rᵢ ≥ 0`,
`rᵢ² ≤ |gᵢ|²`, sopra con razionali `sᵢ ≥ 0`, `|gᵢ|² ≤ sᵢ²`. Sotto il taglio
una porta diagonale su ℚ(i) supera la soglia (`Universe.DiagonalWords.beat`),
sopra una fattorizzazione razionale costa meno
(`Universe.DiagonalWords.certificate`) e fra i due non resta nessun intervallo
(`Universe.DiagonalWords.no_gap`). Un massimo esiste esattamente quando
`|gᵢ|² = t ρᵢ²` con razionali `ρᵢ ≥ 0` di somma uno
(`Universe.DiagonalWords.criterion`, `Universe.DiagonalWords.maximum_iff`).

Qui gli `rᵢ` e gli `sᵢ` sono le radici intere per difetto e per eccesso a un
denominatore dato. Nessuna radice reale, nessun numero in virgola mobile.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from universe.ring import ONE_G, ZERO_G, Gauss, g, norm_sq
from universe.visibility_bounds import Matrix, Row, Term
from universe.visibility_optimum import rational_sqrt
from universe.visibility_rational_cut import sphere_support

# Raddoppi del denominatore prima di dichiarare la soglia indecisa.
ROUNDS = 4096


def _rat(x: int | Fraction) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(x)


def _entries(entries: Row) -> Row:
    if not isinstance(entries, tuple):
        raise TypeError("expected a tuple of Gaussian rationals")
    for z in entries:
        if not isinstance(z, Gauss) or any(
            isinstance(x, bool) or not isinstance(x, (int, Fraction))
            for x in (z.re, z.im)
        ):
            raise TypeError("expected exact Gaussian rationals")
    return entries


def _denominator(n: int) -> int:
    if isinstance(n, bool) or not isinstance(n, int) or n <= 0:
        raise ValueError("expected a positive integer denominator")
    return n


def diag(entries: Row) -> Matrix:
    """La matrice diagonale di `Universe.DiagonalWords.diag`."""
    entries = _entries(entries)
    n = len(entries)
    return tuple(
        tuple(entries[i] if i == j else ZERO_G for j in range(n)) for i in range(n)
    )


def diagonal(m: Matrix) -> Row:
    """Le entrate diagonali di una matrice quadrata diagonale; errore altrimenti."""
    if not isinstance(m, tuple) or any(not isinstance(row, tuple) for row in m):
        raise TypeError("expected a tuple of rows")
    n = len(m)
    if any(len(row) != n for row in m):
        raise ValueError("expected a square matrix")
    for row in m:
        _entries(row)
    if any(not m[i][j].is_zero() for i in range(n) for j in range(n) if i != j):
        raise ValueError("expected a diagonal matrix")
    return tuple(m[i][i] for i in range(n))


def lower(entries: Row, n: int) -> tuple[Fraction, ...]:
    """Razionali `rᵢ ≥ 0` di denominatore `n` con `rᵢ² ≤ |gᵢ|² < (rᵢ + 1/n)²`."""
    n = _denominator(n)
    return tuple(
        Fraction(isqrt((norm_sq(z) * n * n).__floor__()), n) for z in _entries(entries)
    )


def upper(entries: Row, n: int) -> tuple[Fraction, ...]:
    """Razionali `sᵢ ≥ 0` di denominatore `n` con `(sᵢ − 1/n)² < |gᵢ|² ≤ sᵢ²`."""
    return tuple(
        r if r * r == norm_sq(z) else r + Fraction(1, n)
        for r, z in zip(lower(entries, n), entries, strict=True)
    )


def bracket(entries: Row, n: int) -> tuple[Fraction, Fraction]:
    """`(Σ rᵢ)² ≤ (Σ |gᵢ|)² ≤ (Σ sᵢ)²` al denominatore `n`."""
    lo = sum(lower(entries, n), Fraction())
    hi = sum(upper(entries, n), Fraction())
    return lo * lo, hi * hi


def below(entries: Row, q: int | Fraction, n: int) -> bool:
    """Testimone di `Universe.DiagonalWords.Below` al denominatore `n`.

    Vero implica `q < (Σ |gᵢ|)²`. Falso non implica il contrario: può bastare
    un denominatore più grande.
    """
    return _rat(q) < bracket(entries, n)[0]


def above(entries: Row, q: int | Fraction, n: int) -> bool:
    """Testimone di `Universe.DiagonalWords.Above` al denominatore `n`."""
    return bracket(entries, n)[1] < _rat(q)


def phase(z: Gauss, r: int | Fraction) -> Gauss:
    """Una fase razionale `ω` con `Re(ω z) ≥ r`, per `0 ≤ r` e `r² ≤ |z|²`.

    Segue i tre casi di `Universe.DiagonalWords.phase`.
    """
    r = _rat(r)
    if r < 0 or r * r > norm_sq(z):
        raise ValueError("expected 0 <= r and r² <= |z|²")
    if r == 0:
        return g(1 if z.re >= 0 else -1)
    if r * r < norm_sq(z):
        x, y = sphere_support((z.re, -z.im), r)
        return g(x, y)
    return g(z.re / r, -z.im / r)


def gate(entries: Row, r: tuple[Fraction, ...]) -> Matrix:
    """La porta diagonale di fasi che realizza almeno `(Σ rᵢ)²`."""
    entries = _entries(entries)
    if len(r) != len(entries):
        raise ValueError("expected one bound for each word")
    return diag(tuple(phase(z, x) for z, x in zip(entries, r, strict=True)))


def gain(w: Matrix, entries: Row) -> Gauss:
    """`Σᵢ Wᵢᵢ gᵢ`, il segnale di una porta contro `diag g`."""
    entries = _entries(entries)
    if len(w) != len(entries) or any(len(row) != len(entries) for row in w):
        raise ValueError("expected a gate of the same dimension")
    return sum((w[i][i] * z for i, z in enumerate(entries)), ZERO_G)


def terms(entries: Row, weights: tuple[Fraction, ...]) -> tuple[Term, ...]:
    """I termini di `Universe.DiagonalWords.terms`.

    Peso `dᵢ`, `x = eᵢ`, `y = (gᵢ/dᵢ) eᵢ`. Dove `dᵢ = 0` serve `gᵢ = 0` e il
    termine è nullo con peso uno.
    """
    entries = _entries(entries)
    n = len(entries)
    if len(weights) != n:
        raise ValueError("expected one weight for each word")
    result = []
    for i, (z, d) in enumerate(zip(entries, weights, strict=True)):
        d = _rat(d)
        if d < 0 or (d == 0 and not z.is_zero()):
            raise ValueError("expected positive weights on the nonzero entries")
        x = tuple(ONE_G if j == i and d > 0 else ZERO_G for j in range(n))
        scaled = g(z.re / d, z.im / d) if d > 0 else ZERO_G
        y = tuple(scaled if j == i else ZERO_G for j in range(n))
        result.append(Term(x, y, d if d > 0 else Fraction(1)))
    return tuple(result)


def cost(ts: tuple[Term, ...]) -> Fraction:
    """Il prodotto `A B` dei due costi."""
    a = sum((t.d * sum(norm_sq(z) for z in t.x) for t in ts), Fraction())
    b = sum((t.d * sum(norm_sq(z) for z in t.y) for t in ts), Fraction())
    return a * b


@dataclass(frozen=True)
class Maximum:
    """Una porta massima su ℚ(i): valore `t`, pesi `ρᵢ` e la porta diagonale."""

    value: Fraction
    rho: tuple[Fraction, ...]
    gate: Matrix


def maximum(entries: Row) -> Maximum | None:
    """Decide `Universe.DiagonalWords.maximum_iff`.

    Per la matrice nulla ogni porta è massima, con valore zero e pesi nulli.
    Altrimenti serve `|gᵢ|² = t ρᵢ²` con `ρᵢ ≥ 0` razionali di somma uno: i
    rapporti `|gᵢ|²/|gⱼ|²` devono essere quadrati razionali.
    """
    entries = _entries(entries)
    n = len(entries)
    norms = tuple(norm_sq(z) for z in entries)
    pivot = next((i for i, a in enumerate(norms) if a != 0), None)
    if pivot is None:
        return Maximum(Fraction(0), (Fraction(0),) * n, diag((ONE_G,) * n))
    ratios = []
    for a in norms:
        root = rational_sqrt(a / norms[pivot])
        if root is None:
            return None
        ratios.append(root)
    total = sum(ratios, Fraction())
    rho = tuple(x / total for x in ratios)
    t = norms[pivot] / (rho[pivot] * rho[pivot])
    c = g(entries[pivot].re / rho[pivot], entries[pivot].im / rho[pivot])
    phases = tuple(
        ONE_G if p == 0 else g(1 / (t * p)) * c * z.conj()
        for z, p in zip(entries, rho, strict=True)
    )
    if (
        sum(rho, Fraction()) != 1
        or any(a != t * p * p for a, p in zip(norms, rho, strict=True))
        or any(norm_sq(w) != 1 for w in phases)
        or norm_sq(gain(diag(phases), entries)) != t
    ):
        raise ArithmeticError("maximum construction failed")
    return Maximum(t, rho, diag(phases))


def _side(entries: Row, q: Fraction) -> int:
    """`-1` se `q` sta sotto l'estremo, `1` se sta sopra, `0` se lo uguaglia.

    L'uguaglianza è riconosciuta solo quando il massimo esiste. Se l'estremo
    fosse razionale senza massimo la ricerca non terminerebbe: si ferma dopo
    `ROUNDS` raddoppi con un errore.
    """
    best = maximum(entries)
    if best is not None:
        return (q > best.value) - (q < best.value)
    n = 1
    for _ in range(ROUNDS):
        lo, hi = bracket(entries, n)
        if q < lo:
            return -1
        if hi < q:
            return 1
        n *= 2
    raise ArithmeticError("threshold not separated from the supremum")


def _separating(entries: Row, q: Fraction, side: int) -> int:
    n = 1
    while not (below(entries, q, n) if side < 0 else above(entries, q, n)):
        n *= 2
    return n


def threshold_gate(entries: Row, q: int | Fraction) -> Matrix | None:
    """Una porta diagonale unitaria con `V² > q`, o `None` se `q` non sta sotto."""
    entries, q = _entries(entries), _rat(q)
    if _side(entries, q) >= 0:
        return None
    r = lower(entries, _separating(entries, q, -1))
    w = gate(entries, r)
    if not q < norm_sq(gain(w, entries)):
        raise ArithmeticError("gate below the threshold")
    return w


def threshold_certificate(entries: Row, q: int | Fraction) -> tuple[Term, ...] | None:
    """Termini di costo minore di `q`, o `None` se `q` non sta sopra."""
    entries, q = _entries(entries), _rat(q)
    if _side(entries, q) <= 0:
        return None
    ts = terms(entries, upper(entries, _separating(entries, q, 1)))
    if not cost(ts) < q:
        raise ArithmeticError("certificate above the threshold")
    return ts
