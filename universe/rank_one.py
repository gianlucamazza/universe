"""Matrici incrociate di rango uno su ℚ(i), in ogni dimensione.

Per `G[i][j] = conj(x[i]) · y[j]` ogni porta unitaria ha guadagno al più
`t = |x|² |y|²` (`Universe.RankOne.upper`). Una porta su ℚ(i) è massima solo
con guadagno `t` (`Universe.RankOne.value_eq`), quindi un massimo esiste se e
solo se `t` è somma di due quadrati razionali (`Universe.RankOne.maximum_iff`).
Con almeno due parole ogni razionale sotto `t` è superato da una porta su ℚ(i)
(`Universe.RankOne.beat`, `Universe.RankOne.cut`): `t` è l'estremo superiore
anche quando non è raggiunto.

Le porte sono riflessioni complesse esplicite. Nessuna radice reale.
"""

from fractions import Fraction

from universe.four_squares import amplitudes
from universe.ring import ONE_G, ZERO_G, Gauss, g, norm_sq
from universe.visibility_bounds import Matrix, Row
from universe.visibility_optimum import two_squares
from universe.visibility_rational_cut import threshold_gate as _plane_gate


def _rat(x: int | Fraction) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(x)


def _vector(v: Row) -> Row:
    if not isinstance(v, tuple) or not v:
        raise ValueError("expected a nonempty tuple of Gaussian rationals")
    for z in v:
        if (
            not isinstance(z, Gauss)
            or type(z.re) is not Fraction
            or type(z.im) is not Fraction
        ):
            raise ValueError("expected exact Gaussian rationals")
    return v


def _square(m: Matrix) -> int:
    if not isinstance(m, tuple) or not m:
        raise ValueError("expected a nonempty square matrix")
    n = len(m)
    for row in m:
        if len(_vector(row)) != n:
            raise ValueError("expected a square matrix")
    return n


def _dot(x: Row, y: Row) -> Gauss:
    """`⟨x, y⟩ = Σ conj(xᵢ) yᵢ`."""
    return sum((a.conj() * b for a, b in zip(x, y, strict=True)), ZERO_G)


def _norm(x: Row) -> Fraction:
    return sum((norm_sq(z) for z in x), Fraction(0))


def _inv(z: Gauss) -> Gauss:
    n = norm_sq(z)
    return g(z.re / n, -z.im / n)


def identity(n: int) -> Matrix:
    return tuple(tuple(ONE_G if i == j else ZERO_G for j in range(n)) for i in range(n))


def apply(w: Matrix, v: Row) -> Row:
    """`W v`."""
    return tuple(sum((a * b for a, b in zip(row, v, strict=True)), ZERO_G) for row in w)


def multiply(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return tuple(
        tuple(sum((a[i][k] * b[k][j] for k in range(n)), ZERO_G) for j in range(n))
        for i in range(n)
    )


def is_unitary(w: Matrix) -> bool:
    """Colonne ortonormali, esattamente."""
    n = _square(w)
    cols = tuple(tuple(w[i][j] for i in range(n)) for j in range(n))
    return all(
        _dot(cols[i], cols[j]) == (ONE_G if i == j else ZERO_G)
        for i in range(n)
        for j in range(n)
    )


def outer(x: Row, y: Row) -> Matrix:
    """`G[i][j] = conj(x[i]) · y[j]`, come `Universe.RankOne.outer`."""
    if len(_vector(x)) != len(_vector(y)):
        raise ValueError("expected vectors of the same length")
    return tuple(tuple(a.conj() * b for b in y) for a in x)


def factor(m: Matrix) -> tuple[Row, Row]:
    """`(x, y)` con `m = outer(x, y)`; `ValueError` se il rango supera uno.

    La matrice nulla è `outer(0, 0)`. Altrimenti `y` è la prima riga non nulla
    e `x` vale uno su quella riga.
    """
    n = _square(m)
    pivot = next(
        ((i, j) for i in range(n) for j in range(n) if not m[i][j].is_zero()), None
    )
    if pivot is None:
        return (ZERO_G,) * n, (ZERO_G,) * n
    i0, j0 = pivot
    p = m[i0][j0]
    for i in range(n):
        for j in range(n):
            if m[i][j] * p != m[i][j0] * m[i0][j]:
                raise ValueError("expected a matrix of rank at most one")
    scale = _inv(p)
    x = tuple((m[i][j0] * scale).conj() for i in range(n))
    y = m[i0]
    if outer(x, y) != m:
        raise ArithmeticError("rank-one factorization failed")
    return x, y


def value(m: Matrix) -> Fraction:
    """`t = |x|² |y|²`, come `Universe.RankOne.value`; non dipende da `(x, y)`."""
    x, y = factor(m)
    return _norm(x) * _norm(y)


def gain(w: Matrix, m: Matrix) -> Gauss:
    """`Σ W[i][j] G[i][j]`, cioè `⟨x, W y⟩` per `G = outer(x, y)`."""
    n = _square(m)
    if _square(w) != n:
        raise ValueError("expected matrices of the same size")
    return sum((w[i][j] * m[i][j] for i in range(n) for j in range(n)), ZERO_G)


def exchange(a: Row, b: Row) -> Matrix:
    """Una unitaria su ℚ(i) con `U a = b`, per `|a|² = |b|²`: una riflessione complessa.

    `U = 1 − w w† / ⟨w, a⟩` con `w = a − b`; `⟨w, a⟩` si annulla solo se `a = b`.
    """
    n = len(_vector(a))
    if len(_vector(b)) != n or _norm(a) != _norm(b):
        raise ValueError("expected two vectors of the same length and norm")
    if a == b:
        return identity(n)
    w = tuple(p - q for p, q in zip(a, b, strict=True))
    k = _inv(_dot(w, a))
    u = tuple(
        tuple((ONE_G if i == j else ZERO_G) - w[i] * w[j].conj() * k for j in range(n))
        for i in range(n)
    )
    if not is_unitary(u) or apply(u, a) != b:
        raise ArithmeticError("reflection failed")
    return u


def maximum_gate(m: Matrix) -> Matrix | None:
    """Una porta unitaria su ℚ(i) di guadagno `t`, o `None` se nessuna è massima.

    `None` esattamente quando `t` non è somma di due quadrati razionali
    (`Universe.RankOne.maximum_iff`); allora ogni porta è migliorata da
    un'altra (`Universe.RankOne.no_maximum`). La ricerca dei due quadrati è
    esaustiva.
    """
    n = _square(m)
    x, y = factor(m)
    t = _norm(x) * _norm(y)
    c = two_squares(t)
    if c is None:
        return None
    if t == 0:
        return identity(n)
    # W y = (c / |x|²) x, quindi ⟨x, W y⟩ = c.
    scale = c * g(1 / _norm(x))
    w = exchange(y, tuple(scale * z for z in x))
    if not is_unitary(w) or norm_sq(gain(w, m)) != t:
        raise ArithmeticError("maximum gate failed")
    return w


def _pad(u: Row, n: int) -> Row:
    return (*u, *(ZERO_G,) * (n - 2))


def threshold_gate(m: Matrix, q: int | Fraction) -> Matrix | None:
    """Una porta unitaria su ℚ(i) di guadagno maggiore di `q`, o `None`.

    Con almeno due parole `None` esattamente quando `q ≥ t`
    (`Universe.RankOne.cut`). Come nella prova: `|x|²` e `|y|²` sono somme di
    quattro quadrati, quindi `x` e `y` si portano nelle prime due coordinate, e
    lì si usa la porta del taglio a due parole. Con una sola parola il guadagno
    è `t` per ogni porta.
    """
    q = _rat(q)
    n = _square(m)
    x, y = factor(m)
    t = _norm(x) * _norm(y)
    if not q < t:
        return None
    if n == 1:
        return identity(1)
    u, v = amplitudes(_norm(x)), amplitudes(_norm(y))
    plane = _plane_gate(outer(u, v), q)
    if plane is None:
        raise ArithmeticError("two-word threshold gate missing")
    z = apply(plane, v)
    w = multiply(exchange(_pad(u, n), x), exchange(y, _pad(z, n)))
    if not is_unitary(w) or not q < norm_sq(gain(w, m)):
        raise ArithmeticError("threshold gate failed")
    return w
