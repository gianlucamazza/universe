"""Ricerca di porte e fattori per piccoli registri, con verifica esatta separata."""

from fractions import Fraction as Q

from universe.local_recovery import Vector
from universe.ring import ONE_G, ZERO_G, Gauss, g, norm_sq
from universe.visibility_bounds import (
    Certificate,
    Matrix,
    Term,
    _problem,
    adjoint,
    identity,
    multiply,
)


def phase(t: Q) -> Gauss:
    """Parametrizzazione razionale della circonferenza unitaria."""
    if type(t) not in (int, Q):
        raise ValueError("parametro non razionale")
    t = Q(t)
    return g((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def beat_threshold(q: Q) -> Matrix | None:
    """Solo per i rami di VisibilityCut, accesso al bit basso. Soglia su V²."""
    if type(q) not in (int, Q):
        raise ValueError("soglia non razionale")
    r = Q(9, 2) * (q - Q(1, 2))
    if r >= 0 and r * r >= 2:
        return None
    t = Q(1, 3) if r <= 1 else r - 1
    return ((phase(t), ZERO_G), (ZERO_G, ONE_G))


def _inverse(a: Matrix) -> Matrix | None:
    n = len(a)
    rows = [list(x + y) for x, y in zip(a, identity(n), strict=True)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if not rows[i][j].is_zero()), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        z = rows[j][j]
        d = Q(norm_sq(z))
        inv = g(z.re / d, -z.im / d)
        rows[j] = [inv * x for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and not row[j].is_zero():
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j], strict=True)]
    return tuple(tuple(row[n:]) for row in rows)


def _add(a: Matrix, b: Matrix, scale: Gauss = ONE_G) -> Matrix:
    return tuple(
        tuple(x + scale * y for x, y in zip(r, s, strict=True))
        for r, s in zip(a, b, strict=True)
    )


def _scale(a: Matrix, c: Gauss) -> Matrix:
    return tuple(tuple(c * x for x in row) for row in a)


def _polar(a: Matrix, bits: int) -> Matrix:
    # Arrotondare solo la proposta. n+1 traslazioni distinte bastano
    # per trovare un punto di partenza invertibile (polinomio di grado n).
    grid = 1 << bits
    n = len(a)
    for k in range(n + 1):
        z = _add(a, identity(n), g(Q(k, grid)))
        inverse = _inverse(z)
        if inverse is not None:
            break
    for _ in range(2 * bits + 8):
        if inverse is None:
            break
        step = _add(z, adjoint(inverse))
        new = tuple(
            tuple(
                g(Q(round(x.re * grid), 2 * grid), Q(round(x.im * grid), 2 * grid))
                for x in row
            )
            for row in step
        )
        if new == z:
            break
        z = new
        inverse = _inverse(z)
    return z


def _unitary(z: Matrix) -> Matrix:
    # Se Z+αI è quasi singolare, Cayley amplifica l'errore.
    # Tra più fasi scegliamo la minore norma di Frobenius dell'inversa.
    eye = identity(len(z))
    phases = [ONE_G, -ONE_G, g(0, 1), g(0, -1)]
    phases.extend(phase(Q(k)) for k in range(2, len(z)))
    candidates = []
    for alpha in phases:
        inv = _inverse(_add(z, eye, alpha))
        if inv is not None:
            size = sum(norm_sq(x) for row in inv for x in row)
            candidates.append((size, alpha, inv))
    _, alpha, inv = min(candidates, key=lambda item: item[0])
    k = multiply(_add(z, eye, -alpha), inv)
    s = _scale(_add(k, adjoint(k), -ONE_G), g(Q(1, 2)))
    back = _inverse(_add(eye, s, -ONE_G))
    if back is None:
        raise ArithmeticError("Cayley singolare con generatore antihermitiano")
    return _scale(multiply(_add(eye, s), back), alpha)


def _factors(a: Matrix, h: Matrix) -> tuple[Term, ...] | None:
    # Eliminazione LDL† su H. Lo stesso passo sottrae da A la sua
    # colonna k per la riga L[:,k]†, azzerando esattamente quella colonna.
    n = len(a)
    terms = []
    for k in range(n):
        d = h[k][k].re
        if d <= 0:
            return None
        inv = g(Q(1) / d)
        x = tuple(row[k] * inv for row in a)
        y = tuple(row[k] * inv for row in h)
        terms.append(Term(x, y, d))

        def remove(m: Matrix, index: int, column: tuple[Gauss, ...]) -> Matrix:
            return tuple(
                tuple(
                    value - row[index] * z.conj()
                    for value, z in zip(row, column, strict=True)
                )
                for row in m
            )

        a, h = remove(a, k, y), remove(h, k, y)
    return tuple(terms)


def search(u: Vector, v: Vector, access: int, *, bits: int = 36) -> Certificate:
    """Propone un intervallo per V². La precisione ottenuta è verify(...).gap."""
    if type(bits) is not int or bits < 2:
        raise ValueError("servono almeno due bit di precisione")
    table = _problem(u, v, access)
    eye = identity(len(table))
    if all(x.is_zero() for row in table for x in row):
        return Certificate(eye, ())
    a = tuple(tuple(x.conj() for x in row) for row in table)
    gate = _unitary(_polar(a, bits))
    raw = multiply(adjoint(gate), a)
    h = _scale(_add(raw, adjoint(raw)), g(Q(1, 2)))
    terms = _factors(a, h)
    # Una traslazione positiva stabilizza i casi di rango incompleto.
    # H è la parte hermitiana di U†A, quindi ha norma al più uno.
    for shift in range(bits, -2, -4):
        if terms is not None:
            break
        terms = _factors(a, _add(h, eye, g(Q(2) ** (-shift))))
    if terms is None:
        terms = tuple(
            Term(tuple(col), e, Q(1))
            for col, e in zip(zip(*a, strict=True), eye, strict=True)
        )
    result = Certificate(gate, terms)
    result.verify(u, v, access)
    return result
