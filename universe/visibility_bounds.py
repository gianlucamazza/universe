"""Certificati razionali per la visibilità locale di due rami puri."""

from dataclasses import dataclass
from fractions import Fraction

from universe.local_recovery import Vector, check_branches, gram, submasks
from universe.rational_recovery import _dot, _exact
from universe.ring import ONE_G, ZERO_G, Gauss, g, norm_sq

Row = tuple[Gauss, ...]
Matrix = tuple[Row, ...]


def adjoint(a: Matrix) -> Matrix:
    return tuple(tuple(z.conj() for z in col) for col in zip(*a, strict=True))


def multiply(a: Matrix, b: Matrix) -> Matrix:
    cols = adjoint(b)
    return tuple(tuple(_dot(col, row) for col in cols) for row in a)


def identity(n: int) -> Matrix:
    return tuple(tuple(ONE_G if i == j else ZERO_G for j in range(n)) for i in range(n))


def _validate(v: Vector, n: int) -> None:
    if len(v) != n or any(not isinstance(z, Gauss) for z in v):
        raise ValueError("dimensione o ampiezze incompatibili")
    _exact(v)


def _problem(u: Vector, v: Vector, access: int) -> Matrix:
    check_branches(u, v, access)
    for branch in (u, v):
        _exact(branch)
        if _dot(branch, branch) != ONE_G:
            raise ValueError("servono rami normalizzati")
    words = sorted(submasks(access))
    table = gram(u, v, access)
    return tuple(tuple(table[i, j] for j in words) for i in words)


@dataclass(frozen=True)
class Term:
    x: Row
    y: Row
    d: Fraction


@dataclass(frozen=True)
class Bounds:
    """Estremi inclusivi per V². Il limite inferiore è raggiunto dalla porta."""

    gain: Gauss
    lower: Fraction
    upper: Fraction

    @property
    def gap(self) -> Fraction:
        return self.upper - self.lower


@dataclass(frozen=True)
class Certificate:
    """Base accessibile ordinata per indici crescenti, anche per maschere sparse."""

    gate: Matrix
    terms: tuple[Term, ...]

    def verify(self, u: Vector, v: Vector, access: int) -> Bounds:
        bound = self.verify_matrix(_problem(u, v, access))
        upper = min(Fraction(1), bound.upper)
        if upper < bound.lower:
            raise ArithmeticError("limiti incoerenti")
        return Bounds(bound.gain, bound.lower, upper)

    def verify_matrix(self, table: Matrix) -> Bounds:
        """Check the generic factor certificate without the physical cap V²≤1.

        An arbitrary cross matrix need not originate in normalized branches.
        """
        n = len(table)
        if n == 0:
            raise ValueError("matrice vuota")
        for row in table:
            _validate(row, n)
        if len(self.gate) != n:
            raise ValueError("dimensione della porta errata")
        for row in self.gate:
            _validate(row, n)
        if multiply(adjoint(self.gate), self.gate) != identity(n):
            raise ValueError("porta non unitaria")
        cost_x, cost_y = Fraction(), Fraction()
        rebuilt = [[ZERO_G] * n for _ in range(n)]
        for term in self.terms:
            x, y, d = term.x, term.y, term.d
            _validate(x, n)
            _validate(y, n)
            if type(d) not in (int, Fraction) or d <= 0:
                raise ValueError("peso non positivo o inesatto")
            cost_x += d * _dot(x, x).re
            cost_y += d * _dot(y, y).re
            for i, a in enumerate(x):
                for j, b in enumerate(y):
                    rebuilt[i][j] += g(d) * a.conj() * b
        if tuple(map(tuple, rebuilt)) != table:
            raise ValueError("fattorizzazione diversa dalla matrice dei rami")
        gain = sum(
            (self.gate[i][j] * table[i][j] for i in range(n) for j in range(n)),
            ZERO_G,
        )
        lower = norm_sq(gain)
        upper = cost_x * cost_y
        if upper < lower:
            raise ArithmeticError("limiti incoerenti")
        return Bounds(gain, lower, upper)


def direct(u: Vector, v: Vector, access: int, gate: Matrix) -> Certificate:
    """Fattorizzazione di riferimento, una coppia per ogni parola nascosta."""
    check_branches(u, v, access)
    words = sorted(submasks(access))
    terms = tuple(
        Term(
            tuple(u[i | b] for i in words), tuple(v[i | b] for i in words), Fraction(1)
        )
        for b in submasks((len(v) - 1) ^ access)
    )
    return Certificate(gate, terms)
