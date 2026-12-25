"""Joint states of n copies: fidelity, commuting optimum, correlated copies.

It completes `universe.collective_tightness`. One copy is
``rho_a = [[1, conj a], [a, 1]] / 2`` with ``A = |a|^2``.

* The certificate value ``f`` of `Universe.CollectiveTightness.joint_fidelity`
  is below the fidelity. The fidelity is taken in Alberti's form, the infimum
  of ``Tr(rho_a S) Tr(rho_b S^-1)`` over positive definite ``S``
  (`Universe.CollectiveFidelity.alberti_lower`). On the certificate operator
  the functional is ``f (1 + mu / det S)``
  (`Universe.CollectiveFidelity.alberti_cert`).
* Real coherences: the joint optimum for every n is reached by X on each
  copy and a rule on the words
  (`Universe.CollectiveCommuting.commuting_optimum`), a majority vote for
  antipodal states (`Universe.CollectiveCommuting.majority_optimum`).
* Correlated copies: a finite mixture of vector pairs ``(w, x, y)`` gives the
  states ``rho = sum w |x><x|``, ``sigma = sum w |y><y|`` and the bound
  ``(P/S - Q/T)^2 <= 1 - |sum w <x, y>|^2 / (S T)`` for every effect
  (`Universe.CollectiveCorrelated.correlated_fidelity`).

Everything is exact arithmetic over Gaussian rationals.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from itertools import product

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe import collective_tightness as ct
from universe import effects_dimension as ed
from universe.ring import Gauss, norm_sq

Matrix = cm.Matrix
Vector = cm.Vector
Word = tuple[bool, ...]
Rule = Callable[[Word], Fraction]
Term = tuple[Fraction, Vector, Vector]

_ZERO = Gauss()
_ONE = Gauss(Fraction(1))


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _count(n: int) -> None:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer number of copies")
    if n < 0:
        raise ValueError("the number of copies is not negative")


# Alberti's functional on one copy.


def hermitian(p: Fraction, q: Fraction, s: Gauss) -> Matrix:
    """[[p, conj s], [s, q]]."""
    p, q = _rational(p), _rational(q)
    (s,) = ed.vector((s,))
    return ((Gauss(p), s.conj()), (s, Gauss(q)))


def determinant(matrix: Matrix) -> Fraction:
    """det of a Hermitian 2 x 2 matrix."""
    matrix = ed.matrix(matrix)
    if len(matrix) != 2 or not cm.is_hermitian(matrix):
        raise ValueError("expected a Hermitian 2 x 2 matrix")
    return (matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]).re


def adjugate(matrix: Matrix) -> Matrix:
    """adj(S), with S adj(S) = det(S) I."""
    determinant(matrix)
    return ((matrix[1][1], -matrix[0][1]), (-matrix[1][0], matrix[0][0]))


def is_definite(matrix: Matrix) -> bool:
    """Positive definite, for a Hermitian 2 x 2 matrix."""
    return matrix[0][0].re > 0 and determinant(matrix) > 0


def alberti(a: Gauss, b: Gauss, s: Matrix) -> Fraction:
    """Tr(rho_a S) Tr(rho_b S^-1) for a positive definite S, never below F."""
    if not is_definite(s):
        raise ValueError("expected a positive definite matrix")
    left = cm.trace_product(cm.qubit(a), s)
    right = cm.trace_product(cm.qubit(b), adjugate(s))
    return left * right / determinant(s)


def certificate_alberti(a: Gauss, b: Gauss, lam: Fraction) -> tuple[Fraction, Fraction]:
    """(Tr(rho_a S), Tr(rho_b adj S) - det S) on S = rho_b + lam adj(rho_a).

    Lean proves that the pair is (f, mu) without hypotheses.
    """
    s = ct.certificate(a, b, lam)
    left = cm.trace_product(cm.qubit(a), s)
    right = cm.trace_product(cm.qubit(b), adjugate(s))
    return left, right - determinant(s)


def cut_value(a: Gauss, b: Gauss, r: Fraction) -> Fraction:
    """(1 + Re(conj a b) + r) / 2: the fidelity when r is the root of (1 - A)(1 - B)."""
    return (1 + ct.overlap(a, b) + _rational(r)) / 2


def cut_multiplier(a: Gauss, b: Gauss, r: Fraction) -> Fraction:
    """lam = r / (1 - A): the multiplier whose certificate value is `cut_value`."""
    r = _rational(r)
    (a,) = ed.vector((a,))
    if norm_sq(a) >= 1 or r < 0:
        raise ValueError("need a mixed state a and a non-negative cut")
    return r / (1 - norm_sq(a))


def root_cuts(a: Gauss, b: Gauss, denominator: int) -> tuple[Fraction, Fraction]:
    """Rational cuts lower <= sqrt((1 - A)(1 - B)) <= upper, as p / denominator."""
    a, b = ed.vector((a, b))
    radicand = (1 - norm_sq(a)) * (1 - norm_sq(b))
    lower = ct.root_floor(radicand, denominator)
    upper = lower if lower * lower == radicand else lower + Fraction(1, denominator)
    return lower, upper


# Real coherences: X on each copy and a rule on the words.

_PLUS: Matrix = tuple(tuple(Gauss(Fraction(1, 2)) for _ in range(2)) for _ in range(2))
_MINUS: Matrix = tuple(
    tuple(Gauss(Fraction(1 if i == j else -1, 2)) for j in range(2)) for i in range(2)
)


def words(n: int) -> list[Word]:
    """The X outcomes of n copies; True is +1."""
    _count(n)
    return list(product((False, True), repeat=n))


def word_probability(t: Fraction, word: Word) -> Fraction:
    """The law of the X outcomes for the real coherence t."""
    t = _rational(t)
    result = Fraction(1)
    for bit in word:
        result *= (1 + t) / 2 if bit else (1 - t) / 2
    return result


def x_diagonal(rule: Rule, n: int) -> Matrix:
    """sum over words of rule(word) times the X product projector on the word."""
    total = cm.smul(Fraction(0), cm.identity(2**n))
    for word in words(n):
        weight = _rational(rule(word))
        if weight == 0:
            continue
        element: Matrix = ((_ONE,),)
        for bit in word:
            element = cm.kron(element, _PLUS if bit else _MINUS)
        total = cm.add(total, cm.smul(weight, element))
    return total


def rule_gain(s: Fraction, t: Fraction, rule: Rule, n: int) -> Fraction:
    """1 - W of X on each copy followed by the rule, as a sum over the words."""
    return sum(
        (
            (word_probability(s, word) - word_probability(t, word))
            * _rational(rule(word))
            for word in words(n)
        ),
        Fraction(0),
    )


def likelihood_rule(s: Fraction, t: Fraction) -> Rule:
    """Accept the words that are likelier under s than under t."""
    return lambda word: Fraction(word_probability(s, word) > word_probability(t, word))


def majority_rule(word: Word) -> Fraction:
    """Accept when the +1 outcomes are strictly more than the others."""
    return Fraction(2 * sum(word) > len(word))


# Correlated copies.


def _terms(terms: Sequence[Term]) -> list[Term]:
    checked = [(_rational(w), ed.vector(x), ed.vector(y)) for w, x, y in terms]
    if not checked:
        raise ValueError("expected at least one term")
    size = len(checked[0][1])
    if any(w < 0 or len(x) != size or len(y) != size for w, x, y in checked):
        raise ValueError("need non-negative weights and vectors of one dimension")
    return checked


def _outer(weight: Fraction, left: Vector, right: Vector) -> Matrix:
    return tuple(tuple(cm.scale(weight, x * y.conj()) for y in right) for x in left)


def ensemble_states(terms: Sequence[Term]) -> tuple[Matrix, Matrix]:
    """rho = sum w |x><x| and sigma = sum w |y><y|, not normalized."""
    checked = _terms(terms)
    size = len(checked[0][1])
    rho = sigma = cm.smul(Fraction(0), cm.identity(size))
    for w, x, y in checked:
        rho = cm.add(rho, _outer(w, x, x))
        sigma = cm.add(sigma, _outer(w, y, y))
    return rho, sigma


def ensemble_overlap(terms: Sequence[Term]) -> Gauss:
    """g = sum w <x, y>: the trace of the off-diagonal block."""
    total = _ZERO
    for w, x, y in _terms(terms):
        total += cm.scale(w, cm.dot(x, y))
    return total


def coupling_block(terms: Sequence[Term]) -> Matrix:
    """The block [[rho, C], [C*, sigma]] = sum w |x + y><x + y|, a positive matrix."""
    checked = _terms(terms)
    size = len(checked[0][1])
    total = cm.smul(Fraction(0), cm.identity(2 * size))
    for w, x, y in checked:
        total = cm.add(total, _outer(w, x + y, x + y))
    return total


def trace(matrix: Matrix) -> Fraction:
    return sum((matrix[i][i].re for i in range(len(matrix))), Fraction(0))


def correlated_bound(terms: Sequence[Term]) -> Fraction:
    """Upper bound on (1 - W)^2 for the normalized states: 1 - |g|^2 / (S T)."""
    rho, sigma = ensemble_states(terms)
    s, t = trace(rho), trace(sigma)
    if s <= 0 or t <= 0:
        raise ValueError("both states need a positive trace")
    return 1 - norm_sq(ensemble_overlap(terms)) / (s * t)


def pure_bound(x: Vector, y: Vector) -> Fraction:
    """Upper bound on (1 - W)^2 for two pure joint states.

    It is 1 - |<x, y>|^2 / (|x|^2 |y|^2).
    """
    return correlated_bound([(Fraction(1), x, y)])


def tensor_terms(left: Sequence[Term], right: Sequence[Term]) -> list[Term]:
    """The product of two mixtures: weights multiply and vectors are tensored."""
    return [
        (w * v, cc.tensor([x, p]), cc.tensor([y, q]))
        for w, x, y in _terms(left)
        for v, p, q in _terms(right)
    ]


def certificate_terms(a: Gauss, b: Gauss, lam: Fraction = Fraction(1)) -> list[Term]:
    """The four Kraus terms of the block [[rho_a, rho_a S], [S rho_a, f rho_b]]."""
    ct.certified_fidelity(a, b, lam)
    s = ct.certificate(a, b, lam)
    mu, rest = ct.slack(a, b, lam), 1 - norm_sq(a)

    def apply(v: Vector) -> Vector:
        return tuple(row[0] * v[0] + row[1] * v[1] for row in s)

    x, e, zero = (_ONE, a), (_ZERO, _ONE), (_ZERO, _ZERO)
    return [
        (Fraction(1, 2), x, apply(x)),
        (rest / 2, e, apply(e)),
        (mu / 2, zero, (_ONE, -a)),
        (mu * rest / 2, zero, e),
    ]


def inverse(matrix: Matrix) -> Matrix:
    """The exact inverse of an invertible matrix, by Gauss–Jordan elimination."""
    matrix = ed.matrix(matrix)
    n = len(matrix)
    rows = [
        list(row) + [Gauss(Fraction(i == j)) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for column in range(n):
        pivot = next(
            (r for r in range(column, n) if not rows[r][column].is_zero()), None
        )
        if pivot is None:
            raise ValueError("singular matrix")
        rows[column], rows[pivot] = rows[pivot], rows[column]
        head = rows[column][column]
        scale = Gauss(head.re / norm_sq(head), -head.im / norm_sq(head))
        rows[column] = [scale * z for z in rows[column]]
        for r in range(n):
            if r != column and not rows[r][column].is_zero():
                factor = rows[r][column]
                rows[r] = [
                    z - factor * w for z, w in zip(rows[r], rows[column], strict=True)
                ]
    return tuple(tuple(row[n:]) for row in rows)


# Two copies with marginals of coherence 3/5, -3/5, -3/5
# (`Universe.CollectiveCorrelated.twin_marginals`).
TWIN: Vector = tuple(Gauss(Fraction(k)) for k in (3, 1, 1, 3))
ANTI: Vector = tuple(Gauss(Fraction(k)) for k in (1, -3, -3, 1))
FLIP: Vector = tuple(Gauss(Fraction(k)) for k in (3, -1, -1, 3))
