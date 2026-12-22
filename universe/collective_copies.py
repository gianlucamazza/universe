"""Joint measurements on n copies and with any number of outcomes.

It completes `universe.collective_measurements`, which covers one and two copies
with two outcomes. One copy is ``rho_a = [[1, conj a], [a, 1]] / 2``; n copies are
the tensor power, the first copy being the most significant index.

`Universe.CollectiveCopies.joint_copies` bounds every joint effect on n copies of
equal modulus by ``1 - (1 - k)^n`` with ``k = |a - b|^2 / 4``;
`Universe.CollectiveCopies.joint_linear` gives ``n^2 |a - b|^2 / 4`` for any
modulus. `Universe.CollectiveCopies.povm_error` reduces a measurement with many
outcomes and a decision rule to one effect. Everything is exact arithmetic over
Gaussian rationals.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from universe import collective_measurements as cm
from universe import effects_dimension as ed
from universe.ring import Gauss, norm_sq

Matrix = cm.Matrix
Vector = cm.Vector
# An element of a measurement and the decision taken on it: True guesses a.
Outcome = tuple[Matrix, bool]

_ONE = Gauss(Fraction(1))


def _count(n: int) -> None:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer number of copies")
    if n < 0:
        raise ValueError("the number of copies is not negative")


def _coherence(a: Gauss) -> Gauss:
    (a,) = ed.vector((a,))
    if norm_sq(a) > 1:
        raise ValueError("coherence outside the unit disc")
    return a


def _decision(guess: bool) -> None:
    if not isinstance(guess, bool):
        raise TypeError("expected a Boolean decision")


def _square(element: Matrix) -> Matrix:
    element = ed.matrix(element)
    size = len(element)
    if size == 0 or size & (size - 1):
        raise ValueError("expected a positive power-of-two dimension")
    return element


def _outcomes(outcomes: Sequence[Outcome]) -> list[Outcome]:
    if not outcomes:
        raise ValueError("a measurement has at least one outcome")
    checked = []
    for element, guess in outcomes:
        _decision(guess)
        checked.append((_square(element), guess))
    if any(len(e) != len(checked[0][0]) for e, _ in checked):
        raise ValueError("measurement dimension mismatch")
    return checked


def _hypotheses(rho: Matrix, sigma: Matrix, size: int) -> tuple[Matrix, Matrix]:
    rho, sigma = _square(rho), _square(sigma)
    if len(rho) != size or len(sigma) != size:
        raise ValueError("hypothesis and measurement dimension mismatch")
    return rho, sigma


def copies(a: Gauss, n: int) -> Matrix:
    """n independent copies of the qubit with coherence a."""
    _count(n)
    a = _coherence(a)
    rho: Matrix = ((_ONE,),)
    for _ in range(n):
        rho = cm.kron(cm.qubit(a), rho)
    return rho


def kappa(a: Gauss, b: Gauss) -> Fraction:
    """One minus the fidelity of one copy when |a| = |b|: |a - b|^2 / 4."""
    a, b = ed.vector((a, b))
    return norm_sq(a - b) / 4


def joint_bound(a: Gauss, b: Gauss, n: int) -> Fraction:
    """Upper bound on (1 - W)^2 for n copies of equal modulus: 1 - (1 - k)^n."""
    _count(n)
    a, b = _coherence(a), _coherence(b)
    if norm_sq(a) != norm_sq(b):
        raise ValueError("need equal moduli inside the unit disc")
    return 1 - (1 - kappa(a, b)) ** n


def linear_bound(a: Gauss, b: Gauss, n: int) -> Fraction:
    """Upper bound on (1 - W)^2 for n copies of any modulus: n^2 |a - b|^2 / 4."""
    _count(n)
    a, b = _coherence(a), _coherence(b)
    return n * n * kappa(a, b)


def matmul(left: Matrix, right: Matrix) -> Matrix:
    left = tuple(ed.vector(row) for row in left)
    right = tuple(ed.vector(row) for row in right)
    size = len(right)
    if (
        not left
        or not right
        or not right[0]
        or any(len(row) != size for row in left)
        or any(len(row) != len(right[0]) for row in right)
    ):
        raise ValueError("incompatible nonempty matrix dimensions")
    return tuple(
        tuple(
            sum((row[k] * right[k][j] for k in range(size)), Gauss())
            for j in range(len(right[0]))
        )
        for row in left
    )


def stretch(a: Gauss, b: Gauss) -> Matrix:
    """S = [[1, -conj d / 2], [-d / 2, 1]] with d = a - b."""
    a, b = ed.vector((a, b))
    d = cm.scale(Fraction(-1, 2), a - b)
    return ((_ONE, d.conj()), (d, _ONE))


def fidelity_block(a: Gauss, b: Gauss) -> Matrix:
    """The block [[rho_a, rho_a S], [S rho_a, S rho_a S]], a 4 x 4 matrix.

    It is positive. When |a| = |b| its last block is (1 - k) rho_b and the
    off-diagonal blocks have trace 1 - k: this is the fidelity certificate.
    """
    a, b = _coherence(a), _coherence(b)
    rho, s = cm.qubit(a), stretch(a, b)
    upper, lower = matmul(rho, s), matmul(s, rho)
    corner = matmul(lower, s)
    return tuple(
        tuple(
            (rho, upper, lower, corner)[2 * (i // 2) + j // 2][i % 2][j % 2]
            for j in range(4)
        )
        for i in range(4)
    )


def merged(outcomes: Sequence[Outcome], decision: bool = True) -> Matrix:
    """Sum of the elements on which the rule takes the given decision."""
    _decision(decision)
    outcomes = _outcomes(outcomes)
    size = len(outcomes[0][0])
    total = cm.smul(Fraction(0), cm.identity(size))
    for element, guess in outcomes:
        if guess == decision:
            total = cm.add(total, element)
    return total


def is_povm(outcomes: Sequence[Outcome]) -> bool:
    """Positive elements that sum to the identity."""
    try:
        outcomes = _outcomes(outcomes)
    except (TypeError, ValueError):
        return False
    if not all(cm.is_positive(element) for element, _ in outcomes):
        return False
    total = cm.add(merged(outcomes, True), merged(outcomes, False))
    return total == cm.identity(len(total))


def povm_weight(rho: Matrix, sigma: Matrix, outcomes: Sequence[Outcome]) -> Fraction:
    """W of a measurement with a rule: wrong guesses under rho plus under sigma.

    The caller must supply density matrices and a valid POVM (see is_povm).
    Exact entries, dimensions and Boolean decisions are checked here.
    """
    outcomes = _outcomes(outcomes)
    rho, sigma = _hypotheses(rho, sigma, len(outcomes[0][0]))
    total = Fraction(0)
    for element, guess in outcomes:
        total += cm.trace_product(sigma if guess else rho, element)
    return total


def best_rule(rho: Matrix, sigma: Matrix, elements: Sequence[Matrix]) -> list[Outcome]:
    """The decision rule with the least W: guess the likelier hypothesis."""
    checked = _outcomes([(e, False) for e in elements])
    rho, sigma = _hypotheses(rho, sigma, len(checked[0][0]))
    elements = [e for e, _ in checked]
    return [
        (e, cm.trace_product(rho, e) >= cm.trace_product(sigma, e)) for e in elements
    ]


def tensor(vectors: Sequence[Vector]) -> Vector:
    """Product vector; the first factor is the most significant index."""
    out: Vector = (_ONE,)
    for vector in vectors:
        out = tuple(x * y for x in out for y in ed.vector(vector))
    return out


def _unit(c: Gauss) -> Gauss:
    (c,) = ed.vector((c,))
    if norm_sq(c) != 1:
        raise ValueError("direction must be a unit")
    return c


def quadrature_vector(c: Gauss, outcome: bool) -> Vector:
    """(1, ±c): the outcome ±1 of the quadrature c is its projector."""
    _decision(outcome)
    c = _unit(c)
    return (_ONE, c if outcome else -c)


def vote(n: int, c: Gauss = _ONE) -> list[Outcome]:
    """The quadrature c on each of n copies, then a majority vote for a."""
    _count(n)
    c = _unit(c)
    return [
        (
            cm.projector(tensor([quadrature_vector(c, bit) for bit in word])),
            2 * sum(word) >= n,
        )
        for word in product((True, False), repeat=n)
    ]


def adaptive_povm(first: Gauss, up: Gauss, down: Gauss) -> list[Outcome]:
    """Two adaptive quadratures as a four-outcome measurement on two copies.

    The second direction is up after +1 and down after -1; the rule guesses a
    when the second outcome is +1.
    """
    return [
        (
            cm.projector(
                tensor(
                    [
                        quadrature_vector(first, o1),
                        quadrature_vector(up if o1 else down, o2),
                    ]
                )
            ),
            o2,
        )
        for o1 in (False, True)
        for o2 in (False, True)
    ]


def _quarter(re: int, im: int) -> Matrix:
    q = Fraction(1, 4)
    off = Gauss(Fraction(re, 4), Fraction(im, 4))
    return ((Gauss(q), off), (off.conj(), Gauss(q)))


# One copy, four outcomes: Y half of the time, X the other half.
FOUR_OUTCOMES: list[Outcome] = [
    (_quarter(0, -1), True),
    (_quarter(0, 1), False),
    (_quarter(1, 0), True),
    (_quarter(-1, 0), False),
]
