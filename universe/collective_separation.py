"""Three copies of non-commuting mixed states: local against joint measurements.

The hypotheses are ``a = x + i y`` and ``b = x - i y`` with ``y >= 0``; one copy
is ``rho_a = [[1, conj a], [a, 1]] / 2``. The first copy is the most significant
index, as in `universe.collective_copies`.

An effect is PPT when it and each of its partial transposes on one copy are
effects. Adaptive quadratures with any final rule, and every measurement whose
elements are products of rank-one operators, have PPT effects
(`Universe.CollectiveSeparation.tree_ppt`,
`Universe.CollectiveSeparation.product_povm_ppt`).

For ``y^2 + 2 x^2 <= 1`` every PPT effect on three copies has
``1 - W <= y (3 - y^2) / 2`` (`Universe.CollectiveSeparation.ppt_bound`), the
value of Y on each copy with a majority vote. The proof is a dual certificate,
rebuilt here as a list of terms and compared with the difference of the states.

At ``a = (1 + i) / 2`` the local optimum is 11/16. The joint optimum over the
reals is ``(1 + sqrt 21) / 8``; no rational effect attains it and a rational
projector comes within 1/10000 in the squared scale
(`Universe.CollectiveSeparation.joint_spectrum`,
`Universe.CollectiveSeparation.joint_cut`,
`Universe.CollectiveSeparation.joint_near`).

Everything is exact arithmetic over Gaussian rationals.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe import effects_dimension as ed
from universe.ring import Gauss, norm_sq

Matrix = cm.Matrix
Vector = cm.Vector
Word = tuple[bool, ...]
# (positive sign, weight, transposed copy or None, vector)
Term = tuple[bool, Fraction, int | None, Vector]
# A leaf is the probability of deciding a; a node is (direction, plus, minus).
Tree = Fraction | tuple[Gauss, "Tree", "Tree"]

_ZERO = Gauss()
_ONE = Gauss(Fraction(1))
_I = Gauss(Fraction(0), Fraction(1))


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _copies(size: int) -> int:
    if size == 0 or size & (size - 1):
        raise ValueError("expected a positive power-of-two dimension")
    return size.bit_length() - 1


def _word(word: Sequence[bool]) -> Word:
    if any(not isinstance(letter, bool) for letter in word):
        raise TypeError("expected Boolean letters")
    return tuple(word)


def conjugate_pair(x: Fraction, y: Fraction) -> tuple[Gauss, Gauss]:
    """a = x + i y and b = x - i y, with y >= 0 and both in the unit disc."""
    x, y = _rational(x), _rational(y)
    if y < 0:
        raise ValueError("expected y >= 0")
    if x * x + y * y > 1:
        raise ValueError("coherence outside the unit disc")
    return Gauss(x, y), Gauss(x, -y)


def partial_transpose(matrix: Matrix, k: int) -> Matrix:
    """Transpose copy k of a matrix on n qubits; copy 0 is the most significant."""
    matrix = ed.matrix(matrix)
    n = _copies(len(matrix))
    if isinstance(k, bool) or not isinstance(k, int):
        raise TypeError("expected an integer copy")
    if not 0 <= k < n:
        raise ValueError("no such copy")
    bit = 1 << (n - 1 - k)

    def swap(i: int, j: int) -> tuple[int, int]:
        return (i & ~bit) | (j & bit), (j & ~bit) | (i & bit)

    size = len(matrix)
    return tuple(
        tuple(matrix[swap(i, j)[0]][swap(i, j)[1]] for j in range(size))
        for i in range(size)
    )


def is_ppt(effect: Matrix) -> bool:
    """Whether the effect and each one-copy partial transpose are effects."""
    effect = ed.matrix(effect)
    n = _copies(len(effect))
    return cm.is_effect(effect) and all(
        cm.is_effect(partial_transpose(effect, k)) for k in range(n)
    )


def gain(a: Gauss, b: Gauss, effect: Matrix) -> Fraction:
    """1 - W of a joint effect that accepts a, on as many copies as it acts on."""
    effect = ed.matrix(effect)
    n = _copies(len(effect))
    return 1 - cm.error_weight(cc.copies(a, n), cc.copies(b, n), effect)


def in_region(x: Fraction, y: Fraction) -> bool:
    """y >= 0 and y^2 + 2 x^2 <= 1: where the PPT bound is the majority value."""
    x, y = _rational(x), _rational(y)
    return y >= 0 and y * y + 2 * x * x <= 1


def majority_value(y: Fraction) -> Fraction:
    """1 - W of Y on each of three copies with a majority vote: y (3 - y^2) / 2."""
    y = _rational(y)
    return y * (3 - y * y) / 2


def y_vector(word: Sequence[bool]) -> Vector:
    """Unnormalised Y product vector: False is (1, i), True is (i, 1)."""
    return cc.tensor([(_I, _ONE) if letter else (_ONE, _I) for letter in _word(word)])


def _flip(word: Word, k: int | None) -> Word:
    if k is None:
        return word
    return tuple(not letter if i == k else letter for i, letter in enumerate(word))


def certificate(x: Fraction, y: Fraction) -> list[Term]:
    """The dual certificate of the PPT bound on three copies.

    Eight blocks: the plain one and one for each transposed copy m, each with
    the majority letter False (positive terms) and True (negative terms). A
    block has the word w and its three neighbours: weight y / 64 on
    w + x (w_0 + w_1 + w_2), y (1 + y^2) / 128 on w and
    y (1 - y^2 - 2 x^2) / 128 on each neighbour.
    """
    x, y = _rational(x), _rational(y)
    terms: list[Term] = []
    for m in (None, 0, 1, 2):
        for letter in (False, True):
            word = _flip((letter, letter, letter), m)
            near = [y_vector(_flip(word, j)) for j in range(3)]
            base = y_vector(word)
            mixed = tuple(
                w + Gauss(x) * (p + q + r)
                for w, p, q, r in zip(base, *near, strict=True)
            )
            terms.append((not letter, y / 64, m, mixed))
            terms.append((not letter, y * (1 + y * y) / 128, m, base))
            for vector in near:
                terms.append((not letter, y * (1 - y * y - 2 * x * x) / 128, m, vector))
    return terms


def _terms(terms: Sequence[Term]) -> list[Term]:
    checked: list[Term] = []
    for positive, weight, k, vector in terms:
        if not isinstance(positive, bool):
            raise TypeError("expected a Boolean sign")
        if k is not None and (isinstance(k, bool) or not isinstance(k, int)):
            raise TypeError("expected a copy or None")
        checked.append((positive, _rational(weight), k, ed.vector(vector)))
    if not checked:
        raise ValueError("a certificate has at least one term")
    if any(len(t[3]) != len(checked[0][3]) for t in checked):
        raise ValueError("certificate dimension mismatch")
    return checked


def _outer(vector: Vector) -> Matrix:
    return tuple(tuple(x * y.conj() for y in vector) for x in vector)


def certificate_sum(terms: Sequence[Term]) -> Matrix:
    """The signed sum of w (|v><v|) transposed on the copy of each term."""
    checked = _terms(terms)
    size = len(checked[0][3])
    total = cm.smul(Fraction(0), cm.identity(size))
    for positive, weight, k, vector in checked:
        block = _outer(vector)
        if k is not None:
            block = partial_transpose(block, k)
        total = cm.add(total, cm.smul(weight if positive else -weight, block))
    return total


def certificate_weights(terms: Sequence[Term]) -> bool:
    """Whether every weight is non-negative, as weak duality needs."""
    return all(weight >= 0 for _, weight, _, _ in _terms(terms))


def certificate_cap(terms: Sequence[Term]) -> Fraction:
    """The dual value: the positive terms, each with the norm of its vector."""
    total = Fraction(0)
    for positive, weight, _, vector in _terms(terms):
        if positive:
            total += weight * cm.dot(vector, vector).re
    return total


def _tree(tree: Tree, depth: int) -> Tree:
    if isinstance(tree, tuple):
        if depth == 0 or len(tree) != 3:
            raise ValueError("tree shape does not match the number of copies")
        (c,) = ed.vector((tree[0],))
        if norm_sq(c) != 1:
            raise ValueError("direction must be a unit")
        return (c, _tree(tree[1], depth - 1), _tree(tree[2], depth - 1))
    leaf = _rational(tree)
    if depth != 0:
        raise ValueError("tree shape does not match the number of copies")
    if not 0 <= leaf <= 1:
        raise ValueError("a leaf is a probability")
    return leaf


def tree_effect(tree: Tree, n: int) -> Matrix:
    """The joint effect of an adaptive tree of quadratures on n copies."""
    cc._count(n)
    tree = _tree(tree, n)
    if not isinstance(tree, tuple):
        return ((Gauss(tree),),)
    c, plus, minus = tree
    up = cm.kron(cm.projector(cc.quadrature_vector(c, True)), tree_effect(plus, n - 1))
    down = cm.kron(
        cm.projector(cc.quadrature_vector(c, False)), tree_effect(minus, n - 1)
    )
    return cm.add(up, down)


def tree_accept(a: Gauss, tree: Tree, n: int) -> Fraction:
    """Probability that the tree decides a on n copies of coherence a."""
    cc._count(n)
    tree = _tree(tree, n)
    (a,) = ed.vector((a,))
    if not isinstance(tree, tuple):
        return tree
    c, plus, minus = tree
    lean = (c.conj() * a).re
    return (1 + lean) / 2 * tree_accept(a, plus, n - 1) + (1 - lean) / 2 * (
        tree_accept(a, minus, n - 1)
    )


def tree_gain(a: Gauss, b: Gauss, tree: Tree, n: int) -> Fraction:
    """1 - W of the tree, from the outcome probabilities."""
    return tree_accept(a, tree, n) - tree_accept(b, tree, n)


def best_tree(a: Gauss, b: Gauss, n: int, grid: Sequence[Gauss]) -> Fraction:
    """The largest 1 - W over adaptive trees with directions in the grid.

    Exhaustive and exact: at each node the direction is chosen after the
    outcomes so far, and the leaf decides for the likelier hypothesis.
    """
    cc._count(n)
    a, b = ed.vector((a, b))
    units = [cc._unit(c) for c in grid]
    if n > 0 and not units:
        raise ValueError("need at least one direction")

    def search(pa: Fraction, pb: Fraction, left: int) -> Fraction:
        if left == 0:
            return max(pa - pb, Fraction(0))
        best = Fraction(0)
        for c in units:
            la, lb = (c.conj() * a).re, (c.conj() * b).re
            value = search(pa * (1 + la) / 2, pb * (1 + lb) / 2, left - 1) + search(
                pa * (1 - la) / 2, pb * (1 - lb) / 2, left - 1
            )
            best = max(best, value)
        return best

    return search(Fraction(1), Fraction(1), n)


def product_povm(local: Sequence[Sequence[tuple[Fraction, Vector]]]) -> list[Matrix]:
    """A product measurement: on each copy the elements are weight |v><v| / <v, v>.

    The caller supplies, for each copy, weights and vectors whose elements sum
    to the identity; any number of outcomes is allowed.
    """
    if not local:
        raise ValueError("need at least one copy")
    factors: list[list[Matrix]] = []
    for elements in local:
        if not elements:
            raise ValueError("a measurement has at least one outcome")
        checked = [
            cm.smul(_rational(weight), cm.projector(ed.vector(vector)))
            for weight, vector in elements
        ]
        total = checked[0]
        for element in checked[1:]:
            total = cm.add(total, element)
        if total != cm.identity(2):
            raise ValueError("local elements do not sum to the identity")
        factors.append(checked)
    out: list[Matrix] = []
    for choice in product(*factors):
        joint: Matrix = ((_ONE,),)
        for factor in choice:
            joint = cm.kron(joint, factor)
        out.append(joint)
    return out


def _table(*entries: tuple[int, int]) -> Vector:
    return tuple(Gauss(Fraction(re), Fraction(im)) for re, im in entries)


# Eight orthogonal vectors for a = (1 + i) / 2, b = (1 - i) / 2. X1, X4 and
# X3, X2 span the two invariant planes of rho_a^3 - rho_b^3; N and M are exact
# eigenvectors with eigenvalues 1/16 and -1/16.
_P, _Q, _R, _S = (-5, 19), (-19, 5), (-15, -19), (19, 15)
X1 = _table((15, 19), _P, _P, _Q, _P, _Q, _Q, (-19, -15))
X2 = _table((-15, 57), _R, _R, _S, _R, _S, _S, (-57, 15))
X3 = _table((-19, -15), _Q, _Q, _P, _Q, _P, _P, (15, 19))
X4 = _table((-57, 15), _S, _S, _R, _S, _R, _R, (-15, 57))
N1 = _table((0, 0), (1, 0), (-1, 0), (0, 0), (0, 0), (0, 1), (0, -1), (0, 0))
N2 = _table((0, 0), (1, 0), (1, 0), (0, 2), (-2, 0), (0, -1), (0, -1), (0, 0))
M1 = _table((0, 0), (0, -1), (0, 1), (0, 0), (0, 0), (-1, 0), (1, 0), (0, 0))
M2 = _table((0, 0), (0, -1), (0, -1), (-2, 0), (0, 2), (1, 0), (1, 0), (0, 0))

JOINT_A = Gauss(Fraction(1, 2), Fraction(1, 2))
JOINT_B = Gauss(Fraction(1, 2), Fraction(-1, 2))


def joint_effect() -> Matrix:
    """The rational projector of rank four on X1, X2, N1 and N2."""
    total = cm.projector(X1)
    for vector in (X2, N1, N2):
        total = cm.add(total, cm.projector(vector))
    return total


def difference(a: Gauss, b: Gauss, n: int) -> Matrix:
    """rho_a^n - rho_b^n."""
    return cm.add(cc.copies(a, n), cm.smul(Fraction(-1), cc.copies(b, n)))


def apply(matrix: Matrix, vector: Vector) -> Vector:
    """Matrix times vector."""
    matrix, vector = ed.matrix(matrix), ed.vector(vector)
    if len(matrix) != len(vector):
        raise ValueError("dimension mismatch")
    out = []
    for row in matrix:
        total = _ZERO
        for entry, x in zip(row, vector, strict=True):
            total += entry * x
        out.append(total)
    return tuple(out)


def invariant_block(matrix: Matrix, u: Vector, v: Vector) -> tuple[Fraction, Fraction]:
    """Trace and determinant of a Hermitian matrix on the plane of u and v.

    The vectors must be orthogonal and the plane invariant; both are checked.
    The eigenvalues on the plane are the roots of t^2 - trace t + determinant.
    """
    u, v = ed.vector(u), ed.vector(v)
    if not cm.dot(u, v).is_zero():
        raise ValueError("expected orthogonal vectors")
    nu, nv = cm.dot(u, u).re, cm.dot(v, v).re
    if nu == 0 or nv == 0:
        raise ValueError("zero vector")
    mu, mv = apply(matrix, u), apply(matrix, v)
    entries = [
        [cm.scale(1 / nu, cm.dot(u, mu)), cm.scale(1 / nu, cm.dot(u, mv))],
        [cm.scale(1 / nv, cm.dot(v, mu)), cm.scale(1 / nv, cm.dot(v, mv))],
    ]
    for image, column in ((mu, 0), (mv, 1)):
        rebuilt = tuple(
            entries[0][column] * x + entries[1][column] * y
            for x, y in zip(u, v, strict=True)
        )
        if rebuilt != image:
            raise ValueError("the plane is not invariant")
    det = entries[0][0] * entries[1][1] - entries[0][1] * entries[1][0]
    return (entries[0][0] + entries[1][1]).re, det.re


def joint_cut(r: Fraction) -> Fraction:
    """(1 + r) / 8: above every 1 - W at the joint point when r >= 0, r^2 >= 21."""
    r = _rational(r)
    if r < 0 or r * r < 21:
        raise ValueError("need r >= 0 and r^2 >= 21")
    return (1 + r) / 8


# Y on each copy; decide a when at least two outcomes are +1.
MAJORITY: Tree = (
    _I,
    (_I, (_I, Fraction(1), Fraction(1)), (_I, Fraction(1), Fraction(0))),
    (_I, (_I, Fraction(1), Fraction(0)), (_I, Fraction(0), Fraction(0))),
)


def _unit(p: int, q: int) -> Gauss:
    return Gauss(Fraction(p, 5), Fraction(q, 5))


# Y first, then directions that depend on the outcomes; the last outcome decides.
ADAPTIVE: Tree = (
    _I,
    (
        _unit(-3, -4),
        (_unit(-3, 4), Fraction(1), Fraction(0)),
        (_unit(4, 3), Fraction(1), Fraction(0)),
    ),
    (
        _unit(-3, 4),
        (_unit(3, 4), Fraction(1), Fraction(0)),
        (_unit(-4, 3), Fraction(1), Fraction(0)),
    ),
)
