"""Unequal moduli and tightness of the joint bounds on n copies.

It completes `universe.collective_copies`. One copy is
``rho_a = [[1, conj a], [a, 1]] / 2`` with ``A = |a|^2``.

For a rational ``lam >= 0`` with ``lam^2 (1 - A) <= 1 - B`` put
``f = (1 + Re(conj a b) + lam (1 - A)) / 2``. Then every joint effect on n
independent copies has ``(1 - W)^2 <= 1 - f^n``
(`Universe.CollectiveTightness.joint_fidelity`). The certificate is
``S = rho_b + lam adj(rho_a)``: ``S rho_a S + mu adj(rho_a) = f rho_b`` and
``Tr(rho_a S) = f`` with ``mu = ((1 - B) - lam^2 (1 - A)) / 4``. When mu is zero
f is the fidelity of one copy; otherwise it is a rational lower bound.

The module also holds the exact optimum for real coherences, where the copies
commute, and the rational projectors that approach the bound for pure states.
Everything is exact arithmetic over Gaussian rationals.
"""

from __future__ import annotations

from fractions import Fraction
from math import comb, isqrt

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe import effects_dimension as ed
from universe.ring import Gauss, norm_sq

Matrix = cm.Matrix
Vector = cm.Vector

_ONE = Gauss(Fraction(1))
_I = Gauss(Fraction(0), Fraction(1))


def _rational(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _count(n: int) -> None:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer number of copies")
    if n < 0:
        raise ValueError("the number of copies is not negative")


def _positive(n: int) -> None:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError("expected an integer")
    if n <= 0:
        raise ValueError("expected a positive integer")


def _disc(a: Gauss, b: Gauss) -> tuple[Gauss, Gauss]:
    a, b = ed.vector((a, b))
    if norm_sq(a) > 1 or norm_sq(b) > 1:
        raise ValueError("coherence outside the unit disc")
    return a, b


def overlap(a: Gauss, b: Gauss) -> Fraction:
    """Re(conj a b)."""
    a, b = ed.vector((a, b))
    return (a.conj() * b).re


def slack(a: Gauss, b: Gauss, lam: Fraction) -> Fraction:
    """mu = ((1 - |b|^2) - lam^2 (1 - |a|^2)) / 4; the certificate needs mu >= 0."""
    a, b = _disc(a, b)
    lam = _rational(lam)
    return ((1 - norm_sq(b)) - lam * lam * (1 - norm_sq(a))) / 4


def certified_fidelity(a: Gauss, b: Gauss, lam: Fraction = Fraction(1)) -> Fraction:
    """f = (1 + Re(conj a b) + lam (1 - |a|^2)) / 2, a lower bound on the fidelity."""
    a, b = _disc(a, b)
    lam = _rational(lam)
    if lam < 0 or slack(a, b, lam) < 0:
        raise ValueError("need lam >= 0 and lam^2 (1 - |a|^2) <= 1 - |b|^2")
    return (1 + overlap(a, b) + lam * (1 - norm_sq(a))) / 2


def adjugate(a: Gauss) -> Matrix:
    """adj(rho_a) = [[1, -conj a], [-a, 1]] / 2."""
    (a,) = ed.vector((a,))
    return cm.qubit(-a)


def certificate(a: Gauss, b: Gauss, lam: Fraction = Fraction(1)) -> Matrix:
    """S = rho_b + lam adj(rho_a)."""
    a, b = _disc(a, b)
    return cm.add(cm.qubit(b), cm.smul(_rational(lam), adjugate(a)))


def certificate_block(a: Gauss, b: Gauss, lam: Fraction = Fraction(1)) -> Matrix:
    """The block [[rho_a, rho_a S], [S rho_a, f rho_b]], a positive 4 x 4 matrix."""
    f = certified_fidelity(a, b, lam)
    rho, s = cm.qubit(a), certificate(a, b, lam)
    blocks = (rho, cc.matmul(rho, s), cc.matmul(s, rho), cm.smul(f, cm.qubit(b)))
    return tuple(
        tuple(blocks[2 * (i // 2) + j // 2][i % 2][j % 2] for j in range(4))
        for i in range(4)
    )


def fidelity_bound(a: Gauss, b: Gauss, n: int, lam: Fraction = Fraction(1)) -> Fraction:
    """Upper bound on (1 - W)^2 for n copies of any modulus: 1 - f^n."""
    _count(n)
    return 1 - certified_fidelity(a, b, lam) ** n


def unequal_infidelity(a: Gauss, b: Gauss) -> Fraction:
    """|a - b|^2 / 4 + ||a|^2 - |b|^2| / 4: one minus f with lam = 1."""
    a, b = _disc(a, b)
    return cc.kappa(a, b) + abs(norm_sq(a) - norm_sq(b)) / 4


def unequal_bound(a: Gauss, b: Gauss, n: int) -> Fraction:
    """Upper bound on (1 - W)^2 with lam = 1, the purer state first."""
    _count(n)
    return 1 - (1 - unequal_infidelity(a, b)) ** n


def unequal_linear(a: Gauss, b: Gauss, n: int) -> Fraction:
    """The linear form: (1 - W)^2 <= n (|a - b|^2 + ||a|^2 - |b|^2|) / 4."""
    _count(n)
    return n * unequal_infidelity(a, b)


def root_floor(x: Fraction, denominator: int) -> Fraction:
    """The largest p / denominator whose square is at most x >= 0."""
    x = _rational(x)
    _positive(denominator)
    if x < 0:
        raise ValueError("expected a non-negative rational")
    scaled = x * denominator * denominator
    return Fraction(isqrt(scaled.numerator // scaled.denominator), denominator)


def best_multiplier(a: Gauss, b: Gauss, denominator: int) -> Fraction:
    """The best lam with the given denominator: the floor of sqrt((1-B)/(1-A)).

    For a pure state a the multiplier does not matter and zero is returned.
    """
    a, b = _disc(a, b)
    if norm_sq(a) == 1:
        _positive(denominator)
        return Fraction(0)
    return root_floor((1 - norm_sq(b)) / (1 - norm_sq(a)), denominator)


def fidelity_bracket(a: Gauss, b: Gauss, denominator: int) -> tuple[Fraction, Fraction]:
    """Rational bounds lower <= F <= upper on the fidelity of one copy.

    Both come from rational cuts of sqrt((1 - A)(1 - B)) in the qubit formula
    F = (1 + Re(conj a b) + sqrt((1 - A)(1 - B))) / 2. The certificate is below
    every upper cut by `Universe.CollectiveFidelity.certificate_le_cut`.
    """
    lower = certified_fidelity(a, b, best_multiplier(a, b, denominator))
    product = (1 - norm_sq(a)) * (1 - norm_sq(b))
    root = root_floor(product, denominator)
    if root * root != product:
        root += Fraction(1, denominator)
    # The geometric mean is below the arithmetic one: F <= 1 - |a - b|^2 / 4.
    return lower, min((1 + overlap(a, b) + root) / 2, 1 - cc.kappa(a, b))


def classical_fidelity_exceeds(f: Fraction, p: Fraction, q: Fraction) -> bool:
    """Whether f <= (sqrt(p q) + sqrt((1 - p)(1 - q)))^2, decided exactly.

    The right side is the fidelity of the two outcome laws of an effect with
    acceptance probabilities p and q; it is never below the quantum fidelity.
    """
    f, p, q = _rational(f), _rational(p), _rational(q)
    if not (0 <= p <= 1 and 0 <= q <= 1):
        raise ValueError("probabilities outside [0, 1]")
    rest = f - p * q - (1 - p) * (1 - q)
    return rest <= 0 or rest * rest <= 4 * p * q * (1 - p) * (1 - q)


def commuting_optimum(s: Fraction, t: Fraction, n: int) -> Fraction:
    """The largest 1 - W over joint effects for real coherences s and t.

    Both states are diagonal in the X product basis, so the optimum is the
    total variation between two binomial laws.
    """
    s, t = _rational(s), _rational(t)
    _count(n)
    _disc(Gauss(s), Gauss(t))
    total = Fraction(0)
    for k in range(n + 1):
        gap = ((1 + s) / 2) ** k * ((1 - s) / 2) ** (n - k) - ((1 + t) / 2) ** k * (
            (1 - t) / 2
        ) ** (n - k)
        if gap > 0:
            total += comb(n, k) * gap
    return total


def likelihood_effect(s: Fraction, t: Fraction, n: int) -> Matrix:
    """The projector on the X words that are likelier under s than under t."""
    s, t = _rational(s), _rational(t)
    _count(n)
    _disc(Gauss(s), Gauss(t))
    total = cm.smul(Fraction(0), cm.identity(2**n))
    for word in range(2**n):
        bits = [bool(word >> k & 1) for k in range(n)]
        k = sum(bits)
        gap = ((1 + s) / 2) ** k * ((1 - s) / 2) ** (n - k) - ((1 + t) / 2) ** k * (
            (1 - t) / 2
        ) ** (n - k)
        if gap > 0:
            vectors = [cc.quadrature_vector(_ONE, bit) for bit in bits]
            total = cm.add(total, cm.projector(cc.tensor(vectors)))
    return total


def product_vector(a: Gauss, n: int) -> Vector:
    """(1, a) tensored n times: for |a| = 1 it spans the n copies."""
    _count(n)
    (a,) = ed.vector((a,))
    return cc.tensor([(_ONE, a)] * n)


def pure_effect(a: Gauss, b: Gauss, n: int, beta: Gauss) -> Matrix:
    """The projector on psi_a^n + beta psi_b^n."""
    (beta,) = ed.vector((beta,))
    left, right = product_vector(a, n), product_vector(b, n)
    return cm.projector(tuple(x + beta * y for x, y in zip(left, right, strict=True)))


def pure_gain(a: Gauss, b: Gauss, n: int, beta: Gauss) -> Fraction:
    """1 - W of `pure_effect`."""
    effect = pure_effect(a, b, n, beta)
    return 1 - cm.error_weight(cc.copies(a, n), cc.copies(b, n), effect)


def near_gain(t: Fraction) -> Fraction:
    """1 - W for a = 1, b = i, three copies and beta = t (1 + i), in closed form."""
    t = _rational(t)
    return 7 * (1 - 2 * t * t) / (8 * (1 - t + 2 * t * t))


def is_square(x: Fraction) -> bool:
    """Whether a rational is the square of a rational."""
    return cm.rational_sqrt(_rational(x)) is not None


def plus_gain(t: Fraction, n: int) -> Fraction:
    """1 - W of the projector on |+>^n for a = 1 against the real coherence t."""
    t = _rational(t)
    effect = cm.projector(product_vector(_ONE, n))
    return 1 - cm.error_weight(cc.copies(_ONE, n), cc.copies(Gauss(t), n), effect)


# a = 1, b = i, three copies: beta = (1 + i) / 8 gives 1 - W = 217/232.
NEAR_BETA = Gauss(Fraction(1, 8), Fraction(1, 8))
PURE_B = _I
