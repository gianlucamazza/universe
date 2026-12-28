"""Unequal moduli: the harmonic multiplier and independent, different copies.

It completes `universe.collective_tightness`. With ``A = |a|^2`` and
``B = |b|^2`` the certificate of that module holds for every ``lam >= 0`` with
``lam^2 (1 - A) <= 1 - B``. Here ``lam = 2 (1 - B) / (2 - A - B)``, so that
``lam (1 - A)`` is the harmonic mean of ``1 - A`` and ``1 - B``. It is rational,
symmetric and needs no case split:

``1 - f = |a - b|^2 / 4 + (A - B)^2 / (4 (2 - A - B))``
(`Universe.CollectiveHarmonic.harmonic_infidelity`).

The second term is zero for equal moduli, is at most ``|A - B| / 4``, and is at
most twice the corresponding term of any other valid multiplier
(`Universe.CollectiveHarmonic.certificate_floor`). When both states are pure
the term is zero, as in Lean, where division by zero gives zero.

For independent copies with different coherences the certified fidelities
multiply: ``(1 - W)^2 <= 1 - prod f_i``
(`Universe.CollectiveHarmonic.joint_independent`).
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe import collective_tightness as ct
from universe import effects_dimension as ed
from universe.ring import Gauss, norm_sq

Matrix = cm.Matrix
Pair = tuple[Gauss, Gauss]

_ONE = Gauss(Fraction(1))


def _disc(a: Gauss, b: Gauss) -> Pair:
    a, b = ed.vector((a, b))
    if norm_sq(a) > 1 or norm_sq(b) > 1:
        raise ValueError("coherence outside the unit disc")
    return a, b


def _pairs(pairs: Sequence[Pair]) -> list[Pair]:
    return [_disc(a, b) for a, b in pairs]


def harmonic_multiplier(a: Gauss, b: Gauss) -> Fraction:
    """lam = 2 (1 - |b|^2) / (2 - |a|^2 - |b|^2); zero when both states are pure."""
    a, b = _disc(a, b)
    rest = 2 - norm_sq(a) - norm_sq(b)
    return Fraction(0) if rest == 0 else 2 * (1 - norm_sq(b)) / rest


def modulus_term(a: Gauss, b: Gauss) -> Fraction:
    """(|a|^2 - |b|^2)^2 / (2 - |a|^2 - |b|^2); zero when both states are pure."""
    a, b = _disc(a, b)
    rest = 2 - norm_sq(a) - norm_sq(b)
    gap = norm_sq(a) - norm_sq(b)
    return Fraction(0) if rest == 0 else gap * gap / rest


def harmonic_infidelity(a: Gauss, b: Gauss) -> Fraction:
    """|a - b|^2 / 4 + (|a|^2 - |b|^2)^2 / (4 (2 - |a|^2 - |b|^2))."""
    a, b = _disc(a, b)
    return norm_sq(a - b) / 4 + modulus_term(a, b) / 4


def harmonic_bound(a: Gauss, b: Gauss, n: int) -> Fraction:
    """Upper bound on (1 - W)^2 for n copies and every joint effect: 1 - f^n."""
    cc._count(n)
    return 1 - (1 - harmonic_infidelity(a, b)) ** n


def harmonic_linear(a: Gauss, b: Gauss, n: int) -> Fraction:
    """The linear form: (1 - W)^2 <= n (1 - f)."""
    cc._count(n)
    return n * harmonic_infidelity(a, b)


def certificate_floor(a: Gauss, b: Gauss) -> Fraction:
    """No valid multiplier gives an infidelity below this value."""
    a, b = _disc(a, b)
    return norm_sq(a - b) / 4 + modulus_term(a, b) / 8


def mixed_linear(a: Gauss, b: Gauss, ceiling: Fraction, n: int) -> Fraction:
    """For |a|^2, |b|^2 <= T < 1: 4 (1 - W)^2 <= n (1 + T) |a - b|^2 / (1 - T)."""
    a, b = _disc(a, b)
    cc._count(n)
    if isinstance(ceiling, bool) or not isinstance(ceiling, (int, Fraction)):
        raise TypeError("expected an exact rational")
    ceiling = Fraction(ceiling)
    if ceiling >= 1 or norm_sq(a) > ceiling or norm_sq(b) > ceiling:
        raise ValueError("need |a|^2, |b|^2 <= T < 1")
    return n * (1 + ceiling) * norm_sq(a - b) / (4 * (1 - ceiling))


def independent_states(pairs: Sequence[Pair]) -> tuple[Matrix, Matrix]:
    """The two product states of independent copies with their own coherences."""
    rho: Matrix = ((_ONE,),)
    sigma: Matrix = ((_ONE,),)
    for a, b in _pairs(pairs):
        rho = cm.kron(rho, cm.qubit(a))
        sigma = cm.kron(sigma, cm.qubit(b))
    return rho, sigma


def product_fidelity(
    pairs: Sequence[Pair], multipliers: Sequence[Fraction] | None = None
) -> Fraction:
    """The product of the certified fidelities, one multiplier for each copy.

    Without multipliers the harmonic one is used on every copy.
    """
    checked = _pairs(pairs)
    if multipliers is None:
        multipliers = [harmonic_multiplier(a, b) for a, b in checked]
    if len(multipliers) != len(checked):
        raise ValueError("one multiplier for each copy")
    total = Fraction(1)
    for (a, b), lam in zip(checked, multipliers, strict=True):
        total *= ct.certified_fidelity(a, b, lam)
    return total


def independent_bound(
    pairs: Sequence[Pair], multipliers: Sequence[Fraction] | None = None
) -> Fraction:
    """Upper bound on (1 - W)^2 over joint effects: 1 - prod f_i."""
    return 1 - product_fidelity(pairs, multipliers)


def independent_linear(pairs: Sequence[Pair]) -> Fraction:
    """The linear form with the harmonic multiplier: the sum of the infidelities."""
    return sum((harmonic_infidelity(a, b) for a, b in _pairs(pairs)), Fraction(0))
