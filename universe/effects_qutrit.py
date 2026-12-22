"""Rational qutrit effects with nine calibrations.

A Hermitian 3x3 matrix over the Gaussian rationals has nine rational
coordinates. An effect satisfies ``0 <= <v, E v> <= <v, v>`` on rational
vectors. `Universe.EffectsQutrit.linear` says that an additive response is
fixed by its values on ``I``, ``diag(1, 0, 0)``, ``diag(0, 1, 0)`` and the six
projectors onto ``(e_k + e_l)/sqrt 2`` and ``(e_k + i e_l)/sqrt 2``.
`Universe.EffectsQutrit.born` writes it as ``Tr(rho E)``.
`Universe.EffectsQutrit.state_iff` says that it is nonnegative exactly when
the seven principal minors of ``rho`` are nonnegative.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction

from universe.effects_general import Hermitian
from universe.ring import Gauss, norm_sq

Vector = tuple[Gauss, Gauss, Gauss]


def _exact(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


def _gauss(value: object) -> Gauss:
    if not isinstance(value, Gauss):
        raise TypeError("expected a Gaussian rational")
    return Gauss(_exact(value.re), _exact(value.im))


def _real(value: Fraction) -> Gauss:
    return Gauss(value, Fraction(0))


@dataclass(frozen=True)
class Hermitian3:
    """Diagonal d0, d1, d2 and the entries (0,1), (0,2), (1,2) above it."""

    d0: Fraction
    d1: Fraction
    d2: Fraction
    c01: Gauss = Gauss()
    c02: Gauss = Gauss()
    c12: Gauss = Gauss()

    def __post_init__(self) -> None:
        for name in ("d0", "d1", "d2"):
            object.__setattr__(self, name, _exact(getattr(self, name)))
        for name in ("c01", "c02", "c12"):
            object.__setattr__(self, name, _gauss(getattr(self, name)))

    def __add__(self, other: Hermitian3) -> Hermitian3:
        return Hermitian3(
            self.d0 + other.d0,
            self.d1 + other.d1,
            self.d2 + other.d2,
            self.c01 + other.c01,
            self.c02 + other.c02,
            self.c12 + other.c12,
        )

    def scale(self, s: Fraction) -> Hermitian3:
        s = _exact(s)
        k = _real(s)
        return Hermitian3(
            s * self.d0,
            s * self.d1,
            s * self.d2,
            k * self.c01,
            k * self.c02,
            k * self.c12,
        )

    def complement(self) -> Hermitian3:
        """Universe.EffectsQutrit.compl: I - E."""
        return Hermitian3(
            1 - self.d0, 1 - self.d1, 1 - self.d2, -self.c01, -self.c02, -self.c12
        )

    def matrix(self) -> tuple[Vector, Vector, Vector]:
        return (
            (_real(self.d0), self.c01, self.c02),
            (self.c01.conj(), _real(self.d1), self.c12),
            (self.c02.conj(), self.c12.conj(), _real(self.d2)),
        )

    def det(self) -> Fraction:
        """Universe.EffectsQutrit.det."""
        triple = (self.c01 * self.c12 * self.c02.conj()).re
        return (
            self.d0 * self.d1 * self.d2
            + 2 * triple
            - self.d0 * norm_sq(self.c12)
            - self.d1 * norm_sq(self.c02)
            - self.d2 * norm_sq(self.c01)
        )

    def minors(self) -> tuple[Fraction, ...]:
        """The seven principal minors of Universe.EffectsQutrit.Pos."""
        return (
            self.d0,
            self.d1,
            self.d2,
            self.d0 * self.d1 - norm_sq(self.c01),
            self.d0 * self.d2 - norm_sq(self.c02),
            self.d1 * self.d2 - norm_sq(self.c12),
            self.det(),
        )

    def is_psd(self) -> bool:
        """Universe.EffectsQutrit.Pos, equivalent to positivity by psd_iff."""
        return all(minor >= 0 for minor in self.minors())

    def is_effect(self) -> bool:
        """Universe.EffectsQutrit.valid_iff: 0 <= E <= I."""
        return self.is_psd() and self.complement().is_psd()


def norm(v: Vector) -> Fraction:
    """Universe.EffectsQutrit.norm: <v, v>."""
    return sum((norm_sq(z) for z in v), Fraction(0))


def quad(a: Hermitian3, v: Vector) -> Fraction:
    """Universe.EffectsQutrit.quad: <v, A v>, computed from the full matrix."""
    total = Gauss()
    for k, row in enumerate(a.matrix()):
        for entry, z in zip(row, v, strict=True):
            total = total + v[k].conj() * entry * z
    if total.im != 0:
        raise ArithmeticError("a Hermitian form must be real")
    return total.re


def projector(v: Vector) -> Hermitian3:
    """Universe.EffectsQutrit.proj: the unnormalized |v><v|."""
    return Hermitian3(
        norm_sq(v[0]),
        norm_sq(v[1]),
        norm_sq(v[2]),
        v[0] * v[1].conj(),
        v[0] * v[2].conj(),
        v[1] * v[2].conj(),
    )


def ray_effect(v: Vector) -> Hermitian3:
    """Universe.EffectsQutrit.ray_valid: |v><v| / (1 + <v, v>), no roots."""
    return projector(v).scale(1 / (1 + norm(v)))


_HALF = Fraction(1, 2)
_ZERO = Fraction(0)
_ONE = Fraction(1)
_X = Gauss(_HALF, _ZERO)
_Y = Gauss(_ZERO, -_HALF)
UNIT = Hermitian3(_ONE, _ONE, _ONE)
P0 = Hermitian3(_ONE, _ZERO, _ZERO)
P1 = Hermitian3(_ZERO, _ONE, _ZERO)
X01 = Hermitian3(_HALF, _HALF, _ZERO, c01=_X)
Y01 = Hermitian3(_HALF, _HALF, _ZERO, c01=_Y)
X02 = Hermitian3(_HALF, _ZERO, _HALF, c02=_X)
Y02 = Hermitian3(_HALF, _ZERO, _HALF, c02=_Y)
X12 = Hermitian3(_ZERO, _HALF, _HALF, c12=_X)
Y12 = Hermitian3(_ZERO, _HALF, _HALF, c12=_Y)
CALIBRATIONS = (UNIT, P0, P1, X01, Y01, X02, Y02, X12, Y12)

Response = Callable[[Hermitian3], Fraction]


def trace(rho: Hermitian3, a: Hermitian3) -> Fraction:
    """Universe.EffectsQutrit.tr: Tr(rho E)."""
    cross = sum(
        (
            s.re * c.re + s.im * c.im
            for s, c in ((rho.c01, a.c01), (rho.c02, a.c02), (rho.c12, a.c12))
        ),
        Fraction(0),
    )
    return rho.d0 * a.d0 + rho.d1 * a.d1 + rho.d2 * a.d2 + 2 * cross


def trace_response(rho: Hermitian3) -> Response:
    """The response E -> Tr(rho E) on effects."""

    def response(effect: Hermitian3) -> Fraction:
        if not effect.is_effect():
            raise ValueError("not an effect")
        return trace(rho, effect)

    return response


def calibrate(response: Response) -> tuple[Fraction, ...]:
    """The nine calibration values, in the order of CALIBRATIONS."""
    return tuple(response(effect) for effect in CALIBRATIONS)


def density(values: Sequence[Fraction]) -> Hermitian3:
    """Universe.EffectsQutrit.density: rho read off nine calibration values.

    No positivity and no normalization are asked of the nine values.
    """
    if len(values) != 9:
        raise ValueError("expected nine calibration values")
    unit, p0, p1, x01, y01, x02, y02, x12, y12 = (_exact(v) for v in values)
    return Hermitian3(
        p0,
        p1,
        unit - p0 - p1,
        Gauss(x01 - (p0 + p1) / 2, (p0 + p1) / 2 - y01),
        Gauss(x02 - (unit - p1) / 2, (unit - p1) / 2 - y02),
        Gauss(x12 - (unit - p0) / 2, (unit - p0) / 2 - y12),
    )


def linear_response(values: Sequence[Fraction]) -> Response:
    """Universe.EffectsQutrit.linear: the response with these calibrations."""
    if len(values) != 9:
        raise ValueError("expected nine calibration values")
    unit, p0, p1, x01, y01, x02, y02, x12, y12 = (_exact(v) for v in values)

    def response(effect: Hermitian3) -> Fraction:
        if not effect.is_effect():
            raise ValueError("not an effect")
        return (
            effect.d0 * p0
            + effect.d1 * p1
            + effect.d2 * (unit - p0 - p1)
            + effect.c01.re * (2 * x01 - p0 - p1)
            - effect.c01.im * (2 * y01 - p0 - p1)
            + effect.c02.re * (2 * x02 - unit + p1)
            - effect.c02.im * (2 * y02 - unit + p1)
            + effect.c12.re * (2 * x12 - unit + p0)
            - effect.c12.im * (2 * y12 - unit + p0)
        )

    return response


def _form_candidates(
    p: Fraction, q: Fraction, c: Gauss
) -> tuple[tuple[Gauss, Gauss], ...]:
    """The test vectors of Universe.EffectsQutrit.form_minors."""
    zero, one = Gauss(), _real(_ONE)
    return (
        (one, zero),
        (zero, one),
        (-c, _real(p)),
        (_real(q), -c.conj()),
        (one, -c.conj()),
    )


def negative_witness(a: Hermitian3) -> Vector | None:
    """A rational vector with <v, A v> < 0, or None.

    The candidates are the vectors used in Universe.EffectsQutrit.psd_pos:
    the 2x2 test vectors on each pair of coordinates and, when ``d0 > 0``,
    the lifts of the test vectors of the Schur complement.
    """
    zero = Gauss()
    candidates: list[Vector] = []
    for u, w in _form_candidates(a.d0, a.d1, a.c01):
        candidates.append((u, w, zero))
    for u, w in _form_candidates(a.d0, a.d2, a.c02):
        candidates.append((u, zero, w))
    for u, w in _form_candidates(a.d1, a.d2, a.c12):
        candidates.append((zero, u, w))
    if a.d0 > 0:
        p = a.d0 * a.d1 - norm_sq(a.c01)
        q = a.d0 * a.d2 - norm_sq(a.c02)
        s = _real(a.d0) * a.c12 - a.c01.conj() * a.c02
        inverse = _real(-1 / a.d0)
        for u, w in _form_candidates(p, q, s):
            candidates.append((inverse * (a.c01 * u + a.c02 * w), u, w))
    for v in candidates:
        if quad(a, v) < 0:
            return v
    return None


def embed(a: Hermitian) -> Hermitian3:
    """Universe.EffectsQutrit.embed: a qubit matrix in the block {0, 1}."""
    return Hermitian3(a.p, a.q, _ZERO, c01=a.c)
