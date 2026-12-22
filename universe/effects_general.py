"""Rational qubit effects, diagonal or not, with four calibrations.

An effect is a Hermitian matrix ``[[p, c], [conj c, q]]`` over the Gaussian
rationals with ``0 <= E <= I``. `Universe.EffectsGeneral.linear` says that an
additive response is fixed by its values on ``I``, ``diag(1, 0)``,
``(I + X)/2`` and ``(I + Y)/2``. `Universe.EffectsGeneral.state_iff` says
that the nonnegative normalized ones are the rational Bloch ball.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from universe.ring import Gauss, norm_sq


def _exact(value: object) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("expected an exact rational")
    return Fraction(value)


@dataclass(frozen=True)
class Hermitian:
    """The matrix [[p, c], [conj c, q]] with p, q rational and c in Q(i)."""

    p: Fraction
    q: Fraction
    c: Gauss = Gauss()

    def __post_init__(self) -> None:
        object.__setattr__(self, "p", _exact(self.p))
        object.__setattr__(self, "q", _exact(self.q))
        if not isinstance(self.c, Gauss):
            raise TypeError("expected a Gaussian rational off the diagonal")
        object.__setattr__(self, "c", Gauss(_exact(self.c.re), _exact(self.c.im)))

    def __add__(self, other: Hermitian) -> Hermitian:
        return Hermitian(self.p + other.p, self.q + other.q, self.c + other.c)

    def scale(self, s: Fraction) -> Hermitian:
        s = _exact(s)
        return Hermitian(s * self.p, s * self.q, Gauss(s * self.c.re, s * self.c.im))

    def norm_sq(self) -> Fraction:
        """|c|^2, the squared modulus of the off-diagonal entry."""
        return norm_sq(self.c)

    def is_effect(self) -> bool:
        """Universe.EffectsGeneral.Valid: 0 <= E <= I."""
        return (
            0 <= self.p <= 1
            and 0 <= self.q <= 1
            and self.norm_sq() <= self.p * self.q
            and self.norm_sq() <= (1 - self.p) * (1 - self.q)
        )


_HALF = Fraction(1, 2)
UNIT = Hermitian(Fraction(1), Fraction(1))
UP = Hermitian(Fraction(1), Fraction(0))
X_PLUS = Hermitian(_HALF, _HALF, Gauss(_HALF, Fraction(0)))
Y_PLUS = Hermitian(_HALF, _HALF, Gauss(Fraction(0), -_HALF))

Response = Callable[[Hermitian], Fraction]


def linear_response(
    unit: Fraction, up: Fraction, x_plus: Fraction, y_plus: Fraction
) -> Response:
    """Universe.EffectsGeneral.linear: the response with these calibrations.

    No positivity and no normalization are asked of the four values.
    """
    unit, up = _exact(unit), _exact(up)
    x_plus, y_plus = _exact(x_plus), _exact(y_plus)

    def response(effect: Hermitian) -> Fraction:
        if not effect.is_effect():
            raise ValueError("not an effect")
        return (
            effect.p * up
            + effect.q * (unit - up)
            + effect.c.re * (2 * x_plus - unit)
            - effect.c.im * (2 * y_plus - unit)
        )

    return response


def state_response(x: Fraction, y: Fraction, z: Fraction) -> Response:
    """Universe.EffectsGeneral.response: Tr(rho E), rho = (I + xX + yY + zZ)/2."""
    x, y, z = _exact(x), _exact(y), _exact(z)

    def response(effect: Hermitian) -> Fraction:
        if not effect.is_effect():
            raise ValueError("not an effect")
        return (
            (effect.p + effect.q + z * (effect.p - effect.q)) / 2
            + x * effect.c.re
            - y * effect.c.im
        )

    return response


def bloch_vector(response: Response) -> tuple[Fraction, Fraction, Fraction]:
    """The calibration data of a normalized response, as in
    Universe.EffectsGeneral.born."""
    return (
        2 * response(X_PLUS) - 1,
        2 * response(Y_PLUS) - 1,
        2 * response(UP) - 1,
    )


def in_ball(x: Fraction, y: Fraction, z: Fraction) -> bool:
    """The hypothesis of Universe.EffectsGeneral.response_nonneg."""
    return x * x + y * y + z * z <= 1


def boundary_effect(
    x: int | Fraction, y: int | Fraction, z: int | Fraction
) -> Hermitian:
    """The effect used by Universe.EffectsGeneral.bloch_ball.

    It is (I - t (xX + yY + zZ))/2 with t = 2/(1 + r^2). It is an effect for
    every rational vector. The state response on it is (1 - r^2)/(2 (1 + r^2)).
    """
    x, y, z = _exact(x), _exact(y), _exact(z)
    u = 1 / (1 + x * x + y * y + z * z)
    return Hermitian(_HALF - u * z, _HALF + u * z, Gauss(-u * x, u * y))


def rational_effects(denominator: int) -> Iterator[Hermitian]:
    """Every effect whose four coordinates are multiples of 1/denominator."""
    if denominator < 1:
        raise ValueError("denominator must be positive")
    diagonal = [Fraction(k, denominator) for k in range(denominator + 1)]
    offsets = [Fraction(k, denominator) for k in range(-denominator, denominator + 1)]
    for p, q, re, im in product(diagonal, diagonal, offsets, offsets):
        candidate = Hermitian(p, q, Gauss(re, im))
        if candidate.is_effect():
            yield candidate


def additivity_failures(
    response: Response, effects: Iterable[Hermitian]
) -> list[tuple[Hermitian, Hermitian]]:
    """Pairs of effects whose sum is an effect and where additivity fails."""
    pool = list(effects)
    return [
        (a, b)
        for a, b in product(pool, repeat=2)
        if (a + b).is_effect() and response(a + b) != response(a) + response(b)
    ]
