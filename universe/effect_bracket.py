"""Checked bounds on sup Re Tr(D E) over effects, for a Hermitian difference D.

Complex effects attain the supremum. Effects over ℚ(i) need not.

The generator uses rational Newton steps on D². Replay only needs an effect
and a signed rank-one expansion, the inputs to Universe.SpectralCut.cut_bracket.
The convergence argument is a separate mathematical note, outside Lean.
"""

from dataclasses import dataclass
from fractions import Fraction

from universe import effects_dimension as dim
from universe import spectral_cut
from universe.attainment import _inverse, kernel_projector
from universe.visibility_bounds import multiply
from universe.visibility_polar import positive_terms

_HALF = Fraction(1, 2)


@dataclass(frozen=True)
class EffectBracket:
    effect: dim.Matrix
    terms: tuple[tuple[Fraction, dim.Vector], ...]

    def verify(self, difference: dim.Matrix) -> tuple[Fraction, Fraction]:
        """Replay the rational lower and upper witnesses without Newton steps."""
        d = dim.matrix(difference)
        effect = dim.matrix(self.effect)
        terms = spectral_cut.ens(self.terms)
        if not dim.is_effect(effect):
            raise ValueError("invalid lower effect")
        if spectral_cut.op(terms, len(d)) != d:
            raise ValueError("certificate does not reconstruct the difference")
        return dim.trace(d, effect), spectral_cut.bound(terms)


def bracket(difference: dim.Matrix, steps: int) -> EffectBracket:
    """Return a checked bracket after a fixed number of exact iterations.

    For normalized states use D = rho - sigma. The equal-prior error is
    (1 - gain)/2. Start with a few steps as rational bit sizes can double
    per iteration. A strict gap leaves endpoint attainment undecided.
    """
    if type(steps) is not int or steps < 0:
        raise ValueError("expected a nonnegative integer iteration count")
    d = dim.matrix(difference)
    if not dim.is_hermitian(d):
        raise ValueError("expected a Hermitian difference")
    n = len(d)
    radius = max(
        (sum((abs(z.re) + abs(z.im) for z in row), Fraction()) for row in d),
        default=Fraction(),
    )
    if not radius:
        return EffectBracket(dim.zero(n), ())

    # X commutes with D and dominates both signs of D. Its eigenvalue on
    # the kernel halves each step. Remove that slack in the final expansion.
    unit = dim.identity(n)
    x = dim.scale(radius, unit)
    for k in range(steps + 1):
        inv = _inverse(x)
        if inv is None:
            raise ArithmeticError("singular Newton iterate")
        sign = multiply(d, inv)
        if k == steps:
            break
        x = dim.scale(_HALF, dim.add(x, multiply(sign, d)))
        radius *= _HALF

    effect = dim.scale(_HALF, dim.add(unit, sign))
    x = dim.add(x, dim.scale(-radius, kernel_projector(d)))
    positive = dim.scale(_HALF, dim.add(x, d))
    negative = dim.scale(_HALF, dim.add(x, dim.scale(Fraction(-1), d)))
    terms = positive_terms(positive) + tuple(
        (-weight, v) for weight, v in positive_terms(negative)
    )
    result = EffectBracket(effect, terms)
    result.verify(d)
    return result
