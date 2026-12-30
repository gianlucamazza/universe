"""Finite rational witnesses for noncommuting states and joint measurements."""

from dataclasses import replace
from fractions import Fraction as F

import pytest

from universe import collective_copies as copies
from universe import collective_separation as joint
from universe import effects_dimension as dim
from universe import spectral_cut as cut
from universe.effect_bracket import bracket
from universe.ring import g
from universe.visibility_bounds import multiply


def difference(a, b):
    return dim.add(a, dim.scale(F(-1), b))


def test_noncommuting_singular_without_rational_spectrum():
    a, b = cut.op(cut.RHO, 3), cut.op(cut.SIGMA, 3)
    assert multiply(a, b) != multiply(b, a)
    d = difference(a, b)
    previous = None
    for steps in range(5):
        result = bracket(d, steps)
        lo, hi = result.verify(d)
        assert lo == cut.gain(cut.RHO, cut.SIGMA, result.effect)
        assert lo > 0 and lo**2 < 2 < hi**2
        if previous is not None:
            low, high = previous
            assert low <= lo <= hi <= high
            assert 2 * (hi - lo) <= high - low
        previous = lo, hi


def test_collective_cut_between_rational_endpoints():
    a, b = joint.JOINT_A, joint.JOINT_B
    d = difference(copies.copies(a, 3), copies.copies(b, 3))
    result = bracket(d, 6)
    lo, hi = result.verify(d)
    assert lo == joint.gain(a, b, result.effect)
    assert lo > joint.majority_value(F(1, 2))
    assert (8 * lo - 1) ** 2 < 21 < (8 * hi - 1) ** 2
    assert hi - lo < F(1, 1000)


def test_complex_unequal_moduli_and_one_copy_oracle():
    a, b = g(F(3, 5), F(1, 5)), g(F(-1, 3), F(1, 2))
    d = difference(copies.copies(a, 1), copies.copies(b, 1))
    lo, hi = bracket(d, 3).verify(d)
    z = a - b
    assert 4 * lo**2 <= z.re**2 + z.im**2 <= 4 * hi**2
    assert hi - lo < F(1, 1000)


def test_identical_and_exactly_separated():
    zero = dim.zero(2)
    assert bracket(zero, 0).verify(zero) == (0, 0)
    d = difference(dim.p(2, 0), dim.p(2, 1))
    assert bracket(d, 0).verify(d) == (1, 1)


def test_invalid_matrices_and_tampering():
    bad = ((g(), g(1)), (g(), g()))
    with pytest.raises(ValueError):
        bracket(bad, 1)
    for count in (True, -1, 1.0):
        with pytest.raises(ValueError):
            bracket(dim.identity(2), count)
    d = difference(dim.p(2, 0), dim.p(2, 1))
    result = bracket(d, 1)
    # Reconstruction and the upper bound must use the same materialized terms.
    assert replace(result, terms=iter(result.terms)).verify(d) == (1, 1)
    with pytest.raises(ValueError):
        replace(result, effect=d).verify(d)
    with pytest.raises(ValueError):
        replace(result, terms=result.terms[:-1]).verify(d)
    with pytest.raises(ValueError):
        result.verify(dim.zero(2))


def test_three_copies_unequal_moduli_against_binomial_laws():
    # In the X basis the two product laws have biases 4/5 and 1/2.
    # Only outcomes with at least two plus signs contribute positively.
    d = difference(copies.copies(g(F(3, 5)), 3), copies.copies(g(), 3))
    expected = F(4, 5) ** 3 + 3 * F(4, 5) ** 2 * F(1, 5) - F(1, 2)
    lo, hi = bracket(d, 5).verify(d)
    assert lo <= expected <= hi
    assert hi - lo < F(1, 50)


def test_entangled_inputs_with_identical_single_register_marginals():
    # Orthogonal Bell states, using rational weights instead of 1/sqrt(2).
    plus = (g(1), g(), g(), g(1))
    minus = (g(1), g(), g(), g(-1))
    d = cut.op([(F(1, 2), plus), (F(-1, 2), minus)], 4)
    assert bracket(d, 0).verify(d) == (1, 1)
