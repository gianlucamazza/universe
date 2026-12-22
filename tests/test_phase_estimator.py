from fractions import Fraction as F

import pytest

from universe.ring import g


def test_complex_gain_is_inverted_and_axes_are_not_swapped():
    from universe.phase_estimator import estimate

    assert estimate(g(0, F(1, 2)), (True, False), (True, True)) == g(2)


def test_exact_mean_square_risk_and_tail():
    from universe.phase_estimator import estimate, risk

    # A direct enumeration of X/Y for z=1, gain=1 gives X=+1
    # always and either Y sign with probability 1/2.
    assert risk(g(1), g(1), 1) == 1
    assert (estimate(g(1), (True,), (False,)) - g(1)).im == -1
    assert risk(g(0, F(1, 2)), g(1), 2) == F(7, 2)


def test_reject_empty_unequal_or_zero_gain():
    from universe.phase_estimator import estimate, risk

    with pytest.raises(ValueError):
        estimate(g(0), (True,), (True,))
    with pytest.raises(ValueError):
        estimate(g(1), (), ())
    with pytest.raises(ValueError):
        estimate(g(1), (True,), (True, False))
    with pytest.raises(ValueError):
        risk(g(1), g(2), 1)


def test_risk_matches_independent_exact_enumeration():
    from universe.phase_estimator import estimate, risk
    from universe.ring import norm_sq
    from universe.sampling import law, mean

    for gain in (g(F(3, 5)), g(F(1, 3), F(1, 3)), g(0, F(4, 5))):
        for z in (g(1), g(F(3, 5), F(4, 5))):
            for n in (1, 2, 3):
                table = law([mean(g(1), gain, z)] * n + [mean(g(0, 1), gain, z)] * n)
                measured = sum(
                    p * norm_sq(estimate(gain, word[:n], word[n:]) - z)
                    for word, p in table.items()
                )
                assert measured == risk(gain, z, n)
