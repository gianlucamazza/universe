from fractions import Fraction as F

import pytest

from universe import sampling
from universe.ring import g


def test_antipodal_one_trial_attains_sharp_constant():
    error, cap = sampling.adaptive_phase_budget(
        lambda _: g(1), g(F(3, 5)), g(1), g(-1), 1
    )
    assert error == F(2, 5)
    assert (1 - error) ** 2 == cap == F(9, 25)


def test_same_policy_uses_history_and_exact_multiplicative_budget():
    def choose(word):
        return g(0, 1) if word and word[-1] else g(1)

    error, cap = sampling.adaptive_phase_budget(
        choose, g(F(3, 5)), g(1), g(0, 1), 2
    )
    # Each first outcome has masses 1/5,4/5 under z and 1/2,1/2 under w.
    # The four minima are 1/25, 4/25, 1/10 and 2/5.
    assert error == F(7, 10)
    assert cap == F(819, 2500)
    assert (1 - error) ** 2 <= cap


def test_zero_trials_and_no_signal():
    args = (lambda _: g(1), g(F(3, 5)), g(1), g(-1))
    assert sampling.adaptive_phase_budget(*args, 0) == (F(1), F(0))
    assert sampling.adaptive_phase_budget(
        lambda _: g(1), g(0), g(1), g(-1), 3
    ) == (F(1), F(0))
    with pytest.raises(ValueError):
        sampling.adaptive_phase_budget(*args, -1)


def test_policy_is_evaluated_once_per_reachable_history():
    seen = set()

    def choose(word):
        assert word not in seen
        seen.add(word)
        return g(1)

    error, cap = sampling.adaptive_phase_budget(choose, g(F(3, 5)), g(1), g(-1), 2)
    assert seen == {(), (False,), (True,)}
    assert error == F(2, 5)
    assert cap == F(369, 625)
