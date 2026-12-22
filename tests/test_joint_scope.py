"""Converse failures among recovery, local objectivity and identifiability.

Mirrors `Universe.JointScope`. Every number is recomputed here from states,
partial traces and outcome laws; none is copied from the Lean statements.
"""

from fractions import Fraction as F
from itertools import product
from math import comb

import pytest

from universe import collective_measurements as cm
from universe.decoder_robustness import bayes_error, decoder_error, visibility_ceiling
from universe.observer_information import information
from universe.readers import affinity
from universe.record_separation import branches, reduced
from universe.redundancy_count import fragment_error, redundancy, sufficient
from universe.ring import Gauss, g, norm_sq
from universe.sampling import adaptive_phase_budget, coin, error_weight, law
from universe.unknown_gain import decision_weight, joint_law, quadrature

ONE = g(1)
X, Y = g(1), g(0, 1)
DIRECTIONS = [X, Y, g(F(3, 5), F(4, 5)), g(F(-4, 5), F(3, 5)), g(-1), g(0, -1)]


def _overlap(u, v) -> Gauss:
    return sum((u[x].conj() * v[x] for x in u), Gauss())


def _label_information(u, v) -> F:
    return information({x: (norm_sq(u[x]), norm_sq(v[x])) for x in u})


def _policies(n: int):
    """A few shared adaptive policies: fixed axes and outcome-dependent ones."""
    yield lambda word: X
    yield lambda word: Y
    yield lambda word: DIRECTIONS[len(word) % len(DIRECTIONS)]
    yield lambda word: DIRECTIONS[(sum(word) + 2 * len(word)) % len(DIRECTIONS)]
    yield lambda word: X if sum(word) % 2 == 0 else DIRECTIONS[2]


def test_copies_parity_redundancy():
    """`Universe.JointScope.copies_parity_redundancy`."""
    a, b, error = F(4, 5), F(3, 5), F(9, 25)
    seen = {}
    for code, sizes in (("copies", [1, 1, 1]), ("parity", [3])):
        u, v = branches(3, a, b, code)
        seen[code] = (
            _overlap(u, v),
            _label_information(u, v),
            redundancy(sizes, a, b, error),
        )
    assert seen["copies"][:2] == seen["parity"][:2] == (g(F(24, 25)), F(49, 625))
    assert seen["copies"][2] == 3
    assert seen["parity"][2] == 1
    # The readable fragments differ: every bit for copies, only the whole word.
    assert sufficient([1, 1, 1], a, b, error) == list(range(1, 8))
    assert sufficient([3], a, b, error) == [7]
    # Just below the threshold neither encoding has a reading fragment.
    assert redundancy([1, 1, 1], a, b, error - F(1, 10**6)) == 0
    assert redundancy([3], a, b, error - F(1, 10**6)) == 0


@pytest.mark.parametrize("m", [2, 3, 4])
@pytest.mark.parametrize("error", [F(0), F(1, 100), F(49, 100)])
def test_perfect_record_inaccessible(m, error):
    """`Universe.JointScope.perfect_record_inaccessible`."""
    u, v = branches(m, F(1), F(0), "parity")
    assert _overlap(u, v) == Gauss()
    assert _label_information(u, v) == 1
    full = (1 << m) - 1
    assert sufficient([m], F(1), F(0), error) == [full]
    assert redundancy([m], F(1), F(0), error) == 1
    assert fragment_error([m], F(1), F(0), full) == 0
    for mask in range(1, full):
        assert fragment_error([m], F(1), F(0), mask) == F(1, 2)
        keep = tuple(i for i in range(m) if mask >> i & 1)
        assert reduced(u, keep) == reduced(v, keep)


@pytest.mark.parametrize("n", [0, 1, 2, 3, 4])
def test_zero_gain_blind(n):
    """`Universe.JointScope.zero_gain_blind`."""
    phases = [ONE, -ONE, g(0, 1), g(F(3, 5), F(4, 5))]
    for z, w in product(phases, repeat=2):
        for policy in _policies(n):
            weight, bound = adaptive_phase_budget(policy, Gauss(), z, w, n)
            assert weight == 1
            assert bound == 0
    # Joint effects on two copies: the two states are the same matrix.
    rho = cm.pair(Gauss())
    for effect in (cm.identity(4), cm.projector((ONE, ONE, ONE, ONE))):
        assert cm.error_weight(rho, rho, cm.smul(F(1, 4), effect)) == 1


def _binomial_weight(r: F, n: int) -> F:
    """Least error weight of n fixed X trials between the phases 1 and -1."""
    p, q = coin(r, True), coin(r, False)
    return sum(
        (
            comb(n, k) * min(p**k * q ** (n - k), q**k * p ** (n - k))
            for k in range(n + 1)
        ),
        F(),
    )


@pytest.mark.parametrize("r", [F(1, 10), F(1, 3), F(3, 5), F(-1, 7)])
@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_vanishing_gain(r, n):
    """`Universe.JointScope.vanishing_gain`, by enumeration of the laws."""
    for policy in _policies(n):
        weight, _ = adaptive_phase_budget(policy, g(r), ONE, -ONE, n)
        assert (1 - weight) ** 2 <= n * r * r
    # The binomial shortcut agrees with the enumeration for fixed X trials.
    enumerated, _ = adaptive_phase_budget(lambda word: X, g(r), ONE, -ONE, n)
    assert enumerated == _binomial_weight(r, n)


def test_vanishing_gain_point():
    """`Universe.JointScope.vanishing_gain_point`: gain 1/10 and 99 copies."""
    weight = _binomial_weight(F(1, 10), 99)
    assert 0 < weight < 1
    assert (1 - weight) ** 2 <= F(99, 100)
    # The gain is not zero: with enough copies the same strategy does better.
    assert _binomial_weight(F(1, 10), 999) < weight
    # One copy reaches the constant: (1 - W)^2 = r^2.
    assert (1 - _binomial_weight(F(1, 10), 1)) ** 2 == F(1, 100)


@pytest.mark.parametrize("n", [1, 2, 3])
def test_unknown_gain_blind(n):
    """`Universe.JointScope.same_coherence_blind` and `unknown_gain_blind`."""
    pairs = [
        ((g(F(3, 5)), ONE), (g(F(-3, 5)), -ONE)),
        ((g(F(3, 5)), g(0, 1)), (g(0, F(3, 5)), ONE)),
        ((g(F(1, 2), F(1, 2)), g(F(3, 5), F(4, 5))), (g(F(-1, 10), F(7, 10)), ONE)),
    ]
    for (gain, z), (other, w) in pairs:
        assert z != w
        assert norm_sq(gain) == norm_sq(other) > 0
        a, b = gain * z, other * w
        assert a == b
        assert joint_law(a, n) == joint_law(b, n)
        for directions in product(DIRECTIONS[:4], repeat=n):
            assert decision_weight(a, b, directions) == 1
        for c in DIRECTIONS:
            p, q = law([quadrature(c, a)] * n), law([quadrature(c, b)] * n)
            assert p == q
            assert error_weight(p, q) == 1
    # With the gain known the same phases are told apart in one trial.
    weight, _ = adaptive_phase_budget(lambda word: X, g(F(3, 5)), ONE, -ONE, 1)
    assert weight == F(2, 5)


def test_uneven_errors():
    """`Universe.JointScope.uneven_errors`."""
    even = {0: (F(49, 50), F(1, 50)), 1: (F(1, 50), F(49, 50))}
    uneven = {0: (F(1), F(1, 25)), 1: (F(0), F(24, 25))}
    for table in (even, uneven):
        assert sum(p for p, _ in table.values()) == 1
        assert sum(q for _, q in table.values()) == 1
        assert bayes_error(table) == F(1, 50)
        assert decoder_error(table, bool) == F(1, 50)
        for decide in product((False, True), repeat=2):
            assert decoder_error(table, lambda x, d=decide: d[x]) >= F(1, 50)
    ceiling = visibility_ceiling(F(1, 50))
    assert ceiling == F(49, 625)

    low, high = affinity(even)
    assert low == high == F(7, 25)
    assert low * low == ceiling
    assert information(even) == F(576, 625) == 1 - ceiling

    low, high = affinity(uneven)
    assert low == high == F(1, 5)
    assert information(uneven) == F(12, 13)
    assert low * low < 1 - information(uneven) < ceiling
    # Compatible gains: |G(x)|^2 <= P(x) Q(x), so the second outcome gives none.
    assert uneven[1][0] * uneven[1][1] == 0
    assert norm_sq(g(F(1, 5))) == uneven[0][0] * uneven[0][1]


def test_correlated_copies_already_proved():
    """`Universe.CollectiveMeasurements.entangled_copies`, recomputed.

    Two copies whose marginals are the single copies of coherence 3/5 and
    -3/5, yet the joint states are orthogonal: the bound for independent
    copies, (1 - W)^2 <= 9/25, fails.
    """
    plus = cm.projector((g(3), ONE, ONE, g(3)))
    minus = cm.projector((ONE, g(-3), g(-3), ONE))
    a = g(F(3, 5))
    assert cm.partial_traces(plus) == (cm.qubit(a), cm.qubit(a))
    assert cm.partial_traces(minus) == (cm.qubit(-a), cm.qubit(-a))
    weight = cm.error_weight(plus, minus, plus)
    assert weight == 0
    assert (1 - weight) ** 2 > norm_sq(a)
    assert cm.error_weight(cm.pair(a), cm.pair(-a), plus) > 0
