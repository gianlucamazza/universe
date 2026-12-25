import random
from fractions import Fraction as F

import pytest

from universe import collective_copies as cc
from universe import collective_joint as cj
from universe import collective_measurements as cm
from universe import collective_tightness as ct
from universe.ring import Gauss, g, norm_sq

# Unequal moduli, a pure state against a mixed one, the centre, identical states.
PAIRS = [
    (g(1), g(0)),
    (g(0), g(1)),
    (g(F(3, 5)), g(0)),
    (g(0), g(0)),
    (g(F(3, 5)), g(F(3, 5))),
    (g(1), g(F(7, 8))),
    (g(0, 1), g(F(1, 2), F(-1, 3))),
    (g(F(3, 4), F(1, 4)), g(F(-1, 5), F(2, 5))),
    (g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13))),
    (g(F(1, 4)), g(F(-3, 5), F(1, 5))),
    (g(F(1, 2)), g(F(1, 3))),
]
REALS = [
    (F(3, 5), F(-3, 5)),
    (F(3, 5), F(1, 5)),
    (F(1), F(0)),
    (F(1, 2), F(1, 2)),
    (F(0), F(0)),
    (F(-1, 3), F(1)),
]


def _random_gauss(rng: random.Random) -> Gauss:
    return g(F(rng.randint(-6, 6), rng.randint(1, 4)), F(rng.randint(-6, 6), 3))


def _random_vector(rng: random.Random, size: int) -> cm.Vector:
    while True:
        x = tuple(_random_gauss(rng) for _ in range(size))
        if any(not entry.is_zero() for entry in x):
            return x


def _random_effect(rng: random.Random, size: int) -> cm.Matrix:
    vectors = [_random_vector(rng, size) for _ in range(rng.randint(1, 3))]
    return cm.average(vectors, F(rng.randint(0, 8), 8))


def _random_definite(rng: random.Random, size: int) -> cm.Matrix:
    vectors = [_random_vector(rng, size) for _ in range(rng.randint(1, 3))]
    shift = cm.smul(F(1, rng.randint(1, 5)), cm.identity(size))
    return cm.add(cm.smul(F(rng.randint(1, 9)), cm.average(vectors)), shift)


def _multipliers(a: Gauss, b: Gauss) -> list[F]:
    grid = [F(0), F(1, 3), F(1), F(5, 4), F(3), ct.best_multiplier(a, b, 64)]
    return [lam for lam in grid if ct.slack(a, b, lam) >= 0]


def _trace_product(left: cm.Matrix, right: cm.Matrix) -> F:
    return cj.trace(cc.matmul(left, right))


# The certificate against the fidelity.


def test_alberti_agrees_with_the_matrix_inverse():
    rng = random.Random(910)
    for a, b in PAIRS:
        for _ in range(4):
            s = _random_definite(rng, 2)
            assert cj.is_definite(s) and cm.is_positive(s)
            oracle = _trace_product(cm.qubit(a), s) * _trace_product(
                cm.qubit(b), cj.inverse(s)
            )
            assert cj.alberti(a, b, s) == oracle


def test_certificate_is_below_alberti_everywhere():
    rng = random.Random(911)
    for a, b in PAIRS:
        for lam in _multipliers(a, b):
            f = ct.certified_fidelity(a, b, lam)
            for _ in range(6):
                assert f <= cj.alberti(a, b, _random_definite(rng, 2))


def test_certificate_operator_values():
    for a, b in PAIRS:
        for lam in (F(0), F(1, 3), F(1), F(5, 4), F(3), F(-1, 2)):
            left, rest = cj.certificate_alberti(a, b, lam)
            # The identities need no hypothesis on the multiplier.
            assert left == (1 + ct.overlap(a, b) + lam * (1 - norm_sq(a))) / 2
            assert rest == ct.slack(a, b, lam)
    # Zero slack: the functional equals f on the certificate, so f is the fidelity.
    a, b, lam = g(F(3, 5)), g(0), F(5, 4)
    assert ct.slack(a, b, lam) == 0
    s = ct.certificate(a, b, lam)
    assert cj.determinant(s) == F(9, 8)
    assert cj.alberti(a, b, s) == ct.certified_fidelity(a, b, lam) == F(9, 10)


def test_rational_cuts_bracket_the_alberti_infimum():
    rng = random.Random(912)
    for a, b in PAIRS:
        lower, upper = cj.root_cuts(a, b, 60)
        radicand = (1 - norm_sq(a)) * (1 - norm_sq(b))
        assert lower * lower <= radicand <= upper * upper
        # Every certificate value is below the upper cut of the closed form.
        for lam in _multipliers(a, b):
            assert ct.certified_fidelity(a, b, lam) <= cj.cut_value(a, b, upper)
        # The lower cut is below Alberti's functional at every S.
        for _ in range(4):
            s = _random_definite(rng, 2)
            assert cj.cut_value(a, b, lower) <= cj.alberti(a, b, s)
        if norm_sq(a) < 1 and norm_sq(b) < 1:
            # The lower cut is itself a certificate value.
            lam = cj.cut_multiplier(a, b, lower)
            assert ct.certified_fidelity(a, b, lam) == cj.cut_value(a, b, lower)
            # An explicit S comes down to the upper cut.
            s = ct.certificate(a, b, cj.cut_multiplier(a, b, upper))
            assert cj.is_definite(s)
            assert cj.alberti(a, b, s) <= cj.cut_value(a, b, upper)
            assert cj.cut_value(a, b, upper) - cj.cut_value(a, b, lower) <= F(1, 120)
    assert cj.root_cuts(g(F(1, 2)), g(F(1, 3)), 30) == (F(4, 5), F(5, 6))


def test_measured_fidelity_is_an_independent_oracle():
    # Fuchs and Caves: the fidelity of the outcome laws is never below F.
    rng = random.Random(913)
    for a, b in PAIRS:
        lower, _ = cj.root_cuts(a, b, 60)
        value = cj.cut_value(a, b, lower)
        for _ in range(6):
            effect = _random_effect(rng, 2)
            p = cm.trace_product(cm.qubit(a), effect)
            q = cm.trace_product(cm.qubit(b), effect)
            assert ct.classical_fidelity_exceeds(value, p, q)


# Real coherences.


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_likelihood_rule_is_the_joint_optimum(n):
    rng = random.Random(920 + n)
    for s, t in REALS:
        rule = cj.likelihood_rule(s, t)
        effect = cj.x_diagonal(rule, n)
        best = cj.rule_gain(s, t, rule, n)
        rho, sigma = cc.copies(g(s), n), cc.copies(g(t), n)
        assert cm.is_effect(effect)
        assert 1 - cm.error_weight(rho, sigma, effect) == best
        # Independent oracles: the binomial total variation and the projector sum.
        assert best == ct.commuting_optimum(s, t, n)
        assert effect == ct.likelihood_effect(s, t, n)
        for _ in range(3 if n < 4 else 1):
            other = _random_effect(rng, 2**n)
            assert 1 - cm.error_weight(rho, sigma, other) <= best
        # A rule with values in [0, 1] is a randomized rule and cannot win.
        mixed = cj.x_diagonal(lambda word: F(sum(word), max(len(word), 1)), n)
        assert cm.is_effect(mixed)
        assert 1 - cm.error_weight(rho, sigma, mixed) <= best


def test_majority_vote_is_optimal_for_antipodal_states():
    values = {1: F(3, 5), 2: F(3, 5), 3: F(99, 125), 4: F(99, 125), 5: F(2763, 3125)}
    for n, value in values.items():
        assert cj.rule_gain(F(3, 5), F(-3, 5), cj.majority_rule, n) == value
        assert ct.commuting_optimum(F(3, 5), F(-3, 5), n) == value
    for t in (F(0), F(1, 7), F(3, 5), F(1)):
        for n in range(1, 7):
            gain = cj.rule_gain(t, -t, cj.majority_rule, n)
            assert gain == ct.commuting_optimum(t, -t, n)
            assert gain == cj.rule_gain(t, -t, cj.likelihood_rule(t, -t), n)
            # An even extra copy does not help.
            if n % 2 == 0:
                assert gain == cj.rule_gain(t, -t, cj.majority_rule, n - 1)
    # The eight-outcome vote of three copies is the same strategy.
    a = g(F(3, 5))
    rho, sigma = cc.copies(a, 3), cc.copies(-a, 3)
    assert 1 - cc.povm_weight(rho, sigma, cc.vote(3)) == values[3]
    assert (
        1 - cm.error_weight(rho, sigma, cj.x_diagonal(cj.majority_rule, 3))
        == (values[3])
    )
    # The general bound is not attained from three copies on.
    for n in (3, 4, 5):
        assert values[n] ** 2 < cc.joint_bound(a, -a, n)
    assert cj.rule_gain(F(3, 5), F(1, 5), cj.likelihood_rule(F(3, 5), F(1, 5)), 3) == (
        F(37, 125)
    )


# Correlated copies.


def _normalized(terms):
    rho, sigma = cj.ensemble_states(terms)
    return (
        cm.smul(1 / cj.trace(rho), rho),
        cm.smul(1 / cj.trace(sigma), sigma),
    )


def _check_bound(terms, rng, size, trials=6):
    rho, sigma = _normalized(terms)
    bound = cj.correlated_bound(terms)
    block = cj.coupling_block(terms)
    assert cm.is_positive(block) and cm.is_positive(rho) and cm.is_positive(sigma)
    fidelity = 1 - bound
    for _ in range(trials):
        effect = _random_effect(rng, size)
        p, q = cm.trace_product(rho, effect), cm.trace_product(sigma, effect)
        assert (p - q) ** 2 <= bound
        # Independent oracles: the measured fidelity, then Alberti's functional.
        assert ct.classical_fidelity_exceeds(fidelity, p, q)
        s = _random_definite(rng, size)
        assert fidelity <= _trace_product(rho, s) * _trace_product(sigma, cj.inverse(s))
    return rho, sigma, bound


def test_entangled_pairs_with_the_same_marginals():
    rng = random.Random(930)
    a = g(F(3, 5))
    twin, anti, flip = (cm.projector(x) for x in (cj.TWIN, cj.ANTI, cj.FLIP))
    assert cm.partial_traces(twin) == (cm.qubit(a), cm.qubit(a))
    assert cm.partial_traces(anti) == (cm.qubit(-a), cm.qubit(-a))
    assert cm.partial_traces(flip) == (cm.qubit(-a), cm.qubit(-a))
    # Orthogonal pair: the joint bound is 1 and is attained.
    rho, sigma, bound = _check_bound([(F(1), cj.TWIN, cj.ANTI)], rng, 4)
    assert (rho, sigma) == (twin, anti)
    assert bound == cj.pure_bound(cj.TWIN, cj.ANTI) == 1
    assert cm.error_weight(rho, sigma, twin) == 0
    # The bounds for independent copies with these marginals fail here.
    assert cm.collective_bound(a, -a) == F(9, 25) < ct.unequal_bound(a, -a, 2) < 1
    # Overlap 4/5: the joint bound is 9/25, attained by |++><++|.
    rho, sigma, bound = _check_bound([(F(1), cj.TWIN, cj.FLIP)], rng, 4)
    assert bound == cj.pure_bound(cj.TWIN, cj.FLIP) == F(9, 25)
    plus = cm.projector((g(1),) * 4)
    assert cm.trace_product(rho, plus) == F(4, 5)
    assert cm.trace_product(sigma, plus) == F(1, 5)
    assert (1 - cm.error_weight(rho, sigma, plus)) ** 2 == bound


def test_product_case_is_recovered():
    rng = random.Random(931)
    for a, b in PAIRS[:8]:
        for lam in _multipliers(a, b)[:3]:
            f = ct.certified_fidelity(a, b, lam)
            one = cj.certificate_terms(a, b, lam)
            assert cj.coupling_block(one) == ct.certificate_block(a, b, lam)
            two = cj.tensor_terms(one, one)
            rho, sigma = cj.ensemble_states(two)
            assert rho == cc.copies(a, 2)
            assert sigma == cm.smul(f * f, cc.copies(b, 2))
            assert cj.ensemble_overlap(two) == g(f * f)
            if f > 0:
                assert cj.correlated_bound(two) == ct.fidelity_bound(a, b, 2, lam)
                _check_bound(two, rng, 4, trials=2)


def test_classical_correlation_and_many_outcomes():
    rng = random.Random(932)
    pp, pm, mp, mm = (
        cc.tensor([cc.quadrature_vector(g(1), o1), cc.quadrature_vector(g(1), o2)])
        for o1 in (True, False)
        for o2 in (True, False)
    )
    zero = (g(0),) * 4
    half = tuple(cm.scale(F(1, 2), z) for z in pp)
    # Laws on the X words: (3/5, 1/5, 1/5, 0) against (1/5, 0, 0, 4/5).
    terms = [
        (F(3, 20), pp, half),
        (F(1, 20), pm, zero),
        (F(1, 20), mp, zero),
        (F(1, 80), zero, pp),
        (F(1, 5), zero, mm),
    ]
    rho, sigma, bound = _check_bound(terms, rng, 4)
    assert cj.trace(rho) == cj.trace(sigma) == 1
    assert cj.ensemble_overlap(terms) == g(F(3, 10)) and bound == F(91, 100)
    # The optimum is the total variation 4/5: the bound holds and is not tight.
    both_minus = cm.projector(mm)
    gain = cm.trace_product(sigma, both_minus) - cm.trace_product(rho, both_minus)
    assert gain == F(4, 5) and gain**2 < bound
    # It is above the bound 369/625 of two independent copies of coherence ±3/5.
    assert gain**2 > ct.unequal_bound(g(F(3, 5)), g(F(-3, 5)), 2)
    # A measurement with three outcomes reduces to its merged effect.
    for _ in range(4):
        effect = _random_effect(rng, 4)
        rest = cm.add(cm.identity(4), cm.smul(F(-1), effect))
        outcomes = [(effect, True), (cm.smul(F(1, 3), rest), False)]
        outcomes.append((cm.smul(F(2, 3), rest), rng.random() < 0.5))
        assert cc.is_povm(outcomes)
        merged = cc.merged(outcomes)
        p, q = cm.trace_product(rho, merged), cm.trace_product(sigma, merged)
        assert (p - q) ** 2 <= bound


def test_zero_and_identical_joint_states():
    rng = random.Random(933)
    x = _random_vector(rng, 4)
    assert cj.pure_bound(x, x) == 0
    assert cj.pure_bound(x, tuple(g(0, 1) * z for z in x)) == 0
    # A term with a zero vector only lowers the overlap.
    rho, sigma, bound = _check_bound([(F(1), x, x), (F(2), x, (g(0),) * 4)], rng, 4)
    assert rho == sigma and 0 < bound < 1


def test_inverse_and_inputs():
    rng = random.Random(934)
    for _ in range(4):
        s = _random_definite(rng, 4)
        assert cc.matmul(s, cj.inverse(s)) == cm.identity(4)
    with pytest.raises(ValueError):
        cj.inverse(cm.projector((g(1), g(1))))
    with pytest.raises(ValueError):
        cj.alberti(g(0), g(0), cj.hermitian(F(1), F(1), g(1)))
    with pytest.raises(ValueError):
        cj.determinant(((g(1), g(0, 1)), (g(0, 1), g(1))))
    with pytest.raises(TypeError):
        cj.hermitian(0.5, F(1), g(0))  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        cj.cut_multiplier(g(1), g(0), F(1))
    with pytest.raises(ValueError):
        cj.cut_multiplier(g(0), g(0), F(-1))
    with pytest.raises(ValueError):
        cj.correlated_bound([])
    with pytest.raises(ValueError):
        cj.correlated_bound([(F(-1), (g(1),), (g(1),))])
    with pytest.raises(ValueError):
        cj.correlated_bound([(F(1), (g(1), g(0)), (g(1),))])
    with pytest.raises(ValueError):
        cj.correlated_bound([(F(1), (g(0),), (g(1),))])
    with pytest.raises(TypeError):
        cj.words(True)
    with pytest.raises(ValueError):
        cj.words(-1)
    with pytest.raises(TypeError):
        cj.rule_gain(F(1), F(0), lambda word: 0.5, 1)  # type: ignore[arg-type,return-value]
