from fractions import Fraction as F
from itertools import product

import pytest

from universe.ring import g, norm_sq
from universe.sampling import adaptive_law, error_weight, law, mean, score, tail

ONE, IMAG = g(1), g(0, 1)
PHASES = [ONE, IMAG, g(F(3, 5), F(4, 5)), g(F(-5, 13), F(12, 13)), g(F(4, 5), F(-3, 5))]
GAINS = [ONE, g(F(24, 25)), g(0, F(18, 25)), g(F(1, 3), F(1, 3)), g(F(1, 10))]


def test_sample_count_bounds_the_bias_of_every_test():
    for gain, z, w in product(GAINS, PHASES, PHASES):
        budget = norm_sq(gain) * norm_sq(z - w)
        for n in range(1, 6):
            dirs = [PHASES[(i * i + n) % len(PHASES)] for i in range(n)]
            p = law([mean(c, gain, z) for c in dirs])
            q = law([mean(c, gain, w) for c in dirs])
            bias = 1 - error_weight(p, q)
            assert 2 * bias**2 <= n * budget  # Dimostrato in Lean.
            assert 4 * bias**2 <= n * budget  # Dalla fedeltà, non formalizzato.


def test_adaptive_choices_do_not_escape_the_bound():
    gain, z, w = g(F(24, 25)), ONE, g(F(3, 5), F(4, 5))
    budget = norm_sq(gain) * norm_sq(z - w)

    def strategy(phase):
        def choose(word):
            c = PHASES[(1 + sum(word) * 2 + len(word)) % len(PHASES)]
            return mean(c, gain, phase)

        return choose

    for n in range(1, 8):
        bias = 1 - error_weight(
            adaptive_law(strategy(z), n), adaptive_law(strategy(w), n)
        )
        assert 4 * bias**2 <= n * budget


def test_bias_grows_with_samples_and_shrinks_with_the_gain():
    z, w, c = ONE, g(F(3, 5), F(4, 5)), g(F(4, 5), F(-3, 5))
    previous = F(0)
    for n in range(1, 8):
        bias = 1 - error_weight(*(law([mean(c, GAINS[1], x)] * n) for x in (z, w)))
        assert bias >= previous
        previous = bias
    weak = 1 - error_weight(*(law([mean(c, GAINS[4], x)] * 7) for x in (z, w)))
    assert weak < previous


def test_second_moment_and_chebyshev():
    for means in ([F(3, 5)] * 5, [F(0), F(-4, 5), F(1), F(7, 25)], [F(-1)] * 3):
        table = law(means)
        centre = sum(means)
        assert sum(table.values()) == 1
        assert sum(p * (score(w) - centre) for w, p in table.items()) == 0
        variance = sum(p * (score(w) - centre) ** 2 for w, p in table.items())
        assert variance == sum(1 - a * a for a in means)
        for threshold in (F(1, 4), F(1), F(9, 4), F(16)):
            assert threshold * tail(means, threshold) <= variance


def test_phase_estimate_from_two_quadratures():
    # n prove di X e n di Y: stima S/g con S = (media X) + i (media Y).
    z = g(F(3, 5), F(4, 5))
    for gain, n in product(
        [g(F(24, 25)), g(0, F(18, 25)), g(F(1, 3), F(1, 3))], (1, 3, 5)
    ):
        v2 = norm_sq(gain)
        table = law([mean(ONE, gain, z)] * n + [mean(IMAG, gain, z)] * n)
        inverse = gain.conj() * g(1 / v2)
        risk = F(0)
        for word, p in table.items():
            signal = g(F(score(word[:n]), n), F(score(word[n:]), n))
            risk += p * norm_sq(signal * inverse - z)
        assert risk == (2 - v2) / (n * v2)
        for delta2 in (F(1, 4), F(1), F(4)):
            bad = sum(
                p
                for word, p in table.items()
                if norm_sq(
                    g(F(score(word[:n]), n), F(score(word[n:]), n)) * inverse - z
                )
                >= delta2
            )
            assert bad * delta2 * n * v2 <= 2 - v2


def test_core_inequality_on_rational_points():
    for c, gain, z, w in product(PHASES, GAINS, PHASES, PHASES):
        a, b = mean(c, gain, z), mean(c, gain, w)
        assert 4 * (a - b) ** 2 <= norm_sq(gain) * norm_sq(z - w) * (4 - (a + b) ** 2)
        e = c.conj() * gain
        im = (e * (z - w)).im
        mu = z.im * w.re - z.re * w.im
        q = norm_sq(z - w)
        assert (a + b) * q == 2 * mu * im
        assert 4 * mu * mu == (4 - q) * q


def test_reject_invalid_inputs():
    with pytest.raises(ValueError):
        mean(g(2), ONE, ONE)
    with pytest.raises(ValueError):
        mean(ONE, g(2), ONE)
    with pytest.raises(ValueError):
        law([F(2)])
