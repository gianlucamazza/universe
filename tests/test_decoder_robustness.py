"""Exact controls for robust branch decoders and phase limits."""

from fractions import Fraction as F
from itertools import product

import pytest

from universe.decoder_robustness import (
    bayes_error,
    decoder_error,
    mix_table,
    noisy_parity_table,
    parity,
    sample_lower_bound,
    visibility_ceiling,
)
from universe.observer_information import information


def test_exhaustive_ternary_laws():
    # 28 normalized ternary laws of denominator 6; 8 decoders per pair.
    laws = [(F(a, 6), F(b, 6), F(6 - a - b, 6)) for a in range(7) for b in range(7 - a)]
    for p, q in product(laws, repeat=2):
        table = dict(enumerate(zip(p, q, strict=True)))
        i = information(table)
        optimal = bayes_error(table)
        for bits in product((False, True), repeat=3):
            e = decoder_error(table, bits.__getitem__)
            assert optimal <= e
            assert (1 - 2 * e) ** 2 <= i
            assert 1 - i <= visibility_ceiling(e)


def test_mixing_exact_even_when_the_original_laws_overlap():
    laws = [(F(a, 4), F(b, 4), F(4 - a - b, 4)) for a in range(5) for b in range(5 - a)]
    for p, q in product(laws, repeat=2):
        table = dict(enumerate(zip(p, q, strict=True)))
        i = information(table)
        for delta in (F(0), F(1, 7), F(1, 2), F(3, 4), F(1)):
            mixed = mix_table(table, delta)
            assert information(mixed) == (1 - 2 * delta) ** 2 * i
            for bits in product((False, True), repeat=3):
                d = bits.__getitem__
                assert decoder_error(mixed, d) == delta + (
                    1 - 2 * delta
                ) * decoder_error(table, d)


@pytest.mark.parametrize("readers", [3, 4, 6])
def test_noisy_parity_fixed_marginals_and_sharp_ceiling(readers):
    # All 283 (e, delta) choices for each reader count, denominators <= 16.
    for denominator in range(2, 17):
        for a in range(denominator // 2 + 1):
            for b in range(a + 1):
                e, delta = F(a, denominator), F(b, denominator)
                table = noisy_parity_table(e, delta, readers)
                assert decoder_error(table, parity) == bayes_error(table) == delta
                assert information(table) == (1 - 2 * delta) ** 2
                for j in range(readers):
                    assert sum(p for word, (p, _) in table.items() if word[j]) == e
                    assert sum(q for word, (_, q) in table.items() if not word[j]) == e
                # Proportional conditional distributions on each parity class.
                # This certifies exact B² = 4 delta(1-delta) without floating roots.
                for word, (p, q) in table.items():
                    if parity(word):
                        assert (1 - delta) * p == delta * q
                    else:
                        assert (1 - delta) * q == delta * p


def test_rational_compatible_gain_saturates():
    # r=2/5, delta=1/5; this witnesses compatible gains, not a physical gate.
    delta, root = F(1, 5), F(2, 5)
    for e in (delta, F(9, 25), F(1, 2)):
        table = noisy_parity_table(e, delta)
        gains = [root * (p + q) for p, q in table.values()]
        assert all(
            g * g == p * q for g, (p, q) in zip(gains, table.values(), strict=True)
        )
        assert sum(gains) ** 2 == visibility_ceiling(delta)


def test_correlations_not_marginals_control_visibility():
    e = F(9, 25)
    perfect = noisy_parity_table(e, 0)
    noisy = noisy_parity_table(e, F(1, 100))
    copies = {(0, 0, 0): (1 - e, e), (1, 1, 1): (e, 1 - e)}
    assert [bayes_error(t) for t in (perfect, noisy, copies)] == [0, F(1, 100), e]
    assert [visibility_ceiling(bayes_error(t)) for t in (perfect, noisy, copies)] == [
        0,
        F(99, 2500),
        F(576, 625),
    ]


def test_sample_lower_bound_and_endpoints():
    assert sample_lower_bound(F(1, 100), F(1, 10), 4) == 17
    assert sample_lower_bound(0, F(1, 10), 4) is None
    assert sample_lower_bound(F(1, 5), F(1, 10), 0) is None
    assert sample_lower_bound(0, F(1, 2), 0) == 0
    assert visibility_ceiling(F(3, 4)) == visibility_ceiling(F(1, 4))


@pytest.mark.parametrize("e,d", [(F(1, 5), F(1, 4)), (-1, 0), (F(3, 4), 0), (0, -1)])
def test_invalid_noise(e, d):
    with pytest.raises(ValueError):
        noisy_parity_table(e, d)


def test_invalid_inputs():
    with pytest.raises(TypeError):
        visibility_ceiling(0.1)
    with pytest.raises(ValueError):
        decoder_error({0: (F(1), F(0))}, bool)
    with pytest.raises(ValueError):
        bayes_error({0: (F(-1), F(1)), 1: (F(2), F(0))})
    with pytest.raises(ValueError):
        noisy_parity_table(0, 0, 2)
    with pytest.raises(ValueError):
        mix_table({0: (F(1), F(1))}, F(3, 2))
    with pytest.raises(ValueError):
        sample_lower_bound(0, F(3, 4), 4)
    with pytest.raises(ValueError):
        sample_lower_bound(0, F(1, 4), 5)
