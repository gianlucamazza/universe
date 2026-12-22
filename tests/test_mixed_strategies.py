"""Strategie casuali: una miscela di strategie deterministiche rispetta il limite."""

from collections.abc import Callable
from fractions import Fraction as F
from itertools import product

import pytest

from universe import sampling
from universe.ring import Gauss, g, norm_sq
from universe.sampling import Word

Policy = Callable[[Word], Gauss]
Rule = Callable[[Word], bool]
Strategy = tuple[Policy, Rule]

GAIN = g(F(3, 5))
TILTED = g(F(3, 5), F(4, 5))


def fixed(word: Word) -> Gauss:
    return g(1)


def switching(word: Word) -> Gauss:
    return g(0, 1) if word and word[-1] else g(1)


def tilting(word: Word) -> Gauss:
    return TILTED if sum(word) % 2 else g(0, 1)


def majority(word: Word) -> bool:
    return 2 * sum(word) > len(word)


def minority(word: Word) -> bool:
    return not majority(word)


def first(word: Word) -> bool:
    return bool(word) and word[0]


def last_low(word: Word) -> bool:
    return bool(word) and not word[-1]


def always(word: Word) -> bool:
    return True


def never(word: Word) -> bool:
    return False


POLICIES: tuple[Policy, ...] = (fixed, switching, tilting)
RULES: tuple[Rule, ...] = (majority, minority, first, last_low, always, never)
PAIRS = ((g(1), g(-1)), (g(1), g(0, 1)), (TILTED, g(-1)), (g(0, 1), TILTED))


def laws(policy: Policy, z: Gauss, w: Gauss, n: int):
    p = sampling.adaptive_law(lambda word: sampling.mean(policy(word), GAIN, z), n)
    q = sampling.adaptive_law(lambda word: sampling.mean(policy(word), GAIN, w), n)
    return p, q


def weight(strategy: Strategy, z: Gauss, w: Gauss, n: int) -> F:
    """Peso d'errore di una regola, come `risk`: P dove dice w, Q dove dice z."""
    policy, guess = strategy
    p, q = laws(policy, z, w, n)
    return sum((p[word] if guess(word) else q[word] for word in p), F())


def likelihood(p: dict[Word, F], q: dict[Word, F]) -> Rule:
    return lambda word: p[word] < q[word]


def cap(z: Gauss, w: Gauss, n: int) -> F:
    return 1 - (1 - norm_sq(GAIN) * norm_sq(z - w) / 4) ** n


def mix(lams: tuple[F, ...], weights: list[F]) -> F:
    assert all(lam >= 0 for lam in lams) and sum(lams) == 1
    return sum((lam * x for lam, x in zip(lams, weights, strict=True)), F())


MIXTURES: tuple[tuple[tuple[F, ...], tuple[Strategy, ...]], ...] = (
    ((F(1, 2), F(1, 2)), ((fixed, majority), (fixed, minority))),
    ((F(1, 3), F(2, 3)), ((fixed, first), (switching, last_low))),
    (
        (F(1, 5), F(3, 10), F(1, 2)),
        ((tilting, majority), (switching, never), (fixed, last_low)),
    ),
    (
        (F(1, 4), F(1, 4), F(1, 4), F(1, 4)),
        ((fixed, always), (switching, minority), (tilting, first), (tilting, never)),
    ),
    ((F(0), F(1)), ((fixed, minority), (switching, majority))),
    ((F(7, 100), F(93, 100)), ((switching, first), (tilting, last_low))),
)


def test_deterministic_rules_respect_the_optimum_and_the_bound():
    for (z, w), policy, n in product(PAIRS, POLICIES, range(4)):
        best, bound = sampling.adaptive_phase_budget(policy, GAIN, z, w, n)
        assert bound == cap(z, w, n)
        weights = [weight((policy, rule), z, w, n) for rule in RULES]
        assert all(best <= x <= 2 - best for x in weights)
        assert all((1 - x) ** 2 <= bound for x in weights)
        # Regole opposte hanno pesi che sommano a due: `risk_total`.
        assert weights[0] + weights[1] == weights[4] + weights[5] == 2
        # La regola di verosimiglianza raggiunge il minimo.
        assert weight((policy, likelihood(*laws(policy, z, w, n))), z, w, n) == best


@pytest.mark.parametrize("n", range(5))
def test_mixtures_respect_the_sharp_bound(n):
    for (z, w), (lams, strategies) in product(PAIRS, MIXTURES):
        weights = [weight(strategy, z, w, n) for strategy in strategies]
        mixed = mix(lams, weights)
        # Jensen: il quadrato della media non supera la media dei quadrati.
        assert (1 - mixed) ** 2 <= mix(lams, [(1 - x) ** 2 for x in weights])
        assert (1 - mixed) ** 2 <= cap(z, w, n)
        assert 4 * (1 - mixed) ** 2 <= n * norm_sq(GAIN) * norm_sq(z - w)
        # La miscela non batte la componente migliore.
        assert min(weights) <= mixed <= max(weights)


def test_lean_witness_half_and_half():
    # `MixedStrategies.mixed_example`: regola ottima e opposta, una copia.
    def low(word: Word) -> bool:
        return word == (False,)

    def high(word: Word) -> bool:
        return word == (True,)

    weights = [weight((fixed, rule), g(1), g(-1), 1) for rule in (low, high)]
    assert weights == [F(2, 5), F(8, 5)]
    assert mix((F(1, 2), F(1, 2)), weights) == 1


def test_randomizing_between_optimal_rules_keeps_the_sharp_constant():
    # Due strategie ottime diverse: la miscela resta sul limite, non sotto.
    z, w = g(1), g(-1)
    mirrored = (lambda word: g(-1), lambda word: word == (True,))
    weights = [
        weight((fixed, lambda word: word == (False,)), z, w, 1),
        weight(mirrored, z, w, 1),
    ]
    mixed = mix((F(2, 7), F(5, 7)), weights)
    assert weights == [F(2, 5), F(2, 5)]
    assert (1 - mixed) ** 2 == cap(z, w, 1) == F(9, 25)
