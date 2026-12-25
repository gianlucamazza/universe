"""Rumore correlato su n registri: `Universe.CorrelatedRecords` contro il calcolo."""

from fractions import Fraction as F

import pytest

from universe import kraus_channels
from universe.correlated_records import (
    compatible,
    disagreement,
    ends,
    flip_all,
    independent,
    joint_damp_terms,
    joint_flip_terms,
    law,
    origin,
)
from universe.kraus_channels import (
    affinity_sq,
    apply,
    check_channel,
    copies,
    damp_terms,
    flip_terms,
    gain,
    is_complete,
    is_isometry,
    is_unital,
    outer,
)
from universe.ring import g, norm_sq

RECORDS = (1, 2, 3)
PROBABILITIES = (F(0), F(1, 10), F(1, 5), F(1, 2), F(4, 5), F(1))
AMPLITUDES = (F(0), F(3, 5), F(-4, 5), F(5, 13), F(1))


def _total(table):
    return norm_sq(sum(table, g(0)))


@pytest.mark.parametrize("n", RECORDS)
def test_joint_channels_are_channels(n):
    """`joint_kraus_complete`, `joint_damp_complete`."""
    for p in PROBABILITIES:
        terms = joint_flip_terms(p, n)
        assert check_channel(terms) == 2**n and is_unital(terms)
    for s in AMPLITUDES:
        terms = joint_damp_terms(s, n)
        assert is_complete(terms)
        assert is_unital(terms) == (s * s == 1)


def test_two_records_agree_with_the_first_note():
    for p in PROBABILITIES:
        assert joint_flip_terms(p, 2) == kraus_channels.joint_flip_terms(p)
    for s in AMPLITUDES:
        assert joint_damp_terms(s, 2) == kraus_channels.joint_damp_terms(s)


@pytest.mark.parametrize("n", RECORDS)
def test_joint_flip_laws(n):
    """`flip_copies`, `flip_agreement`."""
    last = 2**n - 1
    for p in PROBABILITIES:
        terms = joint_flip_terms(p, n)
        zero, one = law(terms, False, n), law(terms, True, n)
        if n == 1:
            assert zero == (1 - p, p) and one == (p, 1 - p)
            continue
        assert zero[0] == 1 - p and zero[last] == p
        assert one[0] == p and one[last] == 1 - p
        assert disagreement(zero) == disagreement(one) == 0


@pytest.mark.parametrize("n", (2, 3))
def test_independent_flips_disagree(n):
    """`flip_disagreement`: un solo registro scambiato ha p (1 − p)ⁿ⁻¹."""
    for p in PROBABILITIES:
        table = law(independent(flip_terms(p), n), False, n)
        assert table[2 ** (n - 1)] == p * (1 - p) ** (n - 1)
        assert disagreement(table) == 1 - (1 - p) ** n - p**n


@pytest.mark.parametrize("n", RECORDS)
def test_joint_flip_ceiling_does_not_fall(n):
    """`flip_ceiling`: il tetto di lettura è 4p(1 − p) per ogni n."""
    for p in PROBABILITIES:
        terms = joint_flip_terms(p, n)
        ceiling = affinity_sq(law(terms, False, n), law(terms, True, n))
        if ceiling is not None:
            assert ceiling == 4 * p * (1 - p)


@pytest.mark.parametrize("n", (2, 3))
def test_product_ceiling_fails_for_every_count(n):
    """`flip_attained`, `flip_sharp`, `flip_sharp_point`."""
    for a, b in ((1, 2), (1, 3), (2, 3), (3, 4), (2, 1)):
        p = F(a * a, a * a + b * b)
        s = F(a * b, a * a + b * b)
        assert s * s == p * (1 - p)
        joint = joint_flip_terms(p, n)
        table = ends(n, s)
        assert compatible(table, law(joint, False, n), law(joint, True, n))
        assert _total(table) == 4 * p * (1 - p)
        free = independent(flip_terms(p), n)
        product = (4 * p * (1 - p)) ** n
        assert affinity_sq(law(free, False, n), law(free, True, n)) == product
        assert product < _total(table)
        # Lo stesso guadagno non è compatibile con le leggi indipendenti.
        assert not compatible(table, law(free, False, n), law(free, True, n))
    assert _total(ends(n, F(2, 5))) == F(16, 25) > F(16, 25) ** n


def test_product_ceiling_holds_at_the_excluded_points():
    """Le ipotesi di `flip_sharp` servono: a p = 1/2 e a p = 0 i due tetti
    coincidono."""
    for n in (2, 3):
        assert (4 * F(1, 2) * F(1, 2)) ** n == 4 * F(1, 2) * F(1, 2)
        assert (4 * F(0) * F(1)) ** n == 4 * F(0) * F(1)


@pytest.mark.parametrize("n", RECORDS)
def test_joint_flip_recovery(n):
    """`flip_recovery`: X ⊗ … ⊗ X recupera tutto."""
    block = outer(copies(False, n), copies(True, n))
    gate = flip_all(n)
    assert is_isometry(gate)
    for p in PROBABILITIES:
        assert gain(gate, apply(joint_flip_terms(p, n), block)) == g(1)


@pytest.mark.parametrize("n", RECORDS)
def test_joint_damp_laws(n):
    """`damp_copies`, `damp_agreement`."""
    last = 2**n - 1
    for s in AMPLITUDES:
        terms = joint_damp_terms(s, n)
        zero, one = law(terms, False, n), law(terms, True, n)
        assert zero[0] == 1 and sum(zero) == 1
        assert one[0] == 1 - s * s and one[last] == s * s
        if n > 1:
            assert disagreement(zero) == disagreement(one) == 0


@pytest.mark.parametrize("n", (2, 3))
def test_joint_damp_against_independent(n):
    """`damp_disagreement`, `damp_ceiling`, `damp_attained`, `damp_sharp`."""
    for s, t in ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(-4, 5), F(3, 5))):
        assert t * t == 1 - s * s
        joint = joint_damp_terms(s, n)
        table = origin(n, t)
        assert compatible(table, law(joint, False, n), law(joint, True, n))
        assert _total(table) == 1 - s * s
        assert affinity_sq(law(joint, False, n), law(joint, True, n)) == 1 - s * s
        free = independent(damp_terms(s), n)
        one = law(free, True, n)
        assert one[2 ** (n - 1) - 1] == (1 - s * s) * (s * s) ** (n - 1)
        product = (1 - s * s) ** n
        assert affinity_sq(law(free, False, n), one) == product < _total(table)
        assert not compatible(table, law(free, False, n), one)
    assert _total(origin(n, F(4, 5))) == F(16, 25) > F(16, 25) ** n


def test_four_records():
    """Gli stessi enunciati su quattro registri, in un punto per canale."""
    p, s = F(1, 5), F(3, 5)
    flip, damp = joint_flip_terms(p, 4), joint_damp_terms(s, 4)
    assert check_channel(flip) == 16 and is_complete(damp)
    zero, one = law(flip, False, 4), law(flip, True, 4)
    assert (zero[0], zero[15], one[0], one[15]) == (1 - p, p, p, 1 - p)
    assert disagreement(zero) == disagreement(one) == 0
    assert compatible(ends(4, F(2, 5)), zero, one)
    assert _total(ends(4, F(2, 5))) == F(16, 25) > F(16, 25) ** 4
    zero, one = law(damp, False, 4), law(damp, True, 4)
    assert (zero[0], one[0], one[15]) == (1, 1 - s * s, s * s)
    assert disagreement(one) == 0 and compatible(origin(4, F(4, 5)), zero, one)
    block = outer(copies(False, 4), copies(True, 4))
    assert gain(flip_all(4), apply(flip, block)) == g(1)


def test_inputs_are_checked():
    with pytest.raises(ValueError):
        joint_flip_terms(F(1, 5), 0)
    with pytest.raises(ValueError):
        joint_flip_terms(F(6, 5), 2)
    with pytest.raises(TypeError):
        joint_flip_terms(0.2, 2)
    with pytest.raises(ValueError):
        joint_damp_terms(F(6, 5), 2)
    with pytest.raises(ValueError):
        independent(flip_terms(F(1, 5)), 0)
    with pytest.raises(ValueError):
        compatible(ends(2, F(1, 2)), (F(1),), (F(1),))
    with pytest.raises(TypeError):
        ends(2, 0.5)
