from fractions import Fraction as F

import pytest

from universe import correlated_records as records
from universe import kraus_channels as kc
from universe.attainment import Status
from universe.channel_optimum import HALVED
from universe.channel_recovery import classify_recovery
from universe.ring import g, norm_sq


def check_optimum(terms, u, v, expected):
    verdict, gate = classify_recovery(terms, u, v)
    assert verdict.status is Status.EXACT_ATTAINABLE
    assert verdict.value == expected
    assert kc.is_isometry(gate)
    block = kc.apply(terms, kc.outer(u, v))
    assert norm_sq(kc.gain(gate, block)) == expected


def test_complex_gate_convention_and_zero_block():
    u = (g(F(3, 5)), g(0, F(4, 5)))
    check_optimum([(F(1), kc.IDENTITY)], u, kc.KET1, 1)
    check_optimum(kc.damp_terms(0), kc.KET0, kc.KET1, 0)


def test_one_copy_obstruction_and_two_copy_attainment():
    verdict, gate = classify_recovery(HALVED, kc.KET0, kc.KET1)
    assert verdict.status is Status.SUPREMUM_ONLY
    assert verdict.value == F(3, 4)
    assert gate is None
    check_optimum(
        records.independent(HALVED, 2),
        kc.copies(False, 2),
        kc.copies(True, 2),
        F(9, 16),
    )


def test_correlated_channels_without_environment_access():
    u, v = kc.copies(False, 2), kc.copies(True, 2)
    check_optimum(records.joint_flip_terms(F(1, 5), 2), u, v, 1)
    check_optimum(records.joint_damp_terms(F(3, 5), 2), u, v, F(9, 25))


def test_reject_invalid_channels_and_branches():
    for terms in ([(F(-1), kc.IDENTITY)], [(F(2), kc.IDENTITY)]):
        with pytest.raises(ValueError):
            classify_recovery(terms, kc.KET0, kc.KET1)
    with pytest.raises(ValueError):
        classify_recovery(HALVED, kc.KET0, (g(), g()))


def test_channel_is_read_once():
    # A container that changes after validation must not change the channel.
    class Changing(list):
        reads = 0

        def __iter__(self):
            self.reads += 1
            return iter([(F(1 if self.reads < 3 else 2), kc.IDENTITY)])

    terms = Changing([(F(1), kc.IDENTITY)])
    verdict, _ = classify_recovery(terms, kc.KET0, kc.KET1)
    assert verdict.value == 1 and terms.reads == 1


def test_reject_scalars_with_their_own_arithmetic():
    class Odd(type(g())):
        def conj(self):
            return self + self

    odd = Odd(F(1), F(0))
    with pytest.raises(TypeError):
        classify_recovery([(F(1), ((odd, g()), (g(), odd)))], kc.KET0, kc.KET1)
    with pytest.raises(TypeError):
        classify_recovery([(F(1), kc.IDENTITY)], (odd, g()), kc.KET1)


def test_low_precision_does_not_exclude_an_attained_optimum():
    terms = kc.flip_terms(F(1, 10**9))
    verdict, gate = classify_recovery(terms, kc.KET0, kc.KET1, bits=(16,))
    assert verdict.status is Status.UNDETERMINED and gate is None
    block = kc.apply(terms, kc.outer(kc.KET0, kc.KET1))
    assert norm_sq(kc.gain(kc.PAULI_X, block)) == 1
    assert verdict.lower <= 1 <= verdict.upper
