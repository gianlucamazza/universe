"""Regression cases for exact effect APIs, independent of the constructors."""

from fractions import Fraction as F

import pytest

from universe import block_effects as blocks
from universe import collective_measurements as collective
from universe import effects_dimension as effects
from universe.ring import Gauss


@pytest.mark.parametrize("m", [10**8, 10**16, 10**20])
def test_gaussian_psd_rejects_negative_determinant_with_integer_entries(m):
    # det([[m,m+1],[m+1,m+2]]) = -1, even when floating point rounds it to zero.
    a = ((Gauss(m, 0), Gauss(m + 1, 0)), (Gauss(m + 1, 0), Gauss(m + 2, 0)))
    assert not effects.is_psd(a)


@pytest.mark.parametrize("m", [10**8, 10**16, 10**20])
def test_collective_psd_rejects_negative_determinant_with_integer_entries(m):
    a = ((Gauss(m, 0), Gauss(m + 1, 0)), (Gauss(m + 1, 0), Gauss(m + 2, 0)))
    assert not collective.is_positive(a)


@pytest.mark.parametrize("m", [10**8, 10**16, 10**20])
def test_block_psd_rejects_negative_determinant_with_integer_entries(m):
    assert not blocks.is_psd([[m, m + 1], [m + 1, m + 2]])


@pytest.mark.parametrize("bad", [0.5, True])
def test_effect_checks_reject_inexact_gaussian_entries(bad):
    a = ((Gauss(bad, 0),),)
    with pytest.raises(TypeError):
        effects.is_psd(a)


@pytest.mark.parametrize("bad", [0.5, True])
def test_collective_checks_reject_inexact_gaussian_entries(bad):
    with pytest.raises(TypeError):
        collective.is_positive(((Gauss(bad, 0),),))


@pytest.mark.parametrize("bad", [0.5, True])
def test_block_checks_reject_inexact_rational_entries(bad):
    with pytest.raises(TypeError):
        blocks.is_psd([[bad]])


@pytest.mark.parametrize("a", [((Gauss(), Gauss()),), ((),)])
def test_effects_reject_nonsquare_matrix(a):
    with pytest.raises(ValueError):
        effects.is_hermitian(a)


@pytest.mark.parametrize("a", [((Gauss(), Gauss()),), ((),)])
def test_collective_rejects_nonsquare_matrix(a):
    with pytest.raises(ValueError):
        collective.is_hermitian(a)


@pytest.mark.parametrize("a", [[[0, 0]], [[]]])
def test_block_rejects_nonsquare_matrix(a):
    with pytest.raises(ValueError):
        blocks.is_effect(a)


@pytest.mark.parametrize("fn", [effects.zero, effects.identity])
def test_reject_negative_dimension(fn):
    with pytest.raises(ValueError):
        fn(-1)


@pytest.mark.parametrize("k", [-1, 2])
def test_reject_indices_outside_fin(k):
    for fn in (effects.basis, effects.p):
        with pytest.raises(ValueError):
            fn(2, k)
    for fn in (effects.x, effects.y, effects.calibration):
        with pytest.raises(ValueError):
            fn(2, 0, k if k != 0 else 1)
    with pytest.raises(ValueError):
        effects.two(2, k, 0, Gauss())


def test_calibration_cache_does_not_bypass_index_validation():
    effects.p(2, 1)
    effects.x(2, 0, 1)
    effects.y(2, 0, 1)
    for call in (
        lambda: effects.p(2, True),
        lambda: effects.x(2, 0, True),
        lambda: effects.y(2, 0, 1.0),
        lambda: effects.calibration(2, 0, True),
    ):
        with pytest.raises(TypeError):
            call()


def test_calibrate_rejects_negative_dimension():
    with pytest.raises(ValueError):
        effects.calibrate(lambda _: F(0), -1)


def test_calibrate_rejects_inexact_response():
    with pytest.raises(TypeError):
        effects.calibrate(lambda _: 0.5, 1)


def test_integer_parts_stay_rational():
    a = ((Gauss(1, 0), Gauss(1, 0)), (Gauss(1, 0), Gauss(1, 0)))
    assert all(isinstance(weight, F) for weight, _ in effects.parts(a))
    assert effects.combine(effects.parts(a), 2) == a


def test_collective_average_accepts_integer_weight_without_floats():
    a = collective.average([(Gauss(1, 0), Gauss(2, 0))], 1)
    assert a == ((Gauss(F(1, 5)), Gauss(F(2, 5))), (Gauss(F(2, 5)), Gauss(F(4, 5))))
    assert all(isinstance(z.re, F) and isinstance(z.im, F) for row in a for z in row)


def test_effect_scale_rejects_float_component():
    with pytest.raises(TypeError):
        effects.scale(F(1), ((Gauss(0.5, 0),),))


def test_diagonal_calibration_checks_both_indices():
    with pytest.raises(TypeError):
        effects.calibration(2, 0, False)


def test_same_index_checks_type_before_distinctness():
    with pytest.raises(TypeError):
        effects.x(2, 1, True)


def test_integer_cross_matrix_has_exact_optimal_gate():
    from universe.visibility_optimum import optimum

    a = ((Gauss(1, 0), Gauss(0, 0)), (Gauss(0, 0), Gauss(3, 0)))
    best = optimum(a)
    assert best is not None
    assert best.value == 16
    assert best.gate == effects.identity(2)


def test_integer_qubit_acceptance_is_fraction():
    assert type(blocks.accept((0, 0, 1), (1, 0, 0, 0))) is F


def test_collective_trace_rejects_non_square():
    with pytest.raises(ValueError):
        collective.trace_product(((Gauss(), Gauss()),), ((Gauss(),),))


def test_block_response_rejects_dimension_mismatch():
    with pytest.raises(ValueError):
        blocks.response([[0, 0], [0, 0]], [[0]])


def test_arithmetic_criterion_rejects_float_and_bool():
    from universe.visibility_optimum import rational_sqrt, two_squares

    for fn in (rational_sqrt, two_squares):
        for bad in (0.25, True):
            with pytest.raises(TypeError):
                fn(bad)


def test_gate_rejects_inexact_amplitude():
    from universe.visibility_optimum import gate

    with pytest.raises(ValueError):
        gate(effects.identity(2), Gauss(1.0, 0), Gauss(2, 0))
