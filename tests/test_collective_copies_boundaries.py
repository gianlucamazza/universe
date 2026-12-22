from fractions import Fraction as F

import pytest

from universe import collective_copies as cc
from universe import collective_measurements as cm
from universe.ring import Gauss, g


@pytest.mark.parametrize("n", [-1, True, 1.0, F(1)])
@pytest.mark.parametrize("func", [cc.joint_bound, cc.linear_bound])
def test_invalid_bound_copy_counts(n, func):
    with pytest.raises((TypeError, ValueError)):
        func(g(F(1, 2)), g(F(-1, 2)), n)


@pytest.mark.parametrize("n", [-1, True, 1.0, F(1)])
def test_invalid_constructor_copy_counts(n):
    with pytest.raises((TypeError, ValueError)):
        cc.copies(g(0), n)
    with pytest.raises((TypeError, ValueError)):
        cc.vote(n)


def test_zero_copies_still_validates_inputs():
    assert cc.copies(g(0), 0) == ((g(1),),)
    assert cc.joint_bound(g(1), g(-1), 0) == cc.linear_bound(g(1), g(-1), 0) == 0
    assert cc.is_povm(cc.vote(0))
    with pytest.raises(ValueError):
        cc.copies(g(2), 0)
    with pytest.raises(ValueError):
        cc.vote(0, g(2))


def test_exact_integer_gaussian_inputs():
    a, b = Gauss(1, 0), Gauss(0, 0)
    k = cc.kappa(a, b)
    assert isinstance(k, F) and k == F(1, 4)
    assert isinstance(cc.linear_bound(a, b, 2), F)
    assert isinstance(cc.joint_bound(a, Gauss(-1, 0), 2), F)


@pytest.mark.parametrize("a", [Gauss(0.5, 0), Gauss(True, 0), 0])
def test_non_exact_coherences_rejected(a):
    for fn in (cc.kappa, cc.stretch, cc.fidelity_block):
        with pytest.raises(TypeError):
            fn(a, g(0))
    with pytest.raises(TypeError):
        cc.copies(a, 0)


@pytest.mark.parametrize(
    "outcomes",
    [
        [((), True)],
        [(cm.identity(3), True)],
        [(cm.identity(2), 1)],
        [(cm.identity(2), True), (cm.identity(1), False)],
        [(((g(1),), (g(0),)), True)],
        [(((Gauss(1.0),),), True)],
        [(((Gauss(True),),), True)],
    ],
)
def test_invalid_povms(outcomes):
    assert not cc.is_povm(outcomes)
    with pytest.raises((ValueError, TypeError)):
        cc.merged(outcomes)
    with pytest.raises((ValueError, TypeError)):
        cc.povm_weight(cm.identity(2), cm.identity(2), outcomes)


def test_indefinite_integer_effect_not_povm():
    # det = -1 but the naive floating-point Schur complement rounds to zero.
    m = 10**20
    a = ((Gauss(m), Gauss(m - 1)), (Gauss(m - 1), Gauss(m - 2)))
    b = cm.add(cm.identity(2), cm.smul(F(-1), a))
    assert not cc.is_povm([(a, True), (b, False)])
    assert cc.is_povm([(((Gauss(1, 0),),), True)])


def test_shape_and_decision_validation():
    with pytest.raises(ValueError):
        cc.matmul(cm.identity(1), cm.identity(2))
    with pytest.raises(TypeError):
        cc.quadrature_vector(g(1), 1)
    with pytest.raises(TypeError):
        cc.merged([(cm.identity(1), True)], 1)
    with pytest.raises(ValueError):
        cc.povm_weight(cm.identity(1), cm.identity(1), [(cm.identity(2), True)])
    with pytest.raises(ValueError):
        cc.best_rule(cm.identity(1), cm.identity(2), [cm.identity(1)])
