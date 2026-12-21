from fractions import Fraction as F

from universe.angle import remainder
from universe.epistemology import born
from universe.interaction import controlled
from universe.observer import cnot, cnot01, cnot12, reduced
from universe.ontology import Operator, State, tensor_state
from universe.ring import Ring, g


def test_remainder():
    phi = F(3, 4)
    r1, r2 = remainder(1, phi), remainder(2, phi)
    assert 2 * abs(phi) <= F(1 + 2, 2)
    assert (r1, r2) == (F(9, 8), F(99, 128))
    assert r2 / r1 == F(11, 16) > F(1, 2)


def test_phase_and_recovery():
    ring = Ring(())
    zero, one = ring.zero(), ring.one()
    psi = State((ring.constant(g(F(3, 5))), ring.constant(g(0, -F(4, 5)))))
    idle = State((one, zero))
    pair = tensor_state(psi, idle)
    minus_i = ring.constant(g(0, -1))
    gate = controlled(Operator.from_rows([[zero, minus_i], [minus_i, zero]]))
    measured = gate.apply(pair)
    ideal = cnot(ring).apply(pair)
    assert measured != ideal and born(measured) == born(ideal)
    assert gate.dagger().apply(measured) == pair
    before = reduced(pair, 0, 2, 2).rows[0][1]
    twice = reduced(gate.apply(measured), 0, 2, 2).rows[0][1]
    assert twice == -before and not before.is_zero()
    friend, copy = cnot01(ring), cnot12(ring)
    triple = tensor_state(pair, idle)
    chain = copy.apply(friend.apply(triple))
    assert reduced(friend.apply(chain), 0, 2, 4).rows[0][1].is_zero()
    assert friend.apply(copy.apply(chain)) == triple
