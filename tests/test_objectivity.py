from fractions import Fraction as F

import pytest

from universe.epistemology import norm_squared
from universe.objectivity import encode, error_weight
from universe.observer import purity, reduced
from universe.ontology import Operator, State, tensor_state
from universe.qubits import cnot_from_0, fanout, generic_state, on_qubit, reduce_at
from universe.ring import Ring, g


def test_two_circuits_same_system_different_decoders():
    _, psi = generic_state(1)
    r = psi.ring
    a, b = psi.amplitudes
    zero = r.zero()
    copies, parity = encode(psi, "copies"), encode(psi, "parity")
    assert copies == fanout(psi, 3)

    # Prepare a balanced left record, then right = left XOR system.
    h = r.constant(g(F(1, 2), F(1, 2)))
    fresh = tensor_state(psi, State((r.one(), zero, zero, zero)))
    u = Operator.from_rows([[h, h], [h, -h]])
    assert u.dagger().matmul(u) == Operator.eye(r, 2)
    balanced = on_qubit(u, 1, 3).apply(fresh)
    entangled = Operator.eye(r, 2).tensor(cnot_from_0(2, 1, r)).apply(balanced)
    assert parity == cnot_from_0(3, 2, r).apply(entangled)

    for state in [copies, parity]:
        assert norm_squared(state) == norm_squared(psi)
        assert reduce_at(state, 0).rows == (
            (a.modulus_squared(), zero),
            (zero, b.modulus_squared()),
        )
    for site in ["left", "right"]:
        assert error_weight(copies, site).is_zero()
        error = error_weight(parity, site)
        assert (error + error - norm_squared(psi)).certification() is None
    assert error_weight(parity, "xor").is_zero()
    assert error_weight(copies, "xor") == b.modulus_squared()


def test_single_fragment_carries_no_branch_information():
    r = Ring(())
    half = r.constant(g(F(1, 2)))
    for bit in (0, 1):
        inputs = [r.zero(), r.zero()]
        inputs[bit] = r.one()
        psi = State(tuple(inputs))
        for kind in ("copies", "parity"):
            joint = encode(psi, kind)
            records = State(joint.amplitudes[4 * bit : 4 * bit + 4])
            for side in (0, 1):
                local = reduced(records, side, 2, 2)
                if kind == "copies":
                    assert local == reduce_at(psi, 0)
                else:
                    assert local == Operator.eye(r, 2).scale(half)


def test_reference_purity_and_invalid_inputs():
    r = Ring(())
    psi = State((r.constant(g(F(3, 5))), r.constant(g(0, -F(4, 5)))))
    for kind in ("copies", "parity"):
        assert purity(reduce_at(encode(psi, kind), 0)) == r.constant(g(F(337, 625)))
    with pytest.raises(ValueError):
        encode(State((r.one(),)), "copies")
    with pytest.raises(ValueError):
        encode(psi, "unknown")
    with pytest.raises(ValueError):
        error_weight(psi, "xor")
    with pytest.raises(ValueError):
        error_weight(encode(psi, "copies"), "unknown")
