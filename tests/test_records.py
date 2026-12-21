from fractions import Fraction

import pytest

from universe.dynamics import evolution, hamiltonian
from universe.interaction import controlled
from universe.observer import reduced
from universe.ontology import Operator, State, tensor_state
from universe.records import record_coherence, record_state
from universe.ring import Ring, g, qubit_scalars


def test_repeated_fresh_probes_against_controlled_gate():
    s = qubit_scalars()
    ring = s.ring
    a, b = ring.complex_var("a"), ring.complex_var("b")
    psi = State((a, b))
    t = ring.constant(g(0, -1)) * s.s
    gate = controlled(Operator.from_rows([[s.c, t], [t, s.c]]))
    explicit = psi
    for n in range(6):
        responses = [State((s.c, t))] * n
        assert record_state(psi, responses) == explicit
        rho = reduced(explicit, 0, 2, 2**n)
        expected = a * b.conj() * s.c**n
        assert record_coherence(psi, responses) == expected
        for row, target in zip(
            rho.rows,
            [(a.modulus_squared(), expected), (expected.conj(), b.modulus_squared())],
            strict=True,
        ):
            for p, q in zip(row, target, strict=True):
                assert (p - q).certification() is None
        if n < 5:
            # Insert the next identical probe immediately after the system.
            half = 2**n
            data = explicit.amplitudes
            zeros = (s.zero,) * half
            fresh = State(data[:half] + zeros + data[half:] + zeros)
            explicit = gate.tensor(Operator.eye(ring, half)).apply(fresh)


def test_complex_heterogeneous_responses_and_perfect_copy():
    s = qubit_scalars()
    psi = State((s.one, s.one))
    idle = State((s.one, s.zero))
    u = evolution(s, hamiltonian(s))
    first = u.apply(idle)
    assert record_state(psi, [first]) == controlled(u).apply(tensor_state(psi, idle))
    phase = s.ring.constant(g(0, Fraction(3, 5)))
    second = State((phase, s.ring.constant(g(Fraction(4, 5)))))
    responses = [first, second]
    joint = record_state(psi, responses)
    assert joint.amplitudes[5] == first.amplitudes[0] * second.amplitudes[1]
    expected = first.amplitudes[0].conj() * phase.conj()
    assert record_coherence(psi, responses) == expected
    assert reduced(joint, 0, 2, 4).rows[0][1] == expected
    perfect = State((s.zero, s.one))
    assert record_coherence(psi, [first, perfect, second]).is_zero()


@pytest.mark.parametrize("function", [record_coherence, record_state])
def test_probe_shape_and_ring(function):
    ring = Ring(())
    pair = State((ring.one(), ring.zero()))
    bad = State((ring.one(),))
    with pytest.raises(ValueError):
        function(bad, [])
    with pytest.raises(ValueError):
        function(pair, [bad])
    with pytest.raises(ValueError):
        function(pair, [State((Ring(()).one(),) * 2)])
