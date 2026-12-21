from fractions import Fraction as F
from itertools import product

import pytest

from universe.dynamics import evolution, hamiltonian
from universe.interaction import controlled
from universe.observer import purity
from universe.ontology import Operator, State, tensor_state
from universe.partial_recovery import recovered_system
from universe.qubits import reduce_at
from universe.records import record_state
from universe.ring import Ring, g, qubit_scalars


def probes(r):
    a, b = r.constant(g(F(3, 5))), r.constant(g(F(4, 5)))
    i = r.constant(g(0, 1))
    return [
        Operator.from_rows([[i * a, -b], [b, -i * a]]),
        Operator.from_rows([[b, -a], [a, b]]),
        Operator.from_rows([[i, r.zero()], [r.zero(), r.one()]]),
        Operator.eye(r, 2),
        Operator.permutation(r, (1, 0)),
    ]


def apply_controlled(state, gate, k, n):
    # Gather |00>, |01>, |10>, |11> for the system and target k.
    control, target = 1 << n, 1 << (n - 1 - k)
    result = list(state.amplitudes)
    for i in range(control):
        if i & target:
            continue
        indices = (i, i + target, i + control, i + control + target)
        block = State(tuple(state.amplitudes[j] for j in indices))
        for j, value in zip(indices, gate.apply(block).amplitudes, strict=True):
            result[j] = value
    return State(tuple(result))


def test_every_mask_against_explicit_controlled_gates():
    r = Ring(())
    psi = State((r.constant(g(F(3, 5))), r.constant(g(0, -F(4, 5)))))
    idle = State((r.one(), r.zero()))
    for n in range(6):
        gates = probes(r)[:n]
        # Independent oracle on all 2^(n+1) amplitudes. Keep restored probes.
        circuit = [controlled(u) for u in gates]
        fresh = psi
        for _ in gates:
            fresh = tensor_state(fresh, idle)
        written = fresh
        for k, gate in enumerate(circuit):
            written = apply_controlled(written, gate, k, n)
        assert written == record_state(psi, [u.apply(idle) for u in gates])
        for access in product([False, True], repeat=n):
            state = written
            for k in reversed(range(n)):
                if access[k]:
                    state = apply_controlled(state, circuit[k].dagger(), k, n)
            actual = recovered_system(psi, gates, access)
            assert actual == reduce_at(state, 0)
            if all(access):
                assert state == fresh
            if n == 5 and not access[-1]:
                assert actual.rows[0][1].is_zero()
            p, z = actual.rows[0]
            q = actual.rows[1][1]
            assert (
                purity(actual)
                == p**2 + q**2 + z.modulus_squared() + z.modulus_squared()
            )


def test_symbolic_control_and_adjoint():
    s = qubit_scalars()
    psi = State((s.ring.complex_var("a"), s.ring.complex_var("b")))
    joint = tensor_state(psi, State((s.one, s.zero)))
    u = evolution(s, hamiltonian(s))
    gate = controlled(u)
    written = gate.apply(joint)
    for undo in [False, True]:
        expected = reduce_at(gate.dagger().apply(written) if undo else written, 0)
        rho = recovered_system(psi, [u], [undo])
        for i, j in product(range(2), repeat=2):
            assert (expected.rows[i][j] - rho.rows[i][j]).certification() is None


def test_invalid_recovery():
    r = Ring(())
    psi = State((r.one(), r.zero()))
    projector = Operator.from_rows([[r.one(), r.zero()], [r.zero(), r.zero()]])
    gate = probes(r)[0]
    for gates, access in [
        ([gate], []),
        ([], [False]),
        ([gate], [1]),
        ([Operator.eye(Ring(()), 2)], [False]),
        ([Operator.eye(r, 3)], [False]),
        ([projector], [True]),
        ([projector], [False]),
    ]:
        with pytest.raises(ValueError):
            recovered_system(psi, gates, access)
    with pytest.raises(ValueError):
        recovered_system(State((r.one(),)), [], [])
