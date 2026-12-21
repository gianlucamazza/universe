from fractions import Fraction as F
from itertools import product

import pytest

from universe.epistemology import norm_squared
from universe.identifiability import correlations, phase_encode
from universe.ontology import State
from universe.qubits import generic_state, reduce_at
from universe.ring import Ring, g, law_ring


def test_symbolic_phase_invisible_on_either_site():
    law, psi = generic_state(1)
    r = law.ring
    phase = law.c + r.constant(g(0, 1)) * law.s
    output = phase_encode(psi, phase)
    assert (norm_squared(output) - norm_squared(psi)).certification() is None
    reference = phase_encode(psi, r.one())
    for site in (0, 1):
        a, b = reduce_at(output, site), reduce_at(reference, site)
        for i, j in product(range(2), repeat=2):
            assert (a.rows[i][j] - b.rows[i][j]).certification() is None


def test_joint_reconstruction_and_ambiguity_of_xx():
    law = law_ring()
    r = law.ring
    h = r.constant(g(F(1, 2), F(1, 2)))
    psi = State((h, h))
    assert norm_squared(psi).is_one()
    imaginary = r.constant(g(0, 1))
    for phase in (law.c + imaginary * law.s, imaginary, -imaginary, r.one()):
        xx, xy = correlations(law, phase_encode(psi, phase))
        assert (xx + imaginary * xy - phase).certification() is None
    assert correlations(law, phase_encode(psi, imaginary)) == (r.zero(), r.one())
    assert correlations(law, phase_encode(psi, -imaginary)) == (r.zero(), -r.one())
    # Without a coherent input, the same joint settings can lose all phase data.
    basis = State((r.one(), r.zero()))
    assert correlations(law, phase_encode(basis, imaginary)) == (r.zero(), r.zero())


def test_adaptive_local_paths():
    r = Ring(())
    a, b = r.constant(g(F(3, 5))), r.constant(g(0, F(4, 5)))

    def path_weight(phase, path):
        weight = r.one()
        for k, bit in enumerate(path):
            site = sum(path[:k]) % 2
            psi = State((a, b) if site == 0 else (b, a))
            local = reduce_at(phase_encode(psi, phase), site)
            weight = weight * local.rows[bit][bit]
        return weight

    weights = []
    for z in [g(0, 1), g(0, -1), g(F(3, 5), F(4, 5))]:
        phase = r.constant(z)
        row = [path_weight(phase, path) for path in product([0, 1], repeat=4)]
        assert sum(row, r.zero()).is_one()
        weights.append(row)
    assert weights[0] == weights[1] == weights[2]


def test_reject_invalid_phase_and_shape():
    r = Ring(())
    psi = State((r.one(), r.zero()))
    for invalid in [r.zero(), r.constant(g(1, 1)), Ring(()).one()]:
        with pytest.raises(ValueError):
            phase_encode(psi, invalid)
    with pytest.raises(ValueError):
        phase_encode(State((r.one(),)), r.one())
