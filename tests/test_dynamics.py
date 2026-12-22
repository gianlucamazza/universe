"""The certificate and the world share one definition of `H` and `U`."""

from universe import dynamics, proofs
from universe.ring import g, law_ring


def test_pauli_orientation():
    # σx σy = i σz separates Y from −Y; both are Hermitian and square to one.
    law = law_ring()
    x, y, z = dynamics.pauli(law)
    assert x.matmul(y) == z.scale(law.ring.constant(g(0, 1)))


def test_world_and_certificate_use_the_same_definitions():
    law = law_ring()
    generator = dynamics.axis_hamiltonian(law.ring, law.nx, law.ny, law.nz)
    assert dynamics.hamiltonian(law) == generator
    assert dynamics.evolution(law, generator) == dynamics.evolution_cs(
        law.c, law.s, generator
    )
    assert proofs.axis_hamiltonian is dynamics.axis_hamiltonian
    assert proofs.evolution_cs is dynamics.evolution_cs


def test_certificate_notices_the_sign_of_sigma_y(monkeypatch):
    def flipped(ring):
        x, y, z = original(ring)
        return x, y.scale(ring.constant(g(-1))), z

    original = dynamics.pauli_on
    monkeypatch.setattr(dynamics, "pauli_on", flipped)
    failed = [t.name for t in proofs.prove() if not t.holds]
    assert "(n·σ)(m·σ) = (n·m) I + i (n×m)·σ nell'anello libero" in failed
