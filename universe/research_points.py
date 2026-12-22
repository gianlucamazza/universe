"""Recompute the first exact points from accepted 2.0 research."""

from fractions import Fraction as F

from universe.identifiability import correlations, phase_encode
from universe.objectivity import encode, error_weight
from universe.ontology import State
from universe.ring import Gauss, Ring, g, law_ring
from universe.sampling import error_weight as testing_error
from universe.sampling import law, mean
from universe.visibility_bounds import Certificate, Term


def research_points() -> tuple[dict[str, Gauss], F]:
    # The upper and lower certificates are checked independently by verify.
    a, b = g(F(3, 5)), g(F(4, 5))
    zero, one, imag = g(), g(1), g(0, 1)
    u, v = (a, zero, zero, b), (b, zero, zero, imag * a)
    gate = ((one, zero), (zero, -imag))
    e, f = (one, zero), (zero, one)
    cert = Certificate(gate, (Term(e, e, F(12, 25)), Term(f, (zero, imag), F(12, 25))))
    result = cert.verify(u, v, 1)
    r = Ring(())
    h = r.constant(g(F(1, 2), F(1, 2)))
    psi = State((h, h))
    copies, parity = encode(psi, "copies"), encode(psi, "parity")
    scalars = law_ring()
    r2 = scalars.ring
    h2 = r2.constant(g(F(1, 2), F(1, 2)))
    balanced = State((h2, h2))

    def signature(z: Gauss) -> Gauss:
        x, y = correlations(scalars, phase_encode(balanced, r2.constant(z)))
        return g(x.evaluate({}).re, y.evaluate({}).re)

    p, q = (law([mean(one, a, z)]) for z in (one, -one))
    return {
        "research.visibility": g(result.lower),
        "research.copies.left": error_weight(copies, "left").evaluate({}),
        "research.parity.left": error_weight(parity, "left").evaluate({}),
        "research.parity.xor": error_weight(parity, "xor").evaluate({}),
        "research.phase.plus": signature(imag),
        "research.phase.minus": signature(-imag),
        "research.samples.error": g(testing_error(p, q)),
    }, result.upper
