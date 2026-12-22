"""Recompute the exact points from accepted 2.0 research.

The first batch is `research_points`. The second batch has one function per
result: each one recomputes its values from the inputs named here in capital
letters, so that changing an input changes or rejects the certificate line.
"""

from dataclasses import dataclass
from fractions import Fraction as F

from universe import decoder_robustness as decoders
from universe import effects_general as effects
from universe import visibility_optimum as optimal
from universe.identifiability import correlations, phase_encode
from universe.interference import error, overlap, weight
from universe.objectivity import encode, error_weight
from universe.observer_information import information
from universe.ontology import State
from universe.readers import affinity, joint_table
from universe.ring import Gauss, Ring, g, law_ring, norm_sq
from universe.sampling import error_weight as testing_error
from universe.sampling import law, mean
from universe.triple_readers import parity_table
from universe.visibility_bounds import Certificate, Matrix, Term
from universe.visibility_rational_cut import below, threshold_gate

Branches = tuple[tuple[Gauss, ...], tuple[Gauss, ...]]

# Universe.VisibilityBounds.Example: the two branches of the entangled witness.
EXAMPLE: Branches = (
    (g(F(3, 5)), g(), g(), g(F(4, 5))),
    (g(F(4, 5)), g(), g(), g(0, 1) * g(F(3, 5))),
)
# Universe.ResearchPoints.optimumGate: (ω, c) of Universe.VisibilityOptimum.gate.
OPTIMUM_GATE = (g(0, -1), g(F(24, 25)))
# Universe.LeastJointBound.above_62: a rational point of x² + 3z² = 7.
NEAR = (F(82, 31), F(1, 31))
# Universe.ResearchPoints.effectsEffect and its reference Bloch vector.
EFFECT = effects.Hermitian(F(3, 5), F(2, 5), Gauss(F(1, 5), F(-2, 5)))
BLOCH = (F(0), F(-24, 25), F(-7, 25))
# Universe.VisibilityOptimum.obstructed and Universe.ResearchPoints.obstructedGate,
# given as (ω, x, y) of Universe.RationalCut.complete.
OBSTRUCTED: Matrix = (
    (g(F(1, 4), F(1, 4)), g(F(-1, 4))),
    (g(F(1, 4)), g(F(1, 4), F(-1, 4))),
)
OBSTRUCTED_GATE = (g(0, -1), g(0, F(-7, 9)), g(F(4, 9), F(-4, 9)))
OBSTRUCTED_THRESHOLD = F(37, 50)
# Universe.TripleReaders.witness: (word, amplitude, hidden amplitude) for the
# branch 0; the branch 1 has the complementary words.
TRIPLE = (
    ((0, 0, 0), g(F(6, 10), F(3, 10)), g(F(1, 10))),
    ((0, 1, 1), g(F(3, 10), F(3, 10)), g()),
    ((1, 0, 1), g(F(3, 10), F(3, 10)), g()),
    ((1, 1, 0), g(F(3, 10), F(3, 10)), g()),
)
# Universe.DecoderRobustness.sharp_example: laws and compatible gains.
DECODER_TABLE = {False: (F(4, 5), F(1, 5)), True: (F(1, 5), F(4, 5))}
DECODER_GAIN = {False: g(F(2, 5)), True: g(F(2, 5))}


def research_points() -> tuple[dict[str, Gauss], F]:
    # The upper and lower certificates are checked independently by verify.
    a = g(F(3, 5))
    zero, one, imag = g(), g(1), g(0, 1)
    u, v = EXAMPLE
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
        **second_batch(),
    }, result.upper


def near(x: F, z: F) -> Branches:
    """Universe.LeastJointBound.near: bits 0 and 1 are read, bit 2 is not."""
    if x * x + 3 * z * z != 7:
        raise ValueError("expected a rational point of x² + 3z² = 7")
    zero, c = g(), g(F(3, 5))
    u = (g(x / 5, z / 5), c, c, zero, g(z / 5, z / 5), zero, zero, zero)
    v = (c, zero, zero, g(F(4, 5)), zero, zero, zero, zero)
    return u, v


@dataclass(frozen=True)
class Joint:
    """Two readers: the single errors, the squared joint bound and the state."""

    errors: tuple[F, F]
    least: F
    mirrored: F
    bound: F | None
    near: F
    gap: F
    norm: bool


def joint_point() -> Joint:
    x, z = NEAR
    u, v = near(x, z)
    errors = (error(u, v, 1), error(u, v, 2))
    e = errors[0]
    # With one shared outcome the squared affinity (Σ√(PQ))² is the product PQ.
    shared = [p * q for p, q in joint_table(u, v, (1, 2)).values() if p * q]
    least = min(4 * e * e, e * (1 - 2 * e))
    return Joint(
        errors,
        least,
        4 * e * e,
        shared[0] if len(shared) == 1 else None,
        weight(overlap(u, v)),
        F(18, 625) * z * z,
        optimal.two_squares(least) is not None,
    )


@dataclass(frozen=True)
class Effects:
    """A non-diagonal effect: its response and the four calibrations."""

    calibrations: tuple[F, F, F, F]
    response: F
    calibrated: F
    agree: bool
    y_zero: F
    y_one: F


def effects_point() -> Effects:
    state = effects.state_response(*BLOCH)
    four = (effects.UNIT, effects.UP, effects.X_PLUS, effects.Y_PLUS)
    calibrations = (state(four[0]), state(four[1]), state(four[2]), state(four[3]))
    # Universe.EffectsGeneral.three_not_enough: the pair differs on (I + Y)/2 only.
    flat = effects.state_response(F(0), F(0), F(0))
    tilted = effects.state_response(F(0), F(1), F(0))
    return Effects(
        calibrations,
        state(EFFECT),
        effects.linear_response(*calibrations)(EFFECT),
        all(flat(x) == tilted(x) for x in four[:3]),
        flat(effects.Y_PLUS),
        tilted(effects.Y_PLUS),
    )


@dataclass(frozen=True)
class Optimum:
    """Two accessible words: F, δ, the value of a gate and whether it is unitary."""

    frobenius: F
    delta: F | None
    unitary: bool
    value: F
    attained: F | None


def optimum_point() -> Optimum:
    m = optimal.cross(*EXAMPLE, 1)
    w = optimal.gate(m, *OPTIMUM_GATE)
    best = optimal.optimum(m)
    return Optimum(
        optimal.frobenius(m),
        optimal.rational_sqrt(optimal.det_norm(m)),
        optimal.is_unitary(w),
        optimal.visibility_sq(w, m),
        None if best is None else best.value,
    )


@dataclass(frozen=True)
class Obstructed:
    """The obstructed matrix: the bound is not attained, a gate comes close."""

    point: Optimum
    cut: tuple[bool, bool]
    beaten: bool


def obstructed_point() -> Obstructed:
    omega, x, y = OBSTRUCTED_GATE
    # Universe.RationalCut.complete
    w = ((x, -(omega * y.conj())), (y, omega * x.conj()))
    m = OBSTRUCTED
    f, delta = optimal.frobenius(m), optimal.rational_sqrt(optimal.det_norm(m))
    best = optimal.optimum(m)
    point = Optimum(
        f,
        delta,
        optimal.is_unitary(w),
        optimal.visibility_sq(w, m),
        None if best is None else best.value,
    )
    bound = f if delta is None else f + 2 * delta
    witness = threshold_gate(m, OBSTRUCTED_THRESHOLD)
    return Obstructed(
        point,
        (below(m, OBSTRUCTED_THRESHOLD), below(m, bound)),
        witness is not None
        and optimal.visibility_sq(witness, m) > OBSTRUCTED_THRESHOLD,
    )


def triple_state() -> Branches:
    """Universe.TripleReaders.witness: bits 0, 1, 2 are read, bit 3 is hidden."""
    u, v = [g()] * 16, [g()] * 16
    for word, seen, hidden in TRIPLE:
        i = sum(bit << k for k, bit in enumerate(word))
        u[i], u[i | 8] = seen, hidden
        v[7 - i], v[(7 - i) | 8] = seen, hidden
    return tuple(u), tuple(v)


@dataclass(frozen=True)
class Triple:
    """Three readers: overlap, single and joint errors, information, bound."""

    overlap: Gauss
    errors: tuple[F, F, F]
    joint: F
    information: F
    affinity: tuple[F, F]
    law: bool


def triple_point() -> Triple:
    u, v = triple_state()
    table = joint_table(u, v, (1, 2, 4))
    words = {tuple(int(bool(z)) for z in key): m for key, m in table.items()}
    errors = (error(u, v, 1), error(u, v, 2), error(u, v, 4))
    return Triple(
        overlap(u, v),
        errors,
        error(u, v, 7),
        information(table),
        affinity(dict(table.items())),
        words == parity_table(errors[0]),
    )


@dataclass(frozen=True)
class Decoder:
    """A binary decoder: error, information, visibility and its ceiling."""

    error: F
    bayes: F
    information: F
    compatible: bool
    visibility: F
    ceiling: F


def decoder_point() -> Decoder:
    e = decoders.decoder_error(DECODER_TABLE, bool)
    return Decoder(
        e,
        decoders.bayes_error(DECODER_TABLE),
        information(DECODER_TABLE),
        all(norm_sq(DECODER_GAIN[x]) <= p * q for x, (p, q) in DECODER_TABLE.items()),
        norm_sq(sum(DECODER_GAIN.values(), g())),
        decoders.visibility_ceiling(e),
    )


def second_batch() -> dict[str, Gauss]:
    joint, effect, triple, decoder = (
        joint_point(),
        effects_point(),
        triple_point(),
        decoder_point(),
    )
    return {
        "research.joint.least": g(joint.least),
        "research.joint.near": g(joint.near),
        "research.effects.response": g(effect.response),
        "research.effects.y.zero": g(effect.y_zero),
        "research.effects.y.one": g(effect.y_one),
        "research.optimum.value": g(optimum_point().value),
        "research.obstructed.value": g(obstructed_point().point.value),
        "research.triple.overlap": triple.overlap,
        "research.triple.error": g(triple.errors[0]),
        "research.triple.information": g(triple.information),
        "research.decoder.error": g(decoder.error),
        "research.decoder.information": g(decoder.information),
        "research.decoder.visibility": g(decoder.visibility),
    }
