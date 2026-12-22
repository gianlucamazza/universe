"""Recompute the exact points from accepted 2.0 research.

The first batch is `research_points`. The second and third batches have one
function per result: each one recomputes its values from the inputs named
here in capital letters, so that changing an input changes or rejects the
certificate line.
"""

from collections.abc import Hashable, Mapping
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from typing import TypeVar

from universe import decoder_robustness as decoders
from universe import effects_general as effects
from universe import effects_qutrit as qutrit
from universe import noise_channels as noise
from universe import shapley_readers as shapley
from universe import unequal_readers as unequal
from universe import unknown_gain as gains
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
# Universe.ResearchPoints.twoMixed and twoSpecular: two unequal errors a ≤ b.
TWO_MIXED = (F(2, 9), F(5, 18))
TWO_SPECULAR = (F(4, 25), F(1, 5))
# Universe.ResearchPoints.threeLaw: three unequal errors and the joint error.
THREE_ERRORS = (F(3, 20), F(1, 4), F(9, 20))
THREE_DELTA = F(1, 10)
# Universe.ShapleyReaders.copies_parity: the two masses of one label, and
# Universe.ShapleyReaders.triple_values: the error of the three readers.
SHAPLEY_MASSES = (F(16, 25), F(9, 25))
SHAPLEY_ERROR = F(9, 25)
# Universe.ResearchPoints.gainCoherence and the phase of regression_complex.
GAIN_COHERENCE = g(F(3, 5))
GAIN_PHASE = g(F(3, 5), F(4, 5))
# Universe.ResearchPoints.noise_point: the flip on the register, the ancilla
# that purifies a bit flip, and the flip on each of three registers.
NOISE_FLIP = F(1, 5)
NOISE_ANCILLA = (F(4, 5), F(3, 5))
NOISE_MAJORITY = F(1, 10)
# Universe.EffectsQutrit.sample and flat: the vectors of the two projectors.
QUTRIT_STATE: qutrit.Vector = (g(F(1, 3)), g(0, F(2, 3)), g(F(2, 3)))
QUTRIT_EFFECT: qutrit.Vector = (g(F(1, 3)), g(F(1, 3)), g(F(1, 3)))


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
        **third_batch(),
    }


K = TypeVar("K", bound=Hashable)


def squared_affinity(table: Mapping[K, tuple[F, F]]) -> F | None:
    """(Σ√(PQ))² when it is rational without adjoining roots.

    Either every product PQ is a rational square, or all the nonzero
    products are equal. Otherwise None.
    """
    products = [p * q for p, q in table.values() if p * q]
    roots = [optimal.rational_sqrt(c) for c in products]
    total = F(0)
    for root in roots:
        if root is None:
            break
        total += root
    else:
        return total * total
    if len(set(products)) == 1:
        return len(products) ** 2 * products[0]
    return None


def two_law(a: F, b: F, t: F, branch: bool) -> dict[tuple[bool, bool], F]:
    """Universe.TwoUnequalReaders.law: `t` is the mass of the double error."""
    table = {}
    for x, y in product((False, True), repeat=2):
        if x == branch:
            table[(x, y)] = 1 - a - b + t if y == branch else b - t
        else:
            table[(x, y)] = a - t if y == branch else t
    return table


def two_corner(a: F, b: F, t: F, u: F) -> dict[tuple[bool, bool], tuple[F, F]]:
    p, q = two_law(a, b, t, False), two_law(a, b, u, True)
    if any(mass < 0 for mass in (*p.values(), *q.values())):
        raise ValueError("expected 0 ≤ t, u ≤ a ≤ b ≤ 1/2")
    return {z: (p[z], q[z]) for z in p}


@dataclass(frozen=True)
class TwoUnequal:
    """Two unequal readers: the squared affinity at three corners and inside."""

    specular: F | None
    mixed: F | None
    far: F | None
    least: F | None
    interior: bool


def two_unequal_point(errors: tuple[F, F]) -> TwoUnequal:
    a, b = errors
    if not 0 <= a <= b <= F(1, 2):
        raise ValueError("expected 0 ≤ a ≤ b ≤ 1/2")
    least = squared_affinity(unequal.two_reader_minimum_table(errors))
    # Universe.TwoUnequalReaders.corner_cut: no feasible pair goes below.
    grid = [a * k / 4 for k in range(5)]
    interior = least is not None and all(
        affinity(dict(two_corner(a, b, t, u).items()))[1] ** 2 >= least
        for t in grid
        for u in grid
    )
    return TwoUnequal(
        squared_affinity(two_corner(a, b, F(0), F(0))),
        squared_affinity(two_corner(a, b, F(0), a)),
        squared_affinity(two_corner(a, b, a, a)),
        least,
        interior,
    )


def reader_errors(
    table: Mapping[tuple[int, ...], tuple[F, F]], readers: int
) -> tuple[tuple[F, F], ...]:
    """For each reader, the mass of the wrong bit in each of the two branches."""
    return tuple(
        (
            sum((p for w, (p, _) in table.items() if w[i] == 1), F(0)),
            sum((q for w, (_, q) in table.items() if w[i] == 0), F(0)),
        )
        for i in range(readers)
    )


@dataclass(frozen=True)
class ThreeUnequal:
    """Three unequal readers: disjoint laws, then a fixed joint error."""

    zero_errors: tuple[tuple[F, F], ...]
    zero_affinity: tuple[F, F]
    information: F
    errors: tuple[tuple[F, F], ...]
    error: F
    affinity: F | None


def three_unequal_point() -> ThreeUnequal:
    zero = unequal.zero_table(THREE_ERRORS)
    mixed = unequal.mixed_table(THREE_ERRORS, THREE_DELTA)
    return ThreeUnequal(
        reader_errors(zero, 3),
        affinity(dict(zero.items())),
        information(zero),
        reader_errors(mixed, 3),
        decoders.bayes_error(mixed),
        squared_affinity(mixed),
    )


@dataclass(frozen=True)
class Shapley:
    """Copies and parity: joint information, shares and dividends."""

    joint: tuple[F, F]
    copies: tuple[F, ...]
    parity: tuple[F, ...]
    agree: bool
    redundancy: F
    synergy: F
    triple: tuple[F, ...]
    triple_dividend: F


def shapley_point() -> Shapley:
    everyone = frozenset((0, 1))
    copies = shapley.game(shapley.copies_table(*SHAPLEY_MASSES))
    parity = shapley.game(shapley.parity_pair_table(*SHAPLEY_MASSES))
    triple = shapley.game(parity_table(SHAPLEY_ERROR))
    games = ((copies, 2), (parity, 2), (triple, 3))
    return Shapley(
        (copies(everyone), parity(everyone)),
        tuple(shapley.shapley_by_orders(copies, 2)),
        tuple(shapley.shapley_by_orders(parity, 2)),
        all(
            shapley.shapley_by_orders(v, n)
            == shapley.shapley_by_dividends(v, n)
            == shapley.shapley_by_last_arrival(v, n)
            and sum(shapley.shapley_by_orders(v, n)) == v(frozenset(range(n)))
            for v, n in games
        ),
        shapley.dividends(copies, 2)[everyone],
        shapley.dividends(parity, 2)[everyone],
        tuple(shapley.shapley_by_orders(triple, 3)),
        shapley.dividends(triple, 3)[frozenset((0, 1, 2))],
    )


@dataclass(frozen=True)
class Gain:
    """Unknown gain: enumerated risks, the closed formula, the visibility."""

    risks: tuple[F, F]
    formula: tuple[F, F]
    rotated: tuple[F, F]
    second: F
    visibility: F
    blind: bool


def gain_point() -> Gain:
    a = GAIN_COHERENCE
    turned = a * GAIN_PHASE
    return Gain(
        (gains.enumerated_risk(a, 1), gains.enumerated_risk(a, 2)),
        (gains.risk(a, 1), gains.risk(a, 2)),
        (gains.enumerated_risk(turned, 1), gains.enumerated_risk(turned, 2)),
        gains.enumerated_second_moment(a, 2),
        gains.expected_visibility(a, 2),
        # Universe.UnknownGain.one_copy_blind
        all(norm_sq(gains.amplitude(x, y)) == 2 for x, y in gains.joint_law(a, 1)),
    )


@dataclass(frozen=True)
class Noise:
    """Noise channels on the copy register: recovery factors and ceilings."""

    phase: F
    depolarize: F
    bit: F
    silent: Gauss
    entries: bool
    purified: F
    realized: bool
    ceiling: F
    majority: F
    majority_formula: F
    majority_ceiling: F
    product: F


def noise_point() -> Noise:
    zero, one = (g(1), g()), (g(), g(1))
    cross = noise.outer(zero, one)
    a, b = NOISE_ANCILLA
    flip = b * b
    # The channels as mixtures of unitary conjugations, not by their entries.
    phased = noise.mixture(noise.phase_flip_terms(NOISE_FLIP), cross)
    faded = noise.mixture(noise.depolarize_terms(NOISE_FLIP), cross)
    flipped = noise.mixture(noise.bit_flip_terms(flip), cross)
    u, v = noise.purified_branches(a, b)
    p = noise.flip_law(NOISE_MAJORITY, False, 3)
    q = noise.flip_law(NOISE_MAJORITY, True, 3)
    majority = decoders.decoder_error({w: (p[w], q[w]) for w in p}, noise.majority)
    return Noise(
        norm_sq(noise.gain(noise.PAULI_X, phased)),
        norm_sq(noise.gain(noise.PAULI_X, faded)),
        norm_sq(noise.gain(noise.PAULI_X, flipped)),
        noise.trace(flipped),
        phased == noise.phase_flip(NOISE_FLIP, cross)
        and faded == noise.depolarize(NOISE_FLIP, cross)
        and flipped == noise.bit_flip(flip, cross),
        norm_sq(noise.purified_gain(a, b)),
        noise.trace_ancilla(u, v) == flipped,
        noise.reading_ceiling(min(flip, 1 - flip)),
        majority,
        noise.majority_error(NOISE_MAJORITY),
        decoders.visibility_ceiling(majority),
        noise.independent_ceiling(NOISE_MAJORITY, 3),
    )


@dataclass(frozen=True)
class Qutrit:
    """A qutrit effect: its response and the nine calibrations."""

    calibrations: tuple[F, ...]
    effect: bool
    response: F
    calibrated: F
    density: bool
    agree: bool
    y_mixed: F
    y_tilted: F


def qutrit_point() -> Qutrit:
    state = qutrit.projector(QUTRIT_STATE)
    effect = qutrit.projector(QUTRIT_EFFECT)
    values = qutrit.calibrate(qutrit.trace_response(state))
    # Universe.EffectsQutrit.eight_not_enough: the pair differs on Y12 only.
    third = F(1, 3)
    mixed = qutrit.Hermitian3(third, third, third)
    tilted = qutrit.Hermitian3(third, third, third, c12=g(0, third))
    return Qutrit(
        values,
        effect.is_effect(),
        qutrit.trace_response(state)(effect),
        qutrit.linear_response(values)(effect),
        qutrit.density(values) == state,
        mixed.is_psd()
        and tilted.is_psd()
        and all(
            qutrit.trace(mixed, x) == qutrit.trace(tilted, x)
            for x in qutrit.CALIBRATIONS[:8]
        ),
        qutrit.trace(mixed, qutrit.Y12),
        qutrit.trace(tilted, qutrit.Y12),
    )


def _value(x: F | None) -> F:
    if x is None:
        raise ValueError("expected a rational squared affinity")
    return x


def third_batch() -> dict[str, Gauss]:
    three, shares, gain, channel, effect = (
        three_unequal_point(),
        shapley_point(),
        gain_point(),
        noise_point(),
        qutrit_point(),
    )
    return {
        "research.unequal.two.mixed": g(_value(two_unequal_point(TWO_MIXED).least)),
        "research.unequal.two.specular": g(
            _value(two_unequal_point(TWO_SPECULAR).least)
        ),
        "research.unequal.three.information": g(three.information),
        "research.unequal.three.error": g(three.error),
        "research.unequal.three.affinity": g(_value(three.affinity)),
        "research.shapley.share": g(shares.copies[0]),
        "research.shapley.redundancy": g(shares.redundancy),
        "research.shapley.synergy": g(shares.synergy),
        "research.shapley.triple": g(shares.triple_dividend),
        "research.gain.risk.one": g(gain.risks[0]),
        "research.gain.risk.two": g(gain.risks[1]),
        "research.gain.second": g(gain.second),
        "research.gain.visibility": g(gain.visibility),
        "research.noise.phase": g(channel.phase),
        "research.noise.depolarize": g(channel.depolarize),
        "research.noise.purified": g(channel.purified),
        "research.noise.majority": g(channel.majority),
        "research.qutrit.response": g(effect.response),
        "research.qutrit.y.mixed": g(effect.y_mixed),
        "research.qutrit.y.tilted": g(effect.y_tilted),
    }
