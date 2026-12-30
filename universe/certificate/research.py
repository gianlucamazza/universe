from __future__ import annotations

from fractions import Fraction

from universe.certificate.batch import batch_theorems
from universe.certificate.model import Checks, Theorem
from universe.certificate.samples import modulus_gauss
from universe.ring import g

RESEARCH_LINES = {
    "visibility_point": "2.0: visibilità entangled ottima 576/625",
    "readers_point": "2.0: copie e parità, errori dei lettori",
    "phase_point": "2.0: le fasi +i e −i sono distinguibili con XX e XY",
    "sample_point": "2.0: errore esatto di una quadratura e limite sui campioni",
    "joint_point": (
        "2.0: due lettori a errore 9/25, limite congiunto minimo 63/625 mai raggiunto"
    ),
    "effects_point": (
        "2.0: quattro calibrazioni fissano la risposta su un effetto non diagonale"
    ),
    "optimum_point": (
        "2.0: ottimo con due parole accessibili, massimo 576/625 raggiunto"
    ),
    "obstructed_point": (
        "2.0: matrice ostruita, estremo 3/4 mai raggiunto e porta a 121/162"
    ),
    "triple_point": (
        "2.0: tre lettori a errore 9/25, limite congiunto zero e informazione uno"
    ),
    "decoder_point": (
        "2.0: decodificatore a errore 1/5, il tetto 4e(1−e) = 16/25 è raggiunto"
    ),
    "two_unequal_point": (
        "2.0: due lettori diseguali, il taglio minimo è 16/81 misto e 16/125 speculare"
    ),
    "three_unequal_point": (
        "2.0: tre lettori diseguali, affinità zero e 9/25 a errore congiunto 1/10"
    ),
    "shapley_point": (
        "2.0: copie e parità, stessa quota di Shapley 49/1250 e dividendi ∓49/625"
    ),
    "gain_point": (
        "2.0: guadagno ignoto, rischi 41/25 e 41/50 e visibilità stimata 9/25"
    ),
    "noise_point": (
        "2.0: canali di rumore, fattori 9/25 e 16/25 e tetto 576/625 raggiunto"
    ),
    "qutrit_point": (
        "2.0: nove calibrazioni fissano la risposta 13/81 su un effetto del qutrit"
    ),
    "maximum_point": (
        "2.0: porta massima allineata sull'esempio, traccia 24/25 e valore 576/625"
    ),
    "polar_point": (
        "2.0: certificato polare, tetto 576/625 raggiunto e 3/4 non è una norma"
    ),
    "collective_point": (
        "2.0: due copie, effetto collettivo a errore 11/16 e limite 25/256 raggiunto"
    ),
    "joint_copies_point": (
        "2.0: tre copie a maggioranza, somma errori 26/125, guadagno² sotto 11529/15625"
    ),
    "tightness_point": (
        "2.0: moduli diversi, infedeltà 1/10; su altra coppia guadagno² 9/16 sotto 3/4"
    ),
    "records_point": (
        "2.0: rumore su due registri, masse 9/100 e 144/625, smorzamento a 16/25"
    ),
    "kraus_point": (
        "2.0: canali di Kraus, flip correlato a 16/25 e rotazione 49/50 contro 1/2"
    ),
    "adaptive_point": (
        "2.0: guadagno ignoto, il rischio della direzione scalata va da 9/5 a 41/50"
    ),
    "blocks_point": (
        "2.0: blocchi contro ogni effetto, errore minimo 72/25 e frammento cieco a 4"
    ),
    "redundancy_point": (
        "2.0: ridondanza dei blocchi (2, 2, 1), zero sotto 9/25, tre da lì e 5 da 1/2"
    ),
    "dimension_point": (
        "2.0: sedici calibrazioni fissano la risposta 1/2 su un effetto di due qubit"
    ),
    "state_point": (
        "2.0: stato normalizzato, la traccia rende la calibrazione diagonale 2/5"
    ),
    "minimal_point": (
        "2.0: due stati di un qubit diversi su una sola calibrazione, 11/20 contro 1/2"
    ),
    "psd_point": (
        "2.0: decisione di positività, pivot −3 rifiutato e pivot singolare 0 ammesso"
    ),
    "realization_point": (
        "2.0: la legge (1/4, 3/4) è realizzata con un bit ancillare e non senza"
    ),
}


def research_theorems() -> list[Theorem]:
    """The research section: closed points of the 2.0 results.

    Every line recomputes its values from `universe.research_points`.
    """
    proven = Checks()

    from universe import research_points as research_module
    from universe.research_points import research_points

    # Representative checked points from accepted 2.0 research. A certificate
    # that verify rejects fails its lines instead of stopping the program.
    try:
        research, upper = research_points()
        joint = research_module.joint_point()
        effect = research_module.effects_point()
        optimum = research_module.optimum_point()
        obstructed = research_module.obstructed_point()
        triple = research_module.triple_point()
        decoder = research_module.decoder_point()
        mixed = research_module.two_unequal_point(research_module.TWO_MIXED)
        specular = research_module.two_unequal_point(research_module.TWO_SPECULAR)
        three = research_module.three_unequal_point()
        shares = research_module.shapley_point()
        gain = research_module.gain_point()
        channel = research_module.noise_point()
        qutrit = research_module.qutrit_point()
        best = research_module.maximum_point()
        certificate = research_module.polar_point()
        pair = research_module.collective_point()
        copies = research_module.joint_copies_point()
        tight = research_module.tightness_point()
        register = research_module.records_point()
        kraus = research_module.kraus_point()
        scaled = research_module.adaptive_point()
        block = research_module.blocks_point()
        count = research_module.redundancy_point()
        two_qubits = research_module.dimension_point()
        normalized = research_module.state_point()
        minimal = research_module.minimal_point()
        psd = research_module.psd_point()
        realized = research_module.realization_point()
    except (ValueError, ArithmeticError) as reason:
        for line in RESEARCH_LINES.values():
            proven.add("Ricerca 2.0", line, False, str(reason))
        proven.extend(batch_theorems())
        return list(proven)
    visibility = research["research.visibility"].re
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["visibility_point"],
        visibility == upper == Fraction(576, 625),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["readers_point"],
        research["research.copies.left"] == g(0)
        and research["research.parity.left"] == g(Fraction(1, 2))
        and research["research.parity.xor"] == g(0),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["phase_point"],
        research["research.phase.plus"] == g(0, 1)
        and research["research.phase.minus"] == g(0, -1),
    )
    sample_error = research["research.samples.error"].re
    # |g|² |z − w|² with g = 3/5, z = 1, w = −1, as in research_points.
    sample_gain = g(Fraction(3, 5))
    separation = g(1) - g(-1)
    sample_bound = (modulus_gauss(sample_gain) * modulus_gauss(separation)).re
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["sample_point"],
        sample_error == Fraction(2, 5) and 4 * (1 - sample_error) ** 2 == sample_bound,
    )
    nine = Fraction(9, 25)
    # Two readers: the bound is the product of the masses of the one shared
    # outcome, it is the least bound of the theorem, and it is not a norm.
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["joint_point"],
        joint.errors == (nine, nine)
        and joint.bound == joint.least == Fraction(63, 625)
        and joint.least < joint.mirrored == Fraction(324, 625)
        and not joint.norm
        and joint.near == joint.least - joint.gap
        and Fraction(62, 625) < joint.near < joint.least,
    )
    # The response Tr(ρE) and the linear formula on the four calibrations.
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["effects_point"],
        effect.calibrations == (Fraction(1), nine, Fraction(1, 2), Fraction(1, 50))
        and effect.response == effect.calibrated == Fraction(11, 125)
        and effect.agree
        and (effect.y_zero, effect.y_one) == (Fraction(1, 2), Fraction(1)),
    )
    # F + 2δ is reached by the explicit gate and by the general construction.
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["optimum_point"],
        optimum.frobenius == Fraction(288, 625)
        and optimum.delta == Fraction(144, 625)
        and optimum.unitary
        and optimum.value == optimum.frobenius + 2 * optimum.delta
        and optimum.value == optimum.attained == upper == Fraction(576, 625),
    )
    # D is a square, F + 2δ = 3/4 is not a norm: a unitary gate stays below.
    blocked = obstructed.point
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["obstructed_point"],
        blocked.frobenius == Fraction(3, 8)
        and blocked.delta == Fraction(3, 16)
        and blocked.attained is None
        and blocked.unitary
        and Fraction(37, 50) < blocked.value == Fraction(121, 162)
        and blocked.value < blocked.frobenius + 2 * blocked.delta == Fraction(3, 4)
        and obstructed.cut == (True, False)
        and obstructed.beaten,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["triple_point"],
        triple.overlap == g(0)
        and triple.errors == (nine, nine, nine)
        and triple.joint == 0
        and triple.law
        and triple.affinity == (Fraction(0), Fraction(0))
        and triple.information == 1,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["decoder_point"],
        decoder.error == decoder.bayes == Fraction(1, 5)
        and decoder.compatible
        and decoder.information == Fraction(9, 25)
        and decoder.visibility == decoder.ceiling == Fraction(16, 25)
        and decoder.visibility == 1 - decoder.information,
    )
    # Two unequal readers: the least squared affinity is at a corner, the
    # mixed one for the first pair of errors and the specular one for the second.
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["two_unequal_point"],
        mixed.least == mixed.mixed == Fraction(16, 81)
        and mixed.specular == Fraction(20, 81)
        and mixed.far == Fraction(52, 81)
        and mixed.interior
        and specular.least == specular.specular == Fraction(16, 125)
        and specular.mixed == Fraction(4, 25)
        and specular.far == Fraction(64, 125)
        and specular.interior,
    )
    # Three unequal readers: disjoint laws with the three errors, then the
    # same errors with joint error δ and squared affinity 4δ(1 − δ).
    unequal = tuple((e, e) for e in (Fraction(3, 20), Fraction(1, 4), nine + nine / 4))
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["three_unequal_point"],
        three.zero_errors == three.errors == unequal
        and three.zero_affinity == (Fraction(0), Fraction(0))
        and three.information == 1
        and three.error == Fraction(1, 10)
        and three.affinity == 4 * three.error * (1 - three.error) == nine,
    )
    share = Fraction(49, 1250)
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["shapley_point"],
        shares.agree
        and shares.joint == (2 * share, 2 * share)
        and shares.copies == shares.parity == (share, share)
        and shares.redundancy == -2 * share
        and shares.synergy == 2 * share
        and shares.triple == (Fraction(1, 3),) * 3
        and shares.triple_dividend == Fraction(8677, 10000),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["gain_point"],
        gain.risks == gain.formula == gain.rotated
        and gain.risks == (Fraction(41, 25), Fraction(41, 50))
        and gain.second == nine + gain.risks[1] == Fraction(59, 50)
        and gain.visibility == nine
        and gain.blind,
    )
    # Phase flip and depolarizing channel scale the recovered coherence, the
    # bit flip does not; unread, it leaves 4p(1 − p), reached by its ancilla.
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["noise_point"],
        channel.entries
        and (channel.phase, channel.depolarize) == (nine, Fraction(16, 25))
        and channel.bit == 1
        and channel.silent == g(0)
        and channel.realized
        and channel.purified == channel.ceiling == Fraction(576, 625)
        and channel.majority == channel.majority_formula == Fraction(7, 250)
        and channel.product == Fraction(729, 15625)
        and channel.product < channel.majority_ceiling == Fraction(1701, 15625),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["qutrit_point"],
        qutrit.calibrations
        == (
            Fraction(1),
            Fraction(1, 9),
            Fraction(4, 9),
            Fraction(5, 18),
            Fraction(1, 2),
            Fraction(1, 2),
            Fraction(5, 18),
            Fraction(4, 9),
            Fraction(0),
        )
        and qutrit.effect
        and qutrit.response == qutrit.calibrated == Fraction(13, 81)
        and qutrit.density
        and qutrit.agree
        and (qutrit.y_mixed, qutrit.y_tilted) == (Fraction(1, 3), Fraction(0)),
    )
    # Modules merged after the release candidate. Each line checks one
    # instance of the general Lean theorem named in the map, not the theorem.
    top = Fraction(576, 625)
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["maximum_point"],
        best.unitary
        and best.gain == g(Fraction(24, 25))
        and best.value == top
        and best.aligned
        and best.attained
        and best.squares,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["polar_point"],
        certificate.factors == (Fraction(1, 2), Fraction(1, 2))
        and certificate.unitary
        and certificate.lower == certificate.upper == top
        and certificate.obstructed == Fraction(3, 4)
        and not certificate.norm,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["collective_point"],
        pair.effect
        and pair.error == pair.adaptive == Fraction(11, 16)
        and (1 - pair.error) ** 2 == pair.bound == Fraction(25, 256)
        and pair.antipodal == Fraction(2, 5)
        and (1 - pair.antipodal) ** 2 == pair.single == nine,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["joint_copies_point"],
        copies.povm
        and copies.vote == Fraction(26, 125)
        and nine < (1 - copies.vote) ** 2 < copies.bound == Fraction(11529, 15625)
        and copies.four_povm
        and copies.four == Fraction(7, 8)
        and (1 - copies.four) ** 2 < copies.single,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["tightness_point"],
        tight.infidelity == Fraction(1, 10)
        and tight.slack == 0
        and tight.loose == tight.formula == Fraction(9, 50)
        and tight.gain == Fraction(9, 16)
        and tight.gain < tight.bound == Fraction(3, 4),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["records_point"],
        register.flip == register.flip_law == Fraction(9, 100)
        and register.damp == register.damp_law == Fraction(144, 625)
        and register.purified == register.ceiling == Fraction(16, 25)
        and register.gate == nine
        and register.during == register.during_law == g(Fraction(1, 10))
        and register.late == g(Fraction(1, 10)),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["kraus_point"],
        kraus.channel
        and kraus.correlated == kraus.ceiling == Fraction(16, 25)
        and kraus.product == Fraction(256, 625)
        and kraus.same_law
        and (kraus.plus, kraus.mixed) == (Fraction(49, 50), Fraction(1, 2))
        and kraus.damp == kraus.best == nine,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["adaptive_point"],
        scaled.risks == scaled.formula == (Fraction(9, 5), Fraction(41, 50))
        and scaled.least
        and not scaled.normalizer
        and scaled.ceiling == Fraction(9, 8),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["blocks_point"],
        block.trace == 4
        and block.error == block.optimum == block.lower == Fraction(72, 25)
        and block.blind == block.blind_error == block.blind_optimum == 4,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["redundancy_point"],
        count.threshold == nine
        and count.counts == count.predicted == (0, count.blocks, count.bits)
        and (count.blocks, count.bits) == (3, 5),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["dimension_point"],
        two_qubits.effect
        and two_qubits.response == two_qubits.calibrated == Fraction(1, 2)
        and two_qubits.density
        and (two_qubits.x, two_qubits.y) == (Fraction(2, 5), Fraction(7, 10)),
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["state_point"],
        normalized.trace == 1
        and normalized.state
        and normalized.diagonal == normalized.measured == Fraction(2, 5)
        and normalized.response == two_qubits.response
        and normalized.bounded,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["minimal_point"],
        minimal.states
        and minimal.agree
        and (minimal.bumped, minimal.flat) == (Fraction(11, 20), Fraction(1, 2))
        and minimal.count == 3,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["psd_point"],
        not psd.indefinite
        and psd.pivot == -3
        and psd.singular
        and psd.singular_pivot == 0
        and not psd.skew
        and psd.state
        and psd.effect,
    )
    proven.add(
        "Ricerca 2.0",
        RESEARCH_LINES["realization_point"],
        realized.masses == realized.law == (Fraction(1, 4), Fraction(3, 4))
        and sum(realized.masses) == 1
        and realized.flat == (True, False),
    )

    proven.extend(batch_theorems())
    return list(proven)
