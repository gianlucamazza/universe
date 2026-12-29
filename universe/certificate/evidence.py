"""Export the certificate review index as TSV without reading Lean values."""

import csv
import sys

from universe.batch_points import CLAIMS
from universe.certificate.runner import prove
from universe.lean_map import LEAN

# Five auxiliary point lemmas supply inputs to a contracted claim. They do
# not themselves appear in that claim's contract.
SUPPORTS = {
    "Universe.Interaction.point_cnot_sample": "Universe.Interaction.cnot_point",
    "Universe.Observer.point_bell": "Universe.Observer.point_entangled",
    "Universe.Observer.point_cells": "Universe.Epistemology.point_prob0",
    "Universe.Symmetry.point_u_row0": "Universe.Epistemology.point_unitary",
    "Universe.Symmetry.point_u_row1": "Universe.Epistemology.point_unitary",
}

STABLE = {
    "Universe.Symmetry.point_axes": (
        "axes.a",
        "axes.bx",
        "axes.by",
        "axes.bz",
        "axes.nm.0",
        "axes.nm.1",
    ),
    "Universe.Symmetry.rotations_noncommute": (
        "axes.mn.0",
        "axes.mn.1",
        "axes.mn.p0",
        "axes.mn.p1",
        "axes.nm.p0",
        "axes.nm.p1",
    ),
    "Universe.Observer.point_bell": ("bell.00", "bell.01", "bell.10", "bell.11"),
    "Universe.Observer.point_cells": (
        "cell.0",
        "cell.1",
        "cell.2",
        "cell.3",
        "cell.4",
        "cell.5",
        "cell.6",
        "cell.7",
    ),
    "Universe.Symmetry.point_compose": (
        "compose.0",
        "compose.1",
        "compose.c",
        "compose.s",
    ),
    "Universe.Observer.point_copied": (
        "copied.coh",
        "copied.purity",
        "copied.w0",
        "copied.w1",
    ),
    "Universe.Observer.point_entangled": ("det",),
    "Universe.Symmetry.point_energy_x": ("energy.x.after", "energy.x.before"),
    "Universe.Symmetry.point_energy_z": ("energy.z.after", "energy.z.before"),
    "Universe.Interaction.point_partial_flip": ("flip.coh", "flip.purity"),
    "Universe.Interaction.point_partial_idle": ("idle.coh", "idle.purity"),
    "Universe.Interaction.point_luders": (
        "luders.0.0",
        "luders.0.1",
        "luders.1.0",
        "luders.1.1",
        "luders.n0",
        "luders.n1",
    ),
    "Universe.Interaction.point_partial_mid": ("mid.coh", "mid.purity"),
    "Universe.Epistemology.point_prob0": ("p0",),
    "Universe.Epistemology.point_prob1": ("p1",),
    "Universe.Observer.point_purity": ("purity",),
    "Universe.Interaction.point_repeatable": (
        "repeat.0.0",
        "repeat.0.1",
        "repeat.1.0",
        "repeat.1.1",
    ),
    "Universe.Interaction.point_cnot_sample": (
        "sample.00",
        "sample.01",
        "sample.10",
        "sample.11",
        "sample.w0",
        "sample.w1",
        "sample.w2",
        "sample.w3",
    ),
    "Universe.Angle.angle_add_cos": ("tempo.add.cos",),
    "Universe.Angle.angle_add_sin": ("tempo.add.sin",),
    "Universe.Angle.circle_eight": ("tempo.c8", "tempo.gap8", "tempo.rem8", "tempo.s8"),
    "Universe.Angle.remainder_half": ("tempo.cap", "tempo.rem4"),
    "Universe.Angle.group_half": ("tempo.gcos", "tempo.grem", "tempo.gsin"),
    "Universe.Angle.angle_half": (
        "tempo.half.0",
        "tempo.half.1",
        "tempo.half.c",
        "tempo.half.gap",
        "tempo.half.p0",
        "tempo.half.p1",
        "tempo.half.rem",
        "tempo.half.s",
    ),
    "Universe.Symmetry.point_u_row0": ("u.00", "u.01"),
    "Universe.Symmetry.point_u_row1": ("u.10", "u.11"),
    "Universe.Observer.point_undone": ("undone.coh", "undone.purity"),
    "Universe.Symmetry.point_conj_evolution": ("v.0", "v.1", "v.conj.0", "v.conj.1"),
    "Universe.Symmetry.point_conj_born": ("v.w0", "v.w1"),
}
RESEARCH = {
    "visibility_point": ("research.visibility",),
    "readers_point": (
        "research.copies.left",
        "research.parity.left",
        "research.parity.xor",
    ),
    "phase_point": ("research.phase.plus", "research.phase.minus"),
    "sample_point": ("research.samples.error",),
    "joint_point": ("research.joint.least", "research.joint.near"),
    "effects_point": (
        "research.effects.response",
        "research.effects.y.zero",
        "research.effects.y.one",
    ),
    "optimum_point": ("research.optimum.value",),
    "obstructed_point": ("research.obstructed.value",),
    "triple_point": (
        "research.triple.overlap",
        "research.triple.error",
        "research.triple.information",
    ),
    "decoder_point": (
        "research.decoder.error",
        "research.decoder.information",
        "research.decoder.visibility",
    ),
    "two_unequal_point": (
        "research.unequal.two.mixed",
        "research.unequal.two.specular",
    ),
    "three_unequal_point": (
        "research.unequal.three.information",
        "research.unequal.three.error",
        "research.unequal.three.affinity",
    ),
    "shapley_point": (
        "research.shapley.share",
        "research.shapley.redundancy",
        "research.shapley.synergy",
        "research.shapley.triple",
    ),
    "gain_point": (
        "research.gain.risk.one",
        "research.gain.risk.two",
        "research.gain.second",
        "research.gain.visibility",
    ),
    "noise_point": (
        "research.noise.phase",
        "research.noise.depolarize",
        "research.noise.purified",
        "research.noise.majority",
    ),
    "qutrit_point": (
        "research.qutrit.response",
        "research.qutrit.y.mixed",
        "research.qutrit.y.tilted",
    ),
    "maximum_point": ("research.maximum.gain", "research.maximum.value"),
    "polar_point": ("research.polar.upper", "research.polar.obstructed"),
    "collective_point": (
        "research.collective.error",
        "research.collective.gain",
        "research.collective.antipodal",
    ),
    "joint_copies_point": (
        "research.ncopies.vote",
        "research.ncopies.bound",
        "research.ncopies.four",
    ),
    "tightness_point": (
        "research.tightness.infidelity",
        "research.tightness.loose",
        "research.tightness.gain",
        "research.tightness.bound",
    ),
    "records_point": (
        "research.records.flip",
        "research.records.damp",
        "research.records.purified",
        "research.records.during",
    ),
    "kraus_point": (
        "research.kraus.correlated",
        "research.kraus.rotation.plus",
        "research.kraus.rotation.mixed",
        "research.kraus.damp",
    ),
    "adaptive_point": ("research.adaptive.risk.one", "research.adaptive.risk.best"),
    "blocks_point": (
        "research.blocks.trace",
        "research.blocks.error",
        "research.blocks.blind",
    ),
    "redundancy_point": (
        "research.redundancy.threshold",
        "research.redundancy.blocks",
        "research.redundancy.bits",
    ),
    "dimension_point": (
        "research.dimension.response",
        "research.dimension.x",
        "research.dimension.y",
    ),
    "state_point": ("research.state.trace", "research.state.diagonal"),
    "minimal_point": (
        "research.minimal.bumped",
        "research.minimal.flat",
        "research.minimal.count",
    ),
    "psd_point": ("research.psd.pivot.indefinite", "research.psd.pivot.singular"),
    "realization_point": (
        "research.realization.mass.zero",
        "research.realization.mass.one",
    ),
}


def point_links() -> dict[str, tuple[str, ...]]:
    """Point theorem to exact keys, independent of printed line order."""
    return {
        **STABLE,
        **{f"Universe.ResearchPoints.{k}": v for k, v in RESEARCH.items()},
        **{
            f"Universe.BatchPoints.{key}_point": (f"research.batch.{key}",)
            for key in CLAIMS
        },
    }


def evidence():
    links = point_links()
    for row in prove():
        contracts = LEAN[row.name]
        sources = [ref for ref in links if SUPPORTS.get(ref, ref) in contracts]
        keys = [key for ref in sources for key in links[ref]]
        yield row, contracts, sources, keys


def main() -> int:
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(
        ("section", "claim", "passed", "contracts", "point_sources", "keys")
    )
    success = True
    for row, contracts, sources, keys in evidence():
        writer.writerow(
            (
                row.section,
                row.name,
                row.holds,
                " ".join(contracts),
                " ".join(sources),
                " ".join(keys),
            )
        )
        success = success and row.holds
    return 0 if success else 1


if __name__ == "__main__":
    raise SystemExit(main())
