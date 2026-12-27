import Universe.PrincipalMinors
import Universe.PsdShrink
import Universe.ParityReaders
import Universe.RedundancySquares
import Universe.MixedCut
import Universe.FourSquares
import Universe.CertificateCut
import Universe.CollectiveFidelity
import Universe.CollectiveCommuting
import Universe.CollectiveCorrelated
import Universe.CompletePositivity
import Universe.CorrelatedRecords
import Universe.ChannelOptimum
import Universe.DirectionRisk

namespace Universe.BatchPoints
set_option maxHeartbeats 1500000

def minorValue : Rat := (PrincipalMinors.minor PrincipalMinors.lead [1]).re

theorem minor_point : minorValue = -1 := by
  decide +kernel

def shrinkValue : Rat := if PsdShrink.shrink 2 PrincipalMinors.lead then 1 else 0

theorem shrink_point : shrinkValue = 0 := by
  decide +kernel

def parityValue : Rat := ObserverInformation.information (BlockEffects.words 5)
    (fun w => DecoderRobustness.mix (1/100) (ParityReaders.base 5 (5/14) false w) (ParityReaders.base 5 (5/14) true w))
    (fun w => DecoderRobustness.mix (1/100) (ParityReaders.base 5 (5/14) true w) (ParityReaders.base 5 (5/14) false w))

theorem parity_point : parityValue = 2401/2500 := by
  decide +kernel

def redundancyValue : Rat := if (1 : Rat) ≤ 1/3 * (2+1) then ([2,2,1] : List Nat).length else 0

theorem redundancy_point : redundancyValue = 3 ∧ RedundancySquares.CountSq 2 1 [2,2,1] (1/3) 3 := by
  exact ⟨by decide +kernel, RedundancySquares.irrational_count_point.2.2.1⟩

def mixedValue : Rat := MixedCut.tv (EffectsDimension.vec3 1 1 0) (EffectsDimension.vec3 0 1 1) / 2

theorem mixed_point : mixedValue = 1/2 := by
  decide +kernel

def fourValue : Rat := (1/2)^2 + (1/2)^2 + (1/2)^2 + 0^2

theorem four_point : fourValue = 3/4 ∧ StateRealization.FourSquares (3/4) := by
  exact ⟨by decide +kernel, (FourSquares.rational_iff _).mpr (by decide +kernel)⟩

def scaleValue : Rat := CertificateCut.scale VisibilityOptimum.cutMatrix (79/500)

theorem scale_point : scaleValue = 2605271/20250000 := by
  unfold scaleValue CertificateCut.scale
  rw [VisibilityOptimum.cut_invariants.1, VisibilityOptimum.cut_invariants.2]
  decide +kernel

def fidelityValue : Rat := 1 - CollectiveTightness.infidelity ⟨3/5,0⟩ 0 (5/4)

theorem fidelity_point : fidelityValue = 9/10 := by
  decide +kernel

def majorityValue : Rat := CollectiveCommuting.gain (3/5) (-3/5) CollectiveCommuting.majority 5

theorem majority_point : majorityValue = 2763/3125 := by
  decide +kernel

def overlapValue : Rat := (CollectiveCopies.form 2 (CollectiveTightness.flat (AdaptivePhase.survival (1/2) 2)) CollectiveCorrelated.twin CollectiveCorrelated.twin).re / 20

theorem overlap_point : overlapValue = 4/5 := by
  decide +kernel

def bellValue : Rat := (KrausChannels.form CompletePositivity.both CompletePositivity.singlet (CompletePositivity.ampliate CompletePositivity.transpose CompletePositivity.bell)).re

theorem bell_point : bellValue = -1 := by
  decide +kernel

def flipValue : Rat := (Recoverability.total (CorrelatedRecords.reg 3) (CorrelatedRecords.ends 3 (2/5))).normSq

theorem flip_point : flipValue = 16/25 := by
  decide +kernel

def channelValue : Rat := ChannelOptimum.frob ChannelOptimum.halvedBlock

theorem channel_point : channelValue = 1/2 := by
  decide +kernel

def riskValue : Rat := JointReaders.sum (ReaderIndependence.pairs (PhaseEstimator.outcomes 2) (PhaseEstimator.outcomes 2)) fun o =>
    PhaseEstimator.joint (3/5) 0 2 o * (DirectionRisk.direction (1/2) 1 o - 1).normSq

theorem risk_point : riskValue = 61/100 := by
  decide +kernel

end Universe.BatchPoints
