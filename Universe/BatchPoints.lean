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
import Universe.EvenReaders
import Universe.SpectralCut
import Universe.WitnessBound
import Universe.DiagonalWords
import Universe.RankOne
import Universe.CollectiveSeparation
import Universe.CollectiveHarmonic
import Universe.ChoiKraus
import Universe.ProductOptimum
import Universe.TwoStageGain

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

/-! I dieci moduli aggiunti dopo RC4. -/

def evenValue : Rat := 1/100 + (1 - 2 * (1/100)) / (2 * 4)

theorem even_point : evenValue = 53/400 ∧
    ∃ (P Q : List Bool → Rat) (s : List Bool), s.length = 4 ∧
      (∀ w, 0 ≤ P w ∧ 0 ≤ Q w) ∧
      JointReaders.sum (BlockEffects.words 4) P = 1 ∧
      JointReaders.sum (BlockEffects.words 4) Q = 1 ∧
      DecoderRobustness.wrongMass (BlockEffects.words 4) P Q BlockStates.parity = 2 * (1/100) ∧
      (∀ d : List Bool → Bool,
        2 * (1/100) ≤ DecoderRobustness.wrongMass (BlockEffects.words 4) P Q d) ∧
      ∀ i, i < 4 → DecoderRobustness.wrongMass (BlockEffects.words 4) P Q
        (fun w => ParityReaders.bit i w ^^ ParityReaders.bit i s) = 2 * (53/400) := by
  exact ⟨by decide +kernel, (EvenReaders.even_parity_errors_iff 1 (2 * (1/100)) (2 * (53/400))
    (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)⟩

def spectralValue : Rat :=
  SpectralCut.resp SpectralCut.rho (SpectralCut.accept SpectralCut.axes) -
    SpectralCut.resp SpectralCut.tau (SpectralCut.accept SpectralCut.axes)

theorem spectral_point : spectralValue = 2 ∧
    ∃ E : VisibilityBounds.Matrix 3, EffectsDimension.Valid E ∧
      SpectralCut.resp SpectralCut.rho E - SpectralCut.resp SpectralCut.tau E = 2 ∧
      ∀ E' : VisibilityBounds.Matrix 3, EffectsDimension.Valid E' →
        SpectralCut.resp SpectralCut.rho E' - SpectralCut.resp SpectralCut.tau E' ≤ 2 := by
  obtain ⟨o, h, b, -, -⟩ := SpectralCut.rational_point
  obtain ⟨E, hE, e, mx⟩ := SpectralCut.spectral_maximum _ SpectralCut.axes h o
  rw [b] at e
  exact ⟨by decide +kernel, E, hE, e, fun E' hE' => by rw [← e]; exact mx E' hE'⟩

def witnessValue : Rat := ((WitnessBound.certificateBound 6 4 1 : Int) : Rat)

private theorem cut_lattice (i j : Fin 2) :
    WitnessBound.Lattice 6 4 (VisibilityOptimum.cutMatrix i j) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    show WitnessBound.Lattice 6 4 (VisibilityOptimum.cutMatrix 0 0)
    exact ⟨1, -1, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ =>
    show WitnessBound.Lattice 6 4 (VisibilityOptimum.cutMatrix 0 1)
    exact ⟨0, 0, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ =>
    show WitnessBound.Lattice 6 4 (VisibilityOptimum.cutMatrix 1 0)
    exact ⟨0, 0, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ =>
    show WitnessBound.Lattice 6 4 (VisibilityOptimum.cutMatrix 1 1)
    exact ⟨4, 0, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide⟩

theorem witness_point : witnessValue = 45453312 ∧
    ∃ (σ : Rat) (ts : List (VisibilityBounds.Term 2)), 0 ≤ σ ∧
      σ * σ ≤ VisibilityOptimum.detNorm VisibilityOptimum.cutMatrix ∧
      VisibilityBounds.cross ts = VisibilityOptimum.cutMatrix ∧
      VisibilityBounds.cost VisibilityBounds.Term.x ts *
          VisibilityBounds.cost VisibilityBounds.Term.y ts ≤
        VisibilityOptimum.frobenius VisibilityOptimum.cutMatrix + 2 * σ + 2 / ((1 : Int) : Rat) ∧
      ∀ t ∈ ts, WitnessBound.Height (WitnessBound.certificateBound 6 4 1) t.d ∧
        ∀ i, (WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.x i).re ∧
          WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.x i).im) ∧
          WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.y i).re ∧
          WitnessBound.Height (WitnessBound.certificateBound 6 4 1) (t.y i).im := by
  exact ⟨by decide +kernel, WitnessBound.small_certificate VisibilityOptimum.cutMatrix 6 4 1
    (by decide) (by decide) (by decide) cut_lattice⟩

def diagonalValue : Rat :=
  LocalRecovery.normSq (VisibilityBounds.pair
    (DiagonalWords.diag fun i : Fin 3 => if i.val = 1 then ⟨0, -1⟩ else 1)
    (DiagonalWords.diag DiagonalWords.Example.units))

theorem diagonal_point : diagonalValue = 16 ∧
    ∃ W, VisibilityMaximum.Maximum W (DiagonalWords.diag DiagonalWords.Example.units) ∧
      LocalRecovery.normSq
        (VisibilityBounds.pair W (DiagonalWords.diag DiagonalWords.Example.units)) = 16 := by
  exact ⟨by decide +kernel, DiagonalWords.sufficient DiagonalWords.Example.units 16
    (by decide +kernel)
    (fun i => if i.val = 0 then 1 / 4 else if i.val = 1 then 1 / 4 else 1 / 2)
    (by decide +kernel) (by decide +kernel)⟩

def rankValue : Rat := RankOne.value RankOne.first RankOne.halves

theorem rank_point : rankValue = 3/4 ∧
    ¬ ∃ W, VisibilityMaximum.Maximum W (RankOne.outer RankOne.first RankOne.halves) := by
  refine ⟨RankOne.three_quarters_value, fun h => ?_⟩
  obtain ⟨a, b, e⟩ := (RankOne.maximum_iff _ _).mp h
  rw [RankOne.three_quarters_value] at e
  exact AccessCeiling.no_three_quarters a b e

def separationValue : Rat :=
  CollectiveCopies.errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 CollectiveSeparation.majority.op -
    CollectiveCopies.errorSum ⟨1/2, 1/2⟩ ⟨1/2, -1/2⟩ 3 CollectiveSeparation.jointE

theorem separation_point : separationValue = 9/872 := by
  unfold separationValue
  rw [CollectiveSeparation.separation.2.2.1.2, CollectiveSeparation.separation.2.2.2.2.1]
  decide +kernel

def harmonicValue : Rat :=
  CollectiveTightness.infidelity ⟨3/5, 0⟩ 0 (CollectiveHarmonic.harmonic ⟨3/5, 0⟩ 0)

theorem harmonic_point : harmonicValue = 9/82 ∧
    ∀ (n : Nat) (E : CollectiveCopies.Op), CollectiveCopies.Effect n E →
      4 * ((1 - CollectiveCopies.errorSum ⟨3/5, 0⟩ 0 n E) *
        (1 - CollectiveCopies.errorSum ⟨3/5, 0⟩ 0 n E)) ≤ n * (4 * (9/82)) := by
  refine ⟨by decide +kernel, fun n E hE => ?_⟩
  have s := CollectiveHarmonic.joint_harmonic_samples ⟨3/5, 0⟩ 0 (by decide +kernel)
    (by decide +kernel) n E hE
  have e : LocalRecovery.normSq ((⟨3/5, 0⟩ : Ring.Gauss) - 0) +
      CollectiveHarmonic.modulusTerm ⟨3/5, 0⟩ 0 = 4 * (9/82) := by decide +kernel
  rw [← e]
  exact s

def choiValue : Rat :=
  (ChoiKraus.choi (KrausChannels.apply KrausChannels.bits ChoiKraus.third)
    (false, false) (false, false)).re

theorem choi_point : choiValue = 1/3 ∧
    ChoiKraus.HermitianOn (ReaderIndependence.pairs KrausChannels.bits KrausChannels.bits)
      (ChoiKraus.choi (KrausChannels.apply KrausChannels.bits ChoiKraus.third)) ∧
    KrausChannels.Positive (ReaderIndependence.pairs KrausChannels.bits KrausChannels.bits)
      (ChoiKraus.choi (KrausChannels.apply KrausChannels.bits ChoiKraus.third)) := by
  exact ⟨by decide +kernel, (ChoiKraus.choi_iff KrausChannels.bits KrausChannels.bits_nodup _
    (ChoiKraus.apply_linear KrausChannels.bits KrausChannels.bits_nodup ChoiKraus.third)).mp
    ⟨ChoiKraus.third, ChoiKraus.third_weights, fun _ _ _ _ _ => rfl⟩⟩

def productValue : Rat :=
  ProductOptimum.value2 ProductOptimum.halvedGate
    (ProductOptimum.kron ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock)

theorem product_point : productValue = 9/16 ∧
    ∀ W : KrausChannels.Mat (Bool × Bool),
      KrausChannels.Isometry CompletePositivity.both W →
      ProductOptimum.value2 W
        (ProductOptimum.kron ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock) ≤ 9/16 := by
  refine ⟨by decide +kernel, fun W hW => ?_⟩
  have inv := ChannelOptimum.halved_invariants
  have h := ProductOptimum.product_upper ChannelOptimum.halvedBlock ChannelOptimum.halvedBlock
    (3/4) (3/4)
    ⟨by rw [inv.1]; decide +kernel, by rw [inv.1, inv.2]; decide +kernel⟩
    ⟨by rw [inv.1]; decide +kernel, by rw [inv.1, inv.2]; decide +kernel⟩ W hW
  have e : (3/4 : Rat) * (3/4) = 9/16 := by decide +kernel
  rwa [e] at h

def gainValue : Rat := TwoStageGain.risk (3/5) 1 (TwoStageGain.largest (1/2) 2) 2 1

theorem gain_point : gainValue = 321/125 := by
  have h := TwoStageGain.largest_point 1 (by decide +kernel)
  unfold gainValue
  have c : ((1 : Nat) : Rat) = 1 := by decide +kernel
  rw [c] at h
  grind

end Universe.BatchPoints
