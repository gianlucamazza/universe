/- Exact certificate points for reviewed 2.0 research. -/
import Universe.VisibilityBounds
import Universe.Objectivity
import Universe.Identifiability
import Universe.FiniteIdentifiability
import Universe.LeastJointBound
import Universe.EffectsGeneral
import Universe.RationalCut
import Universe.TripleReaders
import Universe.DecoderRobustness
import Universe.TwoUnequalReaders
import Universe.ShapleyReaders
import Universe.NoiseChannels
import Universe.EffectsQutrit

namespace Universe.ResearchPoints

open Universe.Ring Universe.JointReaders
open Universe.VisibilityBounds
open Universe.LocalRecovery (normSq)

/-- Optimal squared visibility of the entangled witness. -/
def visibility : Rat :=
  normSq (Universe.RationalRecovery.signal Example.u (act Example.gate ∘ Example.v))

theorem visibility_point :
    visibility = 576/625 ∧
    ∀ W, Universe.RationalRecovery.Unitary (act W) →
      normSq (Universe.RationalRecovery.signal Example.u (act W ∘ Example.v)) ≤ visibility := by
  have e := Example.optimum
  refine ⟨e.2.2.1, ?_⟩
  rw [show visibility = 576/625 from e.2.2.1]
  exact e.2.2.2

/-- Error under an equal prior for the two branches. The codeword amplitudes
are evaluated in the pointer basis, not replaced by an assumed error rate. -/
def readerError (e : Universe.Objectivity.Encoding) (decode : Bool → Bool → Bool) : Rat :=
  sum [false, true] (fun bit => sum [false,true] (fun x => sum [false,true] (fun y =>
    if decode x y = bit then 0 else
      (Universe.Epistemology.evalAt 1 0 1 0 0
        (Universe.Epistemology.columnBorn
          (Universe.Objectivity.cell (Universe.Objectivity.code e bit) x y))).re / 2)))

def copiesLeft := readerError .copies fun x _ => x
def parityLeft := readerError .parity fun x _ => x
def parityXor := readerError .parity xor

theorem readers_point : copiesLeft = 0 ∧ parityLeft = 1/2 ∧ parityXor = 0 := by
  decide +kernel

def plusPhase : Universe.Identifiability.Phase := ⟨Gauss.i, by decide +kernel⟩
def minusPhase : Universe.Identifiability.Phase := ⟨-Gauss.i, by decide +kernel⟩

def phaseSignature (p : Universe.Identifiability.Phase) : Gauss :=
  let s := Universe.Identifiability.signature p
  ⟨s.1, s.2⟩

def phasePlus := phaseSignature plusPhase
def phaseMinus := phaseSignature minusPhase

theorem phase_point : phasePlus = Gauss.i ∧ phaseMinus = -Gauss.i := by
  constructor <;> decide +kernel

/-- Minimum sum of the two error probabilities in the antipodal one-shot
quadrature experiment, calculated by summing the smaller likelihood. It
saturates the sharp bound of `Universe.AdaptivePhase.adaptive_samples`. -/
def sampleGain : Gauss := ⟨3/5,0⟩
def sampleError : Rat :=
  sum [false,true] (fun o => min
    (Universe.FiniteIdentifiability.coin (Universe.FiniteIdentifiability.mean 1 sampleGain 1) o)
    (Universe.FiniteIdentifiability.coin (Universe.FiniteIdentifiability.mean 1 sampleGain (-1)) o))

theorem sample_point :
    sampleError = 2/5 ∧
    4*((1-sampleError)*(1-sampleError)) = normSq sampleGain * normSq ((1 : Gauss)-(-1)) := by
  decide +kernel

/-! Second batch: one closed regression per general theorem. -/

section Joint

open Universe.ReaderIndependence Universe.FragmentBudget Universe.Interference
open Universe.Identifiability (weight)

/-- The least squared joint bound of two readers at single error `9/25`,
as in `Universe.LeastJointBound.least_bound`. -/
def jointLeast : Rat := min (4*(9/25)*(9/25)) ((9/25)*(1 - 2*(9/25)))

/-- Squared visibility of the explicit state `near (82/31) (1/31)`. -/
def jointNear : Rat :=
  weight (overlap (view (Universe.LeastJointBound.near (82/31) (1/31)) blind))

theorem joint_point :
    jointLeast = 63/625 ∧ jointLeast < 4*(9/25)*(9/25) ∧
    Normalized (view (Universe.LeastJointBound.near (82/31) (1/31)) blind) ∧
    total wrong (view (Universe.LeastJointBound.near (82/31) (1/31)) (reader 0)) = 2*(9/25) ∧
    total wrong (view (Universe.LeastJointBound.near (82/31) (1/31)) (reader 1)) = 2*(9/25) ∧
    jointNear = 63/625 - 18/600625 ∧ 62/625 < jointNear ∧ jointNear < jointLeast ∧
    (∀ t, Upper outcomes (Universe.LeastJointBound.law (9/25) 0 false)
      (Universe.LeastJointBound.law (9/25) (9/25) true) t ↔ 0 ≤ t ∧ jointLeast < t*t) ∧
    ∀ a b : Rat, a*a + b*b ≠ jointLeast := by
  have e : jointLeast = 63/625 := by decide +kernel
  have n := Universe.LeastJointBound.near_value (82/31) (1/31) (by decide +kernel)
  have v : jointNear = 63/625 - 18/600625 := Universe.LeastJointBound.above_62.1
  rw [e, v]
  exact ⟨rfl, by decide +kernel, n.1, n.2.1, n.2.2.1, rfl, by decide +kernel,
    by decide +kernel, Universe.LeastJointBound.asymmetric_point.2.1,
    Universe.LeastJointBound.not_norm⟩

end Joint

section Effects

open Universe.EffectsGeneral

/-- A non-diagonal rational effect of rank two. -/
def effectsEffect : Herm := ⟨3/5, 2/5, 1/5, -(2/5)⟩

/-- `Tr(ρ E)` on it for the Bloch vector `(0, −24/25, −7/25)`. -/
def effectsResponse : Rat := response 0 (-(24/25)) (-(7/25)) effectsEffect

/-- The two responses of `Universe.EffectsGeneral.three_not_enough` on `(I + Y)/2`. -/
def effectsYZero : Rat := response 0 0 0 yPlus
def effectsYOne : Rat := response 0 1 0 yPlus

theorem effects_point :
    Valid effectsEffect ∧ effectsResponse = 11/125 ∧
    (∀ f : Herm → Rat, Additive f → f unit = 1 → f up = 9/25 → f xPlus = 1/2 →
      f yPlus = 1/50 → f effectsEffect = effectsResponse) ∧
    response 0 0 0 unit = response 0 1 0 unit ∧ response 0 0 0 up = response 0 1 0 up ∧
    response 0 0 0 xPlus = response 0 1 0 xPlus ∧ effectsYZero = 1/2 ∧ effectsYOne = 1 := by
  have valid : Valid effectsEffect := by
    unfold Valid effectsEffect
    decide +kernel
  refine ⟨valid, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro f h n u x y
  rw [linear h _ valid, n, u, x, y]
  decide +kernel

end Effects

section Optimum

open Universe.VisibilityOptimum Universe.RationalRecovery

/-- The gate of `Universe.VisibilityOptimum.attain` on the example matrix. -/
def optimumGate : Matrix 2 := gate exampleMatrix (-Gauss.i) ⟨24/25, 0⟩

def optimumValue : Rat := visibilitySq optimumGate exampleMatrix

theorem optimum_point :
    frobenius exampleMatrix = 288/625 ∧
    detNorm exampleMatrix = (144/625) * (144/625) ∧
    Unitary (act optimumGate) ∧ optimumValue = 576/625 ∧
    optimumValue = frobenius exampleMatrix + 2 * (144/625) ∧
    ∀ W, Unitary (act W) → visibilitySq W exampleMatrix ≤ optimumValue := by
  have v : optimumValue = 576/625 := by decide +kernel
  refine ⟨example_invariants.1, example_invariants.2.1,
    unitary_of_columns _ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    v, by decide +kernel, ?_⟩
  intro W hW
  have m := (maximum exampleMatrix (144/625) ⟨24/25, 0⟩ (by decide +kernel)
    example_invariants.2.1.symm example_invariants.2.2).2 W hW
  rw [v]
  rw [show frobenius exampleMatrix + 2 * (144/625) = 576/625 by decide +kernel] at m
  exact m

/-- An explicit rational gate on the obstructed matrix, in the form of
`Universe.RationalCut.complete`. -/
def obstructedGate : Matrix 2 :=
  Universe.RationalCut.complete (-Gauss.i) ⟨0, -(7/9)⟩ ⟨4/9, -(4/9)⟩

def obstructedValue : Rat := visibilitySq obstructedGate obstructed

theorem obstructed_point :
    frobenius obstructed = 3/8 ∧ detNorm obstructed = (3/16) * (3/16) ∧
    Unitary (act obstructedGate) ∧ obstructedValue = 121/162 ∧
    37/50 < obstructedValue ∧
    (∀ W, Unitary (act W) → visibilitySq W obstructed < 3/4) ∧
    ∀ q : Rat, q < 3/4 → ∃ W, Unitary (act W) ∧ q < visibilitySq W obstructed := by
  have v : obstructedValue = 121/162 := by decide +kernel
  refine ⟨obstructed_invariants.1, obstructed_invariants.2.1,
    Universe.RationalCut.complete_unitary _ _ _ (by decide +kernel) (by decide +kernel),
    v, by rw [v]; decide +kernel, obstructed_strict, ?_⟩
  intro q hq
  apply (Universe.RationalCut.cut obstructed q).mp
  unfold Universe.RationalCut.Below
  rw [obstructed_invariants.1, obstructed_invariants.2.1]
  rcases (Rat.le_total : q ≤ 3/8 ∨ 3/8 ≤ q) with h | h
  · rcases Rat.le_iff_lt_or_eq.mp h with k | k
    · exact Or.inl k
    · right
      rw [k]
      decide +kernel
  · right
    have := Rat.mul_pos (show 0 < 3/4 - q by grind) (show 0 < q by grind)
    grind

end Optimum

section Triple

open Universe.ReaderIndependence Universe.FragmentBudget Universe.Interference
open Universe.TripleReaders

/-- Overlap of the two branches of the three-reader witness. -/
def tripleOverlap : Gauss := overlap (view witness blind)

/-- Error of one reader: half of the wrong mass at equal priors. -/
def tripleError : Rat := total wrong (view witness (reader 0)) / 2

/-- Joint information of the three readings of the witness. -/
def tripleInformation : Rat :=
  Universe.ObserverInformation.information words (witnessMass false) (witnessMass true)

theorem triple_point :
    Normalized (view witness blind) ∧ tripleOverlap = 0 ∧
    total wrong (view witness parityReader) = 0 ∧ tripleError = 9/25 ∧
    (∀ i, total wrong (view witness (reader i)) = 2 * tripleError) ∧
    (∀ branch w, witnessMass branch w = Universe.TripleReaders.law (9/25) branch w) ∧
    tripleInformation = 1 ∧
    Exact words (witnessMass false) (witnessMass true) 0 := by
  have m : witnessMass = Universe.TripleReaders.law (9/25) :=
    funext fun b => funext fun w => witness_law b w
  have e : tripleError = 9/25 := by decide +kernel
  refine ⟨witness_normalized.1, witness_normalized.2.1, witness_normalized.2.2, e, ?_,
    witness_law, ?_, ?_⟩
  · intro i
    rw [e]
    exact witness_individual i
  · unfold tripleInformation
    rw [m]
    exact information_one _
  · rw [m]
    exact exact_zero _

end Triple

section Decoder

open Universe.DecoderRobustness Universe.ObserverInformation
open Universe.Recoverability (total)

def decoderP (b : Bool) : Rat := if b then 1/5 else 4/5
def decoderQ (b : Bool) : Rat := if b then 4/5 else 1/5
def decoderG (_ : Bool) : Gauss := ⟨2/5, 0⟩

/-- Equal-prior error of the identity decoder: half of the wrong mass. -/
def decoderError : Rat := wrongMass [false, true] decoderP decoderQ id / 2
def decoderInformation : Rat := information [false, true] decoderP decoderQ
def decoderVisibility : Rat := normSq (total [false, true] decoderG)

theorem decoder_point :
    decoderError = 1/5 ∧ decoderInformation = 9/25 ∧ decoderVisibility = 16/25 ∧
    decoderVisibility = 4 * decoderError * (1 - decoderError) ∧
    decoderVisibility = 1 - decoderInformation ∧
    (∀ b, normSq (decoderG b) ≤ decoderP b * decoderQ b) ∧
    ∀ G : Bool → Gauss, (∀ b, normSq (G b) ≤ decoderP b * decoderQ b) →
      normSq (total [false, true] G) ≤ decoderVisibility := by
  have v : decoderVisibility = 16/25 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, v, by decide +kernel, by decide +kernel,
    fun b => by cases b <;> decide +kernel, ?_⟩
  intro G hG
  rw [v]
  have h := error_ceiling [false, true] decoderP decoderQ id G
    (fun b => by cases b <;> decide +kernel) (fun b => by cases b <;> decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun b _ => hG b) (1/5) (by decide +kernel)
    (by decide +kernel)
  rw [show (4 : Rat) * (1/5) * (1 - 1/5) = 16/25 by decide +kernel] at h
  exact h

end Decoder

/-! Third batch: one closed regression for each result merged after the second. -/

section TwoUnequal

open Universe.ReaderIndependence Universe.TwoUnequalReaders

/-- Least squared affinity of two readers with errors `a ≤ b ≤ 1/2`, from the
rational roots `x² = a(1 − a − b)` and `y² = a(b − a)` of the mixed corner. -/
def twoLeast (a b x y : Rat) : Rat := min (4*a*b) ((x+y)*(x+y))

/-- `Universe.TwoUnequalReaders.least_cut` as one inequality on the square,
when the two roots of the mixed corner are rational. -/
theorem two_cut (a b x y v : Rat) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*b ≤ 1)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (hx : x*x = a*(1-a-b)) (hy : y*y = a*(b-a)) (nv : 0 ≤ v) :
    (∀ t u : Rat, 0 ≤ t → t ≤ a → 0 ≤ u → u ≤ a →
      Lower outcomes (TwoUnequalReaders.law a b t false) (TwoUnequalReaders.law a b u true) v) ↔
      v*v ≤ twoLeast a b x y := by
  rw [least_cut a b v ha hab hb nv]
  unfold twoLeast mixedCut
  constructor
  · rintro ⟨h, p, q, np, nq, hp, hq, hv⟩
    have px : p ≤ x := le_of_sq nx (by grind)
    have qy : q ≤ y := le_of_sq ny (by grind)
    have vs : v ≤ x+y := by grind
    have m1 := Rat.mul_le_mul_of_nonneg_left vs nv
    have m2 := Rat.mul_le_mul_of_nonneg_right vs (Rat.add_nonneg nx ny)
    grind
  · intro h
    have h1 : v*v ≤ 4*a*b := by grind
    have h2 : v*v ≤ (x+y)*(x+y) := by grind
    exact ⟨h1, x, y, nx, ny, by grind, by grind, le_of_sq (Rat.add_nonneg nx ny) h2⟩

/-- Errors `2/9` and `5/18`: the mixed corner decides. -/
def twoMixed : Rat := twoLeast (2/9) (5/18) (1/3) (1/9)

/-- Errors `4/25` and `1/5`: the specular corner decides. -/
def twoSpecular : Rat := twoLeast (4/25) (1/5) (8/25) (2/25)

theorem two_unequal_point :
    twoMixed = 16/81 ∧ twoMixed < 4*(2/9)*(5/18) ∧
    twoSpecular = 16/125 ∧ twoSpecular < (8/25 + 2/25)*(8/25 + 2/25) ∧
    (∀ v : Rat, 0 ≤ v →
      ((∀ t u : Rat, 0 ≤ t → t ≤ 2/9 → 0 ≤ u → u ≤ 2/9 →
        Lower outcomes (TwoUnequalReaders.law (2/9) (5/18) t false)
          (TwoUnequalReaders.law (2/9) (5/18) u true) v) ↔ v*v ≤ twoMixed)) ∧
    ∀ v : Rat, 0 ≤ v →
      ((∀ t u : Rat, 0 ≤ t → t ≤ 4/25 → 0 ≤ u → u ≤ 4/25 →
        Lower outcomes (TwoUnequalReaders.law (4/25) (1/5) t false)
          (TwoUnequalReaders.law (4/25) (1/5) u true) v) ↔ v*v ≤ twoSpecular) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro v nv
    exact two_cut _ _ _ _ v (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) nv
  · intro v nv
    exact two_cut _ _ _ _ v (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) nv

end TwoUnequal

section ThreeUnequal

open Universe.ReaderIndependence Universe.UnequalReaders
open Universe.ObserverInformation Universe.DecoderRobustness
open Universe.TripleReaders (Word words bit)

/-- Joint information of the disjoint laws at errors `3/20`, `1/4`, `9/20`. -/
def threeInformation : Rat :=
  information words (UnequalReaders.law (3/20) (1/4) (9/20) false)
    (UnequalReaders.law (3/20) (1/4) (9/20) true)

/-- The same three errors with joint error `1/10`: the mixture of
`Universe.UnequalReaders.realizes_mixed`. -/
def threeLaw (branch : Bool) : Word → Rat :=
  mixedLaw (baseError (3/20) (1/10)) (baseError (1/4) (1/10)) (baseError (9/20) (1/10))
    (1/10) branch

def threeDecoder : Word → Bool :=
  decoder (baseError (3/20) (1/10)) (baseError (1/4) (1/10)) (baseError (9/20) (1/10))

/-- Equal-prior error of the support decoder: half of the wrong mass. -/
def threeError : Rat := wrongMass words (threeLaw false) (threeLaw true) threeDecoder / 2

/-- Squared affinity `4δ(1 − δ)` at that error. -/
def threeAffinity : Rat := 4 * threeError * (1 - threeError)

theorem three_unequal_point :
    (∀ branch i, marginal (3/20) (1/4) (9/20) branch i = errors (3/20) (1/4) (9/20) i) ∧
    Exact words (UnequalReaders.law (3/20) (1/4) (9/20) false)
      (UnequalReaders.law (3/20) (1/4) (9/20) true) 0 ∧
    threeInformation = 1 ∧
    (∀ branch w, 0 ≤ threeLaw branch w) ∧ (∀ branch, sum words (threeLaw branch) = 1) ∧
    (∀ branch i, (sum words fun w => if bit w i = branch then 0 else threeLaw branch w) =
      errors (3/20) (1/4) (9/20) i) ∧
    threeError = 1/10 ∧ (∀ d : Word → Bool,
      2 * threeError ≤ wrongMass words (threeLaw false) (threeLaw true) d) ∧
    threeAffinity = 9/25 ∧ Lower words (threeLaw false) (threeLaw true) (3/5) ∧
    ∀ s : Rat, 0 ≤ s → Lower words (threeLaw false) (threeLaw true) s →
      s*s ≤ threeAffinity := by
  have z := realizes_zero (3/20) (1/4) (9/20) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m := realizes_mixed (3/20) (1/4) (9/20) (1/10) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have nn := law_nonneg (baseError (3/20) (1/10)) (baseError (1/4) (1/10))
    (baseError (9/20) (1/10)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : threeError = 1/10 := by decide +kernel
  have a : threeAffinity = 9/25 := by decide +kernel
  refine ⟨z.2.2.1, z.2.2.2, by decide +kernel, m.1, m.2.1, m.2.2.1, e, ?_, a, ?_, ?_⟩
  · intro d
    rw [e]
    exact mixed_decoder_optimal _ _ _ (1/10) (by decide +kernel) (by decide +kernel) nn d
  · refine ⟨fun w => 3/10 * (threeLaw false w + threeLaw true w), ?_, by decide +kernel⟩
    decide +kernel
  · intro s hs hL
    rw [a]
    have h := mixed_upper _ _ _ (1/10) (by decide +kernel) (by decide +kernel) nn s hs hL
    rw [show (4 : Rat) * (1/10) * (1 - 1/10) = 9/25 by decide +kernel] at h
    exact h

end ThreeUnequal

section Shapley

open Universe.ShapleyReaders

/-- The games of two copies and of a parity pair, amplitudes `4/5` and `3/5`. -/
def shapleyCopies : List Bool → Rat := info 2 (copies (4/5) (3/5)) (copies (3/5) (4/5))
def shapleyParity : List Bool → Rat := info 2 (paired (4/5) (3/5)) (paired (3/5) (4/5))

/-- The game of the three correlated readers at error `9/25`. -/
def shapleyTriple : List Bool → Rat := info 3 (triple (9/25) false) (triple (9/25) true)

def shapleyShare : Rat := shapley shapleyCopies [true,true] 0
def shapleyRedundancy : Rat := dividend shapleyCopies [true,true]
def shapleySynergy : Rat := dividend shapleyParity [true,true]
def shapleyTripleDividend : Rat := dividend shapleyTriple [true,true,true]

theorem shapley_point :
    shapleyCopies [true,true] = 49/625 ∧ shapleyParity [true,true] = 49/625 ∧
    shapleyShare = 49/1250 ∧ shapley shapleyCopies [true,true] 1 = shapleyShare ∧
    shapley shapleyParity [true,true] 0 = shapleyShare ∧
    shapley shapleyParity [true,true] 1 = shapleyShare ∧
    shapleyRedundancy = -49/625 ∧ shapleySynergy = 49/625 ∧
    shapleySynergy = -shapleyRedundancy ∧
    shapleyTriple [true,true,true] = 1 ∧ shapleyTripleDividend = 8677/10000 ∧
    shapley shapleyTriple [true,true,true] 0 = 1/3 ∧
    shapley shapleyTriple [true,true,true] 1 = 1/3 ∧
    shapley shapleyTriple [true,true,true] 2 = 1/3 := by
  decide +kernel

end Shapley

section Gain

open Universe.UnknownGain
open Universe.ReaderIndependence (pairs)

/-- Coherence `a = 3/5`, not known to the estimator. -/
def gainCoherence : Gauss := ⟨3/5, 0⟩

def gainRiskOne : Rat := amplitudeRisk gainCoherence 1
def gainRiskTwo : Rat := amplitudeRisk gainCoherence 2

/-- `E|â|²` with two trials on each axis. -/
def gainSecond : Rat :=
  sum (pairs (PhaseEstimator.outcomes 2) (PhaseEstimator.outcomes 2))
    (fun o => PhaseEstimator.joint gainCoherence.re gainCoherence.im 2 o *
      normSq (amplitude 2 o))

/-- Mean of the corrected estimator of `|a|²`. -/
def gainVisibility : Rat :=
  sum (pairs (PhaseEstimator.outcomes 2) (PhaseEstimator.outcomes 2))
    (fun o => PhaseEstimator.joint gainCoherence.re gainCoherence.im 2 o *
      UnknownGain.visibility 2 o)

theorem gain_point :
    gainRiskOne = 41/25 ∧ gainRiskTwo = 41/50 ∧
    gainRiskOne = 2 - normSq gainCoherence ∧ 2 * gainRiskTwo = 2 - normSq gainCoherence ∧
    gainCoherence * ⟨3/5, 4/5⟩ = ⟨9/25, 12/25⟩ ∧
    amplitudeRisk ⟨9/25, 12/25⟩ 1 = gainRiskOne ∧
    amplitudeRisk ⟨9/25, 12/25⟩ 2 = gainRiskTwo ∧
    gainSecond = 59/50 ∧ gainSecond = normSq gainCoherence + gainRiskTwo ∧
    gainVisibility = 9/25 ∧ gainVisibility = normSq gainCoherence ∧
    ∀ o ∈ pairs (PhaseEstimator.outcomes 1) (PhaseEstimator.outcomes 1),
      normSq (amplitude 1 o) = 2 := by
  decide +kernel

end Gain

section Noise

open Universe.NoiseChannels
open Universe.RationalRecovery (signal)
open Universe.DecoderRobustness (wrongMass)
open Universe.Recoverability (total)

/-- Squared gain of the X gate on the copy after a phase flip `1/5`. -/
def noisePhase : Rat := normSq (NoiseChannels.gain pauliX (phaseFlip (1/5) cross))

/-- The same after a depolarizing channel `1/5`. -/
def noiseDepolarize : Rat := normSq (NoiseChannels.gain pauliX (depolarize (1/5) cross))

/-- Bit flip `9/25` purified by the ancilla `(4/5, 3/5)`, ancilla swapped. -/
def noisePurified : Rat :=
  normSq (signal (flipU (4/5) (3/5)) (swap ∘ flipV (4/5) (3/5)))

/-- Equal-prior error of the majority of three registers at flip `1/10`. -/
def noiseMajority : Rat :=
  wrongMass (ReaderIndependence.words [false, true] 3) (flipLaw (1/10) false 3)
    (flipLaw (1/10) true 3) majority / 2

theorem noise_point :
    noisePhase = 9/25 ∧ noiseDepolarize = 16/25 ∧
    normSq (NoiseChannels.gain pauliX (bitFlip (9/25) cross)) = 1 ∧
    tr (bitFlip (9/25) cross) = 0 ∧
    noisePurified = 576/625 ∧ noisePurified = 4 * (9/25) * (1 - 9/25) ∧
    (∀ G : Bool → Gauss,
      (∀ x, normSq (G x) ≤ NoiseChannels.law (bitFlip (9/25) (copy false)) x *
        NoiseChannels.law (bitFlip (9/25) (copy true)) x) →
      normSq (total [false, true] G) ≤ noisePurified) ∧
    noiseMajority = 7/250 ∧ 4 * noiseMajority * (1 - noiseMajority) = 1701/15625 ∧
    ∀ G : List Bool → Gauss,
      (∀ w, normSq (G w) ≤ flipLaw (1/10) false 3 w * flipLaw (1/10) true 3 w) →
      normSq (total (ReaderIndependence.words [false, true] 3) G) ≤ 729/15625 ∧
        (729/15625 : Rat) < 1701/15625 := by
  have p : noisePurified = 576/625 := purified_point.1
  have m : noiseMajority = 7/250 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, bit_flip_silent _, p,
    by rw [p]; decide +kernel, ?_, m, by rw [m]; decide +kernel, ?_⟩
  · intro G hG
    rw [p]
    have h := bit_flip_ceiling (9/25) (by decide +kernel) (by decide +kernel) G hG
    rw [show (4 : Rat) * (9/25) * (1 - 9/25) = 576/625 by decide +kernel] at h
    exact h
  · intro G hG
    have h := independent_ceiling (1/10) (by decide +kernel) (by decide +kernel) 3 G hG
    rw [show (4 * ((1/10 : Rat) * (1 - 1/10))) ^ 3 = 729/15625 by decide +kernel] at h
    exact ⟨h, by decide +kernel⟩

end Noise

section Qutrit

open Universe.EffectsQutrit

/-- `Tr(ρ E)` for the pure state of `(1, 2i, 2)/3` on the effect `flat`. -/
def qutritResponse : Rat := tr EffectsQutrit.sample flat

/-- The two responses of `Universe.EffectsQutrit.eight_not_enough` on `y12`. -/
def qutritMixed : Rat := tr mixed y12
def qutritTilted : Rat := tr tilted y12

theorem qutrit_point :
    Valid flat ∧ qutritResponse = 13/81 ∧
    (∀ f : EffectsQutrit.Herm → Rat, Additive f → f EffectsQutrit.unit = 1 →
      f p0 = 1/9 → f p1 = 4/9 → f x01 = 5/18 → f y01 = 1/2 → f x02 = 1/2 →
      f y02 = 5/18 → f x12 = 4/9 → f y12 = 0 →
      f flat = qutritResponse ∧ density f = EffectsQutrit.sample) ∧
    tr mixed EffectsQutrit.unit = tr tilted EffectsQutrit.unit ∧
    tr mixed p0 = tr tilted p0 ∧ tr mixed p1 = tr tilted p1 ∧
    tr mixed x01 = tr tilted x01 ∧ tr mixed y01 = tr tilted y01 ∧
    tr mixed x02 = tr tilted x02 ∧ tr mixed y02 = tr tilted y02 ∧
    tr mixed x12 = tr tilted x12 ∧ qutritMixed = 1/3 ∧ qutritTilted = 0 := by
  have r : qutritResponse = 13/81 := by
    simp only [qutritResponse, tr, EffectsQutrit.sample, flat]
    decide +kernel
  refine ⟨flat_valid, r, ?_, ?_⟩
  · intro f h h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [r]
    exact reference_point h h1 h2 h3 h4 h5 h6 h7 h8 h9
  · simp only [qutritMixed, qutritTilted, tr, mixed, tilted, EffectsQutrit.unit, p0, p1, x01,
      y01, x02, y02, x12, y12]
    decide +kernel

end Qutrit

end Universe.ResearchPoints
