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

end Universe.ResearchPoints
