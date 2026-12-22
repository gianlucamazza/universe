/- Exact certificate points for reviewed 2.0 research. -/
import Universe.VisibilityBounds
import Universe.Objectivity
import Universe.Identifiability
import Universe.FiniteIdentifiability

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

end Universe.ResearchPoints
