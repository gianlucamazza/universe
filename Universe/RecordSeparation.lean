/-
Stessa visibilità, diversa accessibilità del ramo.

I rami `aE + bO` e `bE + aO` sono scritti su registri di parità: `E` e `O`
sono le sovrapposizioni uniformi sulle parole pari e dispari. `isometry` dà
il prodotto interno `2ab`, lo stesso delle copie. `decoded` dà le leggi
dell'etichetta letta su tutti i registri, `(a², b²)` e `(b², a²)`. `hidden`
dice che, escluso anche un solo registro, le matrici ridotte dei due rami
coincidono elemento per elemento: nessun frammento proprio distingue i rami.
`information_samples` unisce `V² + I ≤ 1` al limite sui campioni:
`4 (1 − W)² ≤ n (1 − I) |z − w|²`.
-/
import Universe.AdaptivePhase
import Universe.ObserverInformation

namespace Universe.RecordSeparation

open Universe.Ring Universe.JointReaders Universe.FiniteIdentifiability
open Universe.ObserverInformation Universe.AdaptivePhase
open Universe.LocalRecovery (normSq)
open Universe.Recoverability (total)

/-- The same gain must appear in both parts of the bound. -/
theorem information_samples {X : Type} (xs : List X) (P Q : X → Rat) (G : X → Gauss)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (hc : ∀ x ∈ xs, normSq (G x) ≤ P x * Q x)
    (choose : List Bool → Quadrature) (z w : Gauss)
    (hz : normSq z = 1) (hw : normSq w = 1) (guess : List Bool → Bool) (n : Nat) :
    let W := AdaptivePhase.risk choose (total xs G) z w guess n [] 1 1
    4 * ((1-W)*(1-W)) ≤ n * ((1-information xs P Q) * normSq (z-w)) := by
  have hb := visibility_information xs P Q G hp hq nP nQ hc
  have hi := (information_range xs P Q hp hq nP nQ).1
  exact adaptive_samples choose (total xs G) z w (1-information xs P Q)
    (by grind) (by grind) hz hw guess n

/-- Uniform average over n binary coordinates. -/
def avg : Nat → (List Bool → Rat) → Rat
  | 0, f => f []
  | n+1, f => (avg n (fun x => f (false :: x)) + avg n (fun x => f (true :: x))) / 2

theorem avg_const (n : Nat) (c : Rat) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; grind

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

/-- Common normalization 2^(-(m-1)/2) is accounted for by averaging. -/
def amp (a b : Rat) (x : List Bool) : Rat := if parity x then b else a

/-- One omitted bit t and n further omitted bits. The partial trace entry
for visible strings x,y, scaled by 2^(visible length - 1). -/
def entry (a b : Rat) (x y : List Bool) (n : Nat) : Rat :=
  avg n (fun s =>
    (amp a b (false :: (x ++ s)) * amp a b (false :: (y ++ s)) +
     amp a b (true :: (x ++ s)) * amp a b (true :: (y ++ s))) / 2)

theorem hidden (a b : Rat) (x y : List Bool) (n : Nat) :
    entry a b x y n = entry b a x y n := by
  unfold entry
  apply congrArg (avg n)
  funext s
  cases hx : parity (x ++ s) <;> cases hy : parity (y ++ s) <;>
    simp [amp, parity, hx, hy] <;> grind

/-- Full inner product for n+1 parity registers, summed over the first bit. -/
def inner (a b c d : Rat) (n : Nat) : Rat :=
  avg n (fun s => amp a b (false :: s) * amp c d (false :: s) +
    amp a b (true :: s) * amp c d (true :: s))

theorem isometry (a b c d : Rat) (n : Nat) :
    inner a b c d n = a*c+b*d := by
  unfold inner
  rw [← avg_const n (a*c+b*d)]
  apply congrArg (avg n)
  funext s
  cases h : parity s <;> simp [amp, parity, h] <;> grind

theorem same_risk (a b : Rat) (m : Nat) (choose : List Bool → Quadrature)
    (z w : Gauss) (guess : List Bool → Bool) (n : Nat) :
    AdaptivePhase.risk choose ⟨inner a b b a m,0⟩ z w guess n [] 1 1 =
    AdaptivePhase.risk choose ⟨a*b+b*a,0⟩ z w guess n [] 1 1 := by
  rw [isometry]

/-- For copies, each register reads the repeated label. For parity,
the label requires the whole word. Compute its probability by summing
over the first bit and averaging over the other n bits. -/
def labelMass (a b : Rat) (n : Nat) (bit : Bool) : Rat :=
  let term := fun x => if parity x = bit then amp a b x * amp a b x else 0
  avg n (fun s => term (false :: s) + term (true :: s))

def repeatedMass (a b : Rat) (bit : Bool) : Rat := if bit then b*b else a*a

theorem decoded (a b : Rat) (n : Nat) :
    labelMass a b n = repeatedMass a b := by
  funext bit
  unfold labelMass
  rw [← avg_const n (repeatedMass a b bit)]
  apply congrArg (avg n)
  funext s
  cases h : parity s <;> cases bit <;> simp [amp, parity, h, repeatedMass] <;> grind

theorem same_label_information (a b : Rat) (n : Nat) :
    information [false,true] (labelMass a b n) (labelMass b a n) =
    information [false,true] (repeatedMass a b) (repeatedMass b a) := by
  rw [decoded, decoded]

/-- Every singleton is blind for parity, even when the repeated
label is informative. There are n+2 registers. -/
theorem separation (a b : Rat) (h : a*a ≠ b*b) (n : Nat) :
    repeatedMass a b false ≠ repeatedMass b a false ∧
    (∀ i j : Bool, entry a b [i] [j] n = entry b a [i] [j] n) ∧
    inner a b b a (n+1) = a*b+b*a :=
  ⟨h, fun i j => hidden a b [i] [j] n, isometry a b b a (n+1)⟩

theorem noisy (n : Nat) :
    information [false,true] (labelMass (4/5) (3/5) n) (labelMass (3/5) (4/5) n) = 49/625 ∧
    inner (4/5) (3/5) (3/5) (4/5) n = 24/25 := by
  rw [same_label_information, isometry]
  decide +kernel

end Universe.RecordSeparation
