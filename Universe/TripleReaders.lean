/-
Tre lettori correlati a errore individuale fissato.

Con parità pari nel ramo 0 e dispari nel ramo 1, gli esiti congiunti
sono disgiunti. Nei due rami le leggi sono speculari: la parola costante
ha massa 1 - 3e/2, le altre tre parole della parità corretta hanno e/2.
-/
import Universe.ReaderIndependence
import Universe.ObserverInformation
import Universe.AdaptivePhase

namespace Universe.TripleReaders

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.LocalRecovery (normSq normSq_nonneg)

abbrev Word := Bool × Bool × Bool

def words : List Word :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def parity (w : Word) : Bool := w.1 ^^ w.2.1 ^^ w.2.2

def law (e : Rat) (branch : Bool) (w : Word) : Rat :=
  if parity w = branch then
    if w = (branch,branch,branch) then 1 - 3*e/2 else e/2
  else 0

/-- All additional readers copy the third bit, on separate sites. -/
def bit (w : Word) : Nat → Bool
  | 0 => w.1
  | 1 => w.2.1
  | _ => w.2.2

def singleError (e : Rat) (branch : Bool) (i : Nat) : Rat :=
  sum words fun w => if bit w i = branch then 0 else law e branch w

theorem words_nodup : words.Nodup := by decide +kernel

theorem all_words (w : Word) : w ∈ words := by
  obtain ⟨x,y,z⟩ := w
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem law_nonneg (e : Rat) (he : 0 ≤ e) (hmax : 2*e ≤ 1) (branch : Bool) (w : Word) :
    0 ≤ law e branch w := by
  unfold law
  split
  · split <;> grind
  · exact Rat.le_refl

theorem law_total (e : Rat) (branch : Bool) : sum words (law e branch) = 1 := by
  cases branch <;> simp [words, sum, law, parity] <;> grind

theorem marginal_error (e : Rat) (branch : Bool) (i : Nat) :
    singleError e branch i = e := by
  cases branch <;> cases i with
  | zero => simp [singleError, words, sum, bit, law, parity] <;> grind
  | succ i =>
    cases i <;> simp [singleError, words, sum, bit, law, parity] <;> grind

theorem disjoint_support (e : Rat) (w : Word) : law e false w * law e true w = 0 := by
  unfold law
  cases parity w <;> simp

theorem exact_zero (e : Rat) : Exact words (law e false) (law e true) 0 := by
  have sq (w : Word) : law e false w * law e true w = 0 := disjoint_support e w
  refine ⟨⟨fun _ => 0, ?_, by decide +kernel⟩, ⟨fun _ => 0, ?_, by decide +kernel⟩⟩
  · intro w _
    rw [sq]
    exact ⟨Rat.le_refl, by simp⟩
  · intro w _
    rw [sq]
    exact ⟨Rat.le_refl, by simp⟩

theorem least_zero (e : Rat) (t : Rat) (h : Upper words (law e false) (law e true) t) :
    0 ≤ t ∧ 0 ≤ t*t :=
  ⟨lower_le_upper (exact_zero e).1 h, sq_nonneg t⟩

/-- The uniform-prior conditional errors of the joint parity decoder vanish. -/
theorem parity_error (e : Rat) (branch : Bool) :
    sum words (fun w => if parity w = branch then 0 else law e branch w) = 0 := by
  apply (sum_congr _ _ (fun _ => 0) ?_).trans (by decide +kernel)
  intro w _
  by_cases h : parity w = branch <;> simp [law, h]


private theorem energy_disjoint (p q : Rat) (h : p*q = 0) :
    Universe.ObserverInformation.energy p q = p+q := by
  rcases Rat.mul_eq_zero.mp h with hp | hq
  · subst p
    by_cases hq : q = 0
    · subst q; decide +kernel
    · have h := Rat.mul_inv_cancel q hq
      unfold Universe.ObserverInformation.energy Universe.ObserverInformation.bias
      rw [Rat.div_def]
      grind
  · subst q
    by_cases hp : p = 0
    · subst p; decide +kernel
    · have h := Rat.mul_inv_cancel p hp
      unfold Universe.ObserverInformation.energy Universe.ObserverInformation.bias
      rw [Rat.div_def]
      grind

theorem information_one (e : Rat) :
    Universe.ObserverInformation.information words (law e false) (law e true) = 1 := by
  unfold Universe.ObserverInformation.information
  have h := sum_congr words
    (fun w => Universe.ObserverInformation.energy (law e false w) (law e true w))
    (fun w => law e false w + law e true w)
    (fun w _ => energy_disjoint _ _ (disjoint_support e w))
  rw [h, Universe.FiniteIdentifiability.sum_add, law_total, law_total]
  decide +kernel

/-- Every compatible collection of gains with these joint masses vanishes. -/
theorem no_visibility (e : Rat) (l : List (Share Word))
    (p : ∀ w, massP l w = law e false w) (q : ∀ w, massQ l w = law e true w) :
    gain l = 0 := by
  have upper : Upper words (massP l) (massQ l) 0 := by
    refine ⟨fun _ => 0, ?_, by decide +kernel⟩
    intro w _
    rw [p, q, disjoint_support]
    exact ⟨Rat.le_refl, by simp⟩
  have h := joint_bound words words_nodup l (fun s _ => all_words s.key) 0 upper
  have n := normSq_nonneg (gain l)
  have z : normSq (gain l) = 0 := by grind
  exact Universe.LocalRecovery.normSq_eq_zero z


/-- If the joint records remain out of reach, every allowed adaptive
quadrature decision has equal-prior error 1/2, however many fresh copies. -/
theorem phase_unidentifiable (e : Rat) (l : List (Share Word))
    (p : ∀ w, massP l w = law e false w) (q : ∀ w, massQ l w = law e true w)
    (choose : List Bool → Universe.FiniteIdentifiability.Quadrature) (z w : Gauss)
    (hz : normSq z = 1) (hw : normSq w = 1) (guess : List Bool → Bool) (n : Nat) :
    Universe.AdaptivePhase.risk choose (gain l) z w guess n [] 1 1 = 1 := by
  have g := no_visibility e l p q
  rw [g]
  have h := Universe.AdaptivePhase.adaptive_samples choose (0 : Gauss) z w 0
    (by decide +kernel) (by decide +kernel) hz hw guess n
  let W := Universe.AdaptivePhase.risk choose (0 : Gauss) z w guess n [] 1 1
  change 4 * ((1-W)*(1-W)) ≤ n * (0 * normSq (z-w)) at h
  change W = 1
  have nn := sq_nonneg (1-W)
  have hz0 : (1-W)*(1-W) = 0 := by grind
  have hsub : 1-W = 0 := by
    rcases Rat.mul_eq_zero.mp hz0 with h | h <;> exact h
  grind

open Universe.FragmentBudget Universe.Interference Universe.Identifiability

/-- A rational normalized state with a fourth, unobserved, basis bit.
The two rows with word 000 (and with 111) distinguish that bit. -/
def witness : List Row :=
  [⟨bit (false,false,false), ⟨6/10,3/10⟩, 0⟩,
   ⟨bit (false,false,false), ⟨1/10,0⟩, 0⟩,
   ⟨bit (false,true,true), ⟨3/10,3/10⟩, 0⟩,
   ⟨bit (true,false,true), ⟨3/10,3/10⟩, 0⟩,
   ⟨bit (true,true,false), ⟨3/10,3/10⟩, 0⟩,
   ⟨bit (true,true,true), 0, ⟨6/10,3/10⟩⟩,
   ⟨bit (true,true,true), 0, ⟨1/10,0⟩⟩,
   ⟨bit (true,false,false), 0, ⟨3/10,3/10⟩⟩,
   ⟨bit (false,true,false), 0, ⟨3/10,3/10⟩⟩,
   ⟨bit (false,false,true), 0, ⟨3/10,3/10⟩⟩]

def parityReader : Fragment :=
  ⟨[0,1,2], fun xs => xs.foldr (fun b p => b ^^ p) false⟩

theorem witness_normalized :
    Normalized (view witness blind) ∧ overlap (view witness blind) = 0 ∧
    Universe.Interference.total wrong (view witness parityReader) = 0 := by
  unfold Normalized
  decide +kernel

/-- Extra readers copy bit 2; every single site has the same error.
Rows distinguish basis configurations not observed by these readers. -/
theorem witness_individual (i : Nat) :
    Universe.Interference.total wrong (view witness (reader i)) = 2*(9/25) := by
  cases i with
  | zero => decide +kernel
  | succ i =>
    cases i with
    | zero => decide +kernel
    | succ i =>
      change Universe.Interference.total wrong (view witness (reader 2)) = 2*(9/25)
      decide +kernel


/-- Conditional masses of the observed triple, before averaging priors. -/
def witnessMass (branch : Bool) (w : Word) : Rat :=
  sum witness (fun r =>
    if (r.bits 0,r.bits 1,r.bits 2) = w then
      if branch then normSq r.v else normSq r.u
    else 0)

theorem witness_law (branch : Bool) (w : Word) :
    witnessMass branch w = law (9/25) branch w := by
  obtain ⟨x,y,z⟩ := w
  cases branch <;> cases x <;> cases y <;> cases z <;> decide +kernel


/-- The two conditional laws are bitwise mirrors, even at the zero minimum. -/
theorem mirror (e : Rat) (w : Word) :
    law e false w = law e true (!w.1,!w.2.1,!w.2.2) := by
  obtain ⟨x,y,z⟩ := w
  cases x <;> cases y <;> cases z <;> simp [law,parity]

/-- At every admissible symmetric error this explicit pair of probability
laws realizes the smallest possible squared joint-affinity ceiling. -/
theorem realizes_zero (e : Rat) (he : 0 ≤ e) (hmax : 2*e ≤ 1) :
    (∀ branch w, 0 ≤ law e branch w) ∧
    (∀ branch, sum words (law e branch) = 1) ∧
    (∀ branch i, singleError e branch i = e) ∧
    Exact words (law e false) (law e true) 0 ∧
    (∀ t, Upper words (law e false) (law e true) t → 0 ≤ t*t) :=
  ⟨law_nonneg e he hmax, law_total e, marginal_error e, exact_zero e,
    fun t h => (least_zero e t h).2⟩

end Universe.TripleReaders
