/-
Complementarità robusta per un decodificatore binario arbitrario.
I registri superstiti sono immutabili e inaccessibili durante il recupero.
-/
import Universe.ObserverInformation
import Universe.MixedStrategies

namespace Universe.DecoderRobustness

open Universe.Ring Universe.JointReaders Universe.ObserverInformation
open Universe.Recoverability (total)
open Universe.LocalRecovery (normSq normSq_nonneg)

variable {X : Type}

/-- Twice the equal-prior probability of a wrong branch decision. -/
def wrongMass (xs : List X) (P Q : X → Rat) (d : X → Bool) : Rat :=
  sum xs fun x => if d x then P x else Q x

def signed (p q : Rat) (d : Bool) : Rat :=
  if d then q-p else p-q

private theorem signed_identity (xs : List X) (P Q : X → Rat) (d : X → Bool) :
    sum xs (fun x => signed (P x) (Q x) (d x)) =
      sum xs P + sum xs Q - 2*wrongMass xs P Q d := by
  induction xs with
  | nil => simp [sum, wrongMass]; decide +kernel
  | cons x xs ih =>
    unfold wrongMass at ih ⊢
    rw [sum_cons, sum_cons, sum_cons, sum_cons, ih]
    cases d x <;> simp [signed] <;> grind

private theorem cell (p q : Rat) (d : Bool) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    normSq ⟨signed p q d,0⟩ ≤ (p+q)*energy p q := by
  have h := bias_weight p q hp hq
  have eq : (p+q)*energy p q = ((p+q)*bias p q)*((p+q)*bias p q) := by
    unfold energy; grind
  rw [eq, h]
  unfold normSq signed
  cases d <;> simp <;> grind

private theorem signed_bound (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) :
    normSq (total xs (fun x => (⟨signed (P x) (Q x) (d x),0⟩ : Gauss))) ≤
      sum xs (fun x => P x+Q x) * sum xs (fun x => energy (P x) (Q x)) := by
  induction xs with
  | nil => exact (show normSq 0 ≤ 0*0 by decide +kernel)
  | cons x xs ih =>
    have h := cell (P x) (Q x) (d x) (hp x) (hq x)
    exact schwarz_add _ _ _ _ _ _ (Rat.add_nonneg (hp x) (hq x))
      (Rat.mul_nonneg (Rat.add_nonneg (hp x) (hq x)) (sq_nonneg _))
      (sum_nonneg _ _ fun y _ => Rat.add_nonneg (hp y) (hq y))
      (sum_nonneg _ _ fun y _ => Rat.mul_nonneg (Rat.add_nonneg (hp y) (hq y)) (sq_nonneg _))
      h ih

/-- Every decoder's squared equal-prior decision bias is bounded by the
joint triangular information, including asymmetric conditional errors. -/
theorem decoder_information (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1) :
    (1-wrongMass xs P Q d)*(1-wrongMass xs P Q d) ≤ information xs P Q := by
  have h := signed_bound xs P Q d hp hq
  rw [total_real, signed_identity, Universe.FiniteIdentifiability.sum_add, nP, nQ] at h
  unfold information normSq at *
  simp at h
  grind

/-- For any compatible gain and any binary branch decoder, V² ≤ 4e(1-e),
where e is the equal-prior probability of decoder error. No independence. -/
theorem decoder_visibility (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (G : X → Gauss) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (hg : ∀ x ∈ xs, normSq (G x) ≤ P x*Q x) :
    normSq (total xs G) ≤ wrongMass xs P Q d * (2-wrongMass xs P Q d) := by
  have h := decoder_information xs P Q d hp hq nP nQ
  have v := visibility_information xs P Q G hp hq nP nQ hg
  grind

/-- A certified upper decoder error e ≤ 1/2 is sufficient. -/
theorem error_ceiling (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (G : X → Gauss) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (hg : ∀ x ∈ xs, normSq (G x) ≤ P x*Q x)
    (e : Rat) (he : 2*e ≤ 1) (herr : wrongMass xs P Q d ≤ 2*e) :
    normSq (total xs G) ≤ 4*e*(1-e) := by
  have v := decoder_visibility xs P Q d G hp hq nP nQ hg
  have h := Rat.mul_nonneg (show 0 ≤ 2*e-wrongMass xs P Q d by grind)
    (show 0 ≤ 2-2*e-wrongMass xs P Q d by grind)
  grind

/-- The decoder error certificate directly bounds deterministic adaptive
phase identifiability on fresh copies. -/
theorem decoder_samples (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (G : X → Gauss) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (hg : ∀ x ∈ xs, normSq (G x) ≤ P x*Q x)
    (e : Rat) (he : 2*e ≤ 1) (herr : wrongMass xs P Q d ≤ 2*e)
    (choose : List Bool → Universe.FiniteIdentifiability.Quadrature)
    (z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1)
    (guess : List Bool → Bool) (n : Nat) :
    let W := Universe.AdaptivePhase.risk choose (total xs G) z w guess n [] 1 1
    4*((1-W)*(1-W)) ≤ n*(4*e*(1-e)*normSq (z-w)) := by
  have h := error_ceiling xs P Q d G hp hq nP nQ hg e he herr
  have h1 : 4*e*(1-e) ≤ 1 := by have := sq_nonneg (1-2*e); grind
  exact Universe.AdaptivePhase.adaptive_samples choose (total xs G) z w _ h
    (Rat.le_trans h h1) hz hw guess n

/-- The same certified bound for the actual grouped contributions. -/
theorem readers_ceiling [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (l : List (Share X)) (all : ∀ c ∈ l, c.key ∈ xs) (d : X → Bool)
    (nP : sum xs (massP l) = 1) (nQ : sum xs (massQ l) = 1)
    (e : Rat) (he : 2*e ≤ 1) (herr : wrongMass xs (massP l) (massQ l) d ≤ 2*e) :
    normSq (gain l) ≤ 4*e*(1-e) := by
  rw [grouped xs distinct l all]
  refine error_ceiling xs (massP l) (massQ l) d (gainAt l) ?_ ?_ nP nQ
    (fun x _ => bin l x) e he herr
  · intro x
    unfold massP
    apply sum_nonneg
    intro c _
    split
    · exact c.hp
    · exact Rat.le_refl
  · intro x
    unfold massQ
    apply sum_nonneg
    intro c _
    split
    · exact c.hq
    · exact Rat.le_refl

/-- Finite randomized mixtures of adaptive quadrature policies obey
the same bound, with independent strategy weights. -/
theorem decoder_mixed_samples (xs : List X) (P Q : X → Rat) (d : X → Bool)
    (G : X → Gauss) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (hg : ∀ x ∈ xs, normSq (G x) ≤ P x*Q x)
    (e : Rat) (he : 2*e ≤ 1) (herr : wrongMass xs P Q d ≤ 2*e)
    (m : List Universe.MixedStrategies.Strategy)
    (z w : Gauss) (hz : normSq z = 1) (hw : normSq w = 1)
    (h0 : ∀ s ∈ m, 0 ≤ s.weight)
    (h1 : sum m Universe.MixedStrategies.Strategy.weight = 1) (n : Nat) :
    let W := Universe.MixedStrategies.mixedRisk m (total xs G) z w n
    4*((1-W)*(1-W)) ≤ n*(4*e*(1-e)*normSq (z-w)) := by
  have h := error_ceiling xs P Q d G hp hq nP nQ hg e he herr
  have hmax : 4*e*(1-e) ≤ 1 := by have := sq_nonneg (1-2*e); grind
  exact Universe.MixedStrategies.mixed_samples m (total xs G) z w _ h
    (Rat.le_trans h hmax) hz hw h0 h1 n

/-- Symmetric branch-law mixing, not an assumption about a physical channel. -/
def mix (delta p q : Rat) : Rat := (1-delta)*p+delta*q

theorem mix_normalized (xs : List X) (P Q : X → Rat) (delta : Rat)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1) :
    sum xs (fun x => mix delta (P x) (Q x)) = 1 := by
  unfold mix
  rw [Universe.FiniteIdentifiability.sum_add, sum_mul, sum_mul, nP, nQ]
  grind

theorem mix_nonneg (delta p q : Rat) (hd : 0 ≤ delta) (hm : delta ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ mix delta p q := by
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) hp) (Rat.mul_nonneg hd hq)

private theorem mixture_wrong_identity (xs : List X) (P Q : X → Rat)
    (d : X → Bool) (delta : Rat) :
    wrongMass xs (fun x => mix delta (P x) (Q x))
      (fun x => mix delta (Q x) (P x)) d =
    delta*(sum xs P+sum xs Q)+(1-2*delta)*wrongMass xs P Q d := by
  induction xs with
  | nil => simp [wrongMass, sum]; grind
  | cons x xs ih =>
    unfold wrongMass at ih ⊢
    rw [sum_cons, sum_cons, sum_cons, sum_cons, ih]
    cases d x <;> simp [mix] <;> grind

/-- Symmetric mixing takes a decoder with error a to error delta+(1-2delta)a. -/
theorem mixture_wrong (xs : List X) (P Q : X → Rat)
    (d : X → Bool) (delta : Rat) (nP : sum xs P = 1) (nQ : sum xs Q = 1) :
    wrongMass xs (fun x => mix delta (P x) (Q x))
      (fun x => mix delta (Q x) (P x)) d =
    2*delta+(1-2*delta)*wrongMass xs P Q d := by
  rw [mixture_wrong_identity, nP, nQ]; grind

private theorem mix_energy (delta p q : Rat) (hd : 0 ≤ delta) (hm : delta ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    energy (mix delta p q) (mix delta q p) = (1-2*delta)*(1-2*delta)*energy p q := by
  let a := mix delta p q
  let b := mix delta q p
  have ab : a+b = p+q := by dsimp [a,b,mix]; grind
  have diff : a-b = (1-2*delta)*(p-q) := by dsimp [a,b,mix]; grind
  have ha := mix_nonneg delta p q hd hm hp hq
  have hb := mix_nonneg delta q p hd hm hq hp
  have h := bias_weight p q hp hq
  have hh := bias_weight a b ha hb
  rw [ab, diff] at hh
  change energy a b = _
  by_cases zero : p+q = 0
  · unfold energy
    rw [ab, zero]
    simp
  have eq : (p+q)*(bias a b - (1-2*delta)*bias p q) = 0 := by
    calc
      _ = (p+q)*bias a b - (1-2*delta)*((p+q)*bias p q) := by grind
      _ = _ := by rw [hh,h]; grind
  have z : bias a b - (1-2*delta)*bias p q = 0 := (Rat.mul_eq_zero.mp eq).resolve_left zero
  have eq' : bias a b = (1-2*delta)*bias p q := by grind
  unfold energy
  rw [ab, eq']
  grind

/-- Exact information contraction under symmetric mixing, for any pair
of conditional laws, even if they already overlap. -/
theorem mixture_information (xs : List X) (P Q : X → Rat) (delta : Rat)
    (hd : 0 ≤ delta) (hm : delta ≤ 1)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) :
    information xs (fun x => mix delta (P x) (Q x))
      (fun x => mix delta (Q x) (P x)) =
    (1-2*delta)*(1-2*delta)*information xs P Q := by
  unfold information
  rw [sum_congr _ _ (fun x => (1-2*delta)*(1-2*delta)*energy (P x) (Q x))
    (fun x _ => mix_energy delta (P x) (Q x) hd hm (hp x) (hq x)), sum_mul]
  grind

/-- If the original supports are disjoint and the mixing product has an
exact rational square root, compatible contributions attain the ceiling.
This does not assert existence of a physical recovery gate. -/
theorem mixture_sharp (xs : List X) (P Q : X → Rat) (delta r : Rat)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (disjoint : ∀ x ∈ xs, P x*Q x = 0)
    (root : r*r = delta*(1-delta)) :
    let G := fun x => (⟨r*(P x+Q x),0⟩ : Gauss)
    (∀ x ∈ xs, normSq (G x) = mix delta (P x) (Q x)*mix delta (Q x) (P x)) ∧
    normSq (total xs G) = 4*delta*(1-delta) := by
  dsimp only
  constructor
  · intro x hx
    have d := disjoint x hx
    unfold normSq mix
    change (r*(P x+Q x))*(r*(P x+Q x))+0*0 = _
    calc
      _ = (r*r)*(P x+Q x)*(P x+Q x) := by grind
      _ = _ := by rw [root]; grind
  · rw [total_real, sum_mul, Universe.FiniteIdentifiability.sum_add, nP,nQ]
    unfold normSq
    change (r*(1+1))*(r*(1+1))+0*0 = _
    calc
      _ = 4*(r*r) := by grind
      _ = _ := by rw [root]; grind

/-- A rational compatible-gain witness reaches the decoder ceiling at e=1/5. -/
theorem sharp_example :
    let xs := [false,true]
    let P := fun b => if b then (1/5 : Rat) else 4/5
    let Q := fun b => if b then (4/5 : Rat) else 1/5
    let G := fun _ : Bool => (⟨2/5,0⟩ : Gauss)
    sum xs P = 1 ∧ sum xs Q = 1 ∧
    (∀ b ∈ xs, normSq (G b) ≤ P b * Q b) ∧
    wrongMass xs P Q id = 2/5 ∧
    information xs P Q = 9/25 ∧
    normSq (total xs G) = 16/25 := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro b _
  cases b <;> decide +kernel

end Universe.DecoderRobustness
