/-
Una misura razionale dell'informazione sul ramo, a prior uguali:
metà della discriminazione triangolare. Il contributo condizionato
è una varianza, senza ipotesi d'indipendenza.
-/
import Universe.FiniteIdentifiability

namespace Universe.ObserverInformation

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.FiniteIdentifiability (sum_add)
open Universe.LocalRecovery (normSq)
open Universe.Recoverability (total)

variable {X Y : Type}

def bias (p q : Rat) : Rat := (p - q) / (p + q)

def energy (p q : Rat) : Rat := (p + q) * (bias p q * bias p q)

def information (xs : List X) (P Q : X → Rat) : Rat :=
  sum xs (fun x => energy (P x) (Q x)) / 2

def residual (p q P Q : Rat) : Rat :=
  (p + q) * ((bias p q - bias P Q) * (bias p q - bias P Q))

theorem bias_weight (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q) * bias p q = p-q := by
  by_cases h : p+q = 0
  · have e : p = q := by grind
    simp [bias, e] <;> grind
  · have i := Rat.mul_inv_cancel _ h
    rw [bias, Rat.div_def]
    grind

theorem residual_nonneg (p q P Q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ residual p q P Q := Rat.mul_nonneg (Rat.add_nonneg hp hq) (sq_nonneg _)

private theorem sum_sub (xs : List X) (p q : X → Rat) :
    sum xs (fun x => p x - q x) = sum xs p - sum xs q := by
  induction xs with
  | nil => simp [sum] <;> grind
  | cons x xs ih => rw [sum_cons, sum_cons, sum_cons, ih]; grind

private theorem cell (p q P Q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    residual p q P Q = energy p q - 2 * bias P Q * (p-q) +
      (bias P Q * bias P Q) * (p+q) := by
  have h := bias_weight p q hp hq
  unfold residual energy
  have e : (p+q) * ((bias p q - bias P Q)*(bias p q - bias P Q)) =
      (p+q) * (bias p q*bias p q) - 2 * bias P Q * ((p+q)*bias p q) +
      (bias P Q*bias P Q)*(p+q) := by grind
  rw [e, h]

/-- Exact conditional variance identity for a single fiber. -/
theorem row_identity (ys : List Y) (p q : Y → Rat) (hp : ∀ y, 0 ≤ p y)
    (hq : ∀ y, 0 ≤ q y) :
    sum ys (fun y => residual (p y) (q y) (sum ys p) (sum ys q)) =
      sum ys (fun y => energy (p y) (q y)) - energy (sum ys p) (sum ys q) := by
  let P := sum ys p
  let Q := sum ys q
  let B := bias P Q
  have hP := sum_nonneg ys p fun y _ => hp y
  have hQ := sum_nonneg ys q fun y _ => hq y
  have h := bias_weight P Q hP hQ
  change sum ys (fun y => residual (p y) (q y) P Q) =
    sum ys (fun y => energy (p y) (q y)) - energy P Q
  rw [sum_congr _ _ (fun y => energy (p y) (q y) - (2*B)*(p y-q y) +
      (B*B)*(p y+q y)) (fun y _ => cell _ _ _ _ (hp y) (hq y)),
    sum_add, sum_sub, sum_mul, sum_mul, sum_sub, sum_add]
  change sum ys (fun y => energy (p y) (q y)) - 2*B*(P-Q) + B*B*(P+Q) =
    sum ys (fun y => energy (p y) (q y)) - energy P Q
  change (P+Q)*B = P-Q at h
  change _ = sum ys (fun y => energy (p y) (q y)) - (P+Q)*(B*B)
  grind

/-- Additive increment along an ordered refinement:
the residual variance is exactly the information gain. -/
theorem contribution (xs : List X) (ys : List Y) (P Q : X → Y → Rat)
    (hp : ∀ x y, 0 ≤ P x y) (hq : ∀ x y, 0 ≤ Q x y) :
    information (pairs xs ys) (fun o => P o.1 o.2) (fun o => Q o.1 o.2) -
      information xs (fun x => sum ys (P x)) (fun x => sum ys (Q x)) =
    sum xs (fun x => sum ys (fun y =>
      residual (P x y) (Q x y) (sum ys (P x)) (sum ys (Q x)))) / 2 := by
  unfold information
  rw [sum_pairs, sum_congr xs _ (fun x => sum ys (fun y => energy (P x y) (Q x y)) -
      energy (sum ys (P x)) (sum ys (Q x))) (fun x _ => row_identity ys _ _ (hp x) (hq x)),
    sum_sub]
  grind

theorem monotone (xs : List X) (ys : List Y) (P Q : X → Y → Rat)
    (hp : ∀ x y, 0 ≤ P x y) (hq : ∀ x y, 0 ≤ Q x y) :
    information xs (fun x => sum ys (P x)) (fun x => sum ys (Q x)) ≤
      information (pairs xs ys) (fun o => P o.1 o.2) (fun o => Q o.1 o.2) := by
  have h := contribution xs ys P Q hp hq
  have nn := sum_nonneg xs (fun x => sum ys (fun y =>
      residual (P x y) (Q x y) (sum ys (P x)) (sum ys (Q x)))) fun x _ =>
    sum_nonneg ys _ fun y _ => residual_nonneg _ _ _ _ (hp x y) (hq x y)
  grind

private theorem member_le_sum (xs : List X) (f : X → Rat) (hf : ∀ x, 0 ≤ f x)
    (x : X) (hx : x ∈ xs) : f x ≤ sum xs f := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; have := sum_nonneg ys f fun z _ => hf z; grind
    · have h := ih e
      have := hf y
      grind

private theorem residual_zero (p q P Q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hsub : p+q ≤ P+Q) :
    residual p q P Q = 0 ↔ p*Q = q*P := by
  by_cases h0 : p+q = 0
  · have ep : p = 0 := by grind
    have eq : q = 0 := by grind
    simp [ep, eq, residual] <;> grind
  have h1 : P+Q ≠ 0 := by grind
  have w := bias_weight p q hp hq
  have W := bias_weight P Q hP hQ
  have cross : (p+q)*(P+Q)*(bias p q - bias P Q) = 2*(p*Q-q*P) := by
    calc
      _ = (P+Q)*((p+q)*bias p q) - (p+q)*((P+Q)*bias P Q) := by grind
      _ = _ := by rw [w, W]; grind
  constructor
  · intro h
    unfold residual at h
    obtain k | k := Rat.mul_eq_zero.mp h
    · exact False.elim (h0 k)
    · obtain k | k := Rat.mul_eq_zero.mp k <;> grind
  · intro h
    have e : (p+q)*(P+Q)*(bias p q-bias P Q) = 0 := by rw [cross, h]; grind
    obtain e | e := Rat.mul_eq_zero.mp e
    · rcases Rat.mul_eq_zero.mp e with e | e
      · exact False.elim (h0 e)
      · exact False.elim (h1 e)
    · unfold residual; rw [e]; grind

/-- Zero conditional variance agrees with the existing likelihood-ratio
criterion, including zero masses. -/
theorem row_zero (ys : List Y) (p q : Y → Rat) (hp : ∀ y, 0 ≤ p y)
    (hq : ∀ y, 0 ≤ q y) :
    sum ys (fun y => residual (p y) (q y) (sum ys p) (sum ys q)) = 0 ↔
      ∀ y ∈ ys, p y * sum ys q = q y * sum ys p := by
  let r := fun y => residual (p y) (q y) (sum ys p) (sum ys q)
  have nn (y : Y) : 0 ≤ r y := residual_nonneg _ _ _ _ (hp y) (hq y)
  have H (y : Y) (hy : y ∈ ys) : r y = 0 ↔ p y * sum ys q = q y * sum ys p := by
    apply residual_zero _ _ _ _ (hp y) (hq y)
      (sum_nonneg _ _ fun y _ => hp y) (sum_nonneg _ _ fun y _ => hq y)
    have h1 := member_le_sum ys p hp y hy
    have h2 := member_le_sum ys q hq y hy
    grind
  change sum ys r = 0 ↔ _
  constructor
  · intro h y hy
    have k := member_le_sum ys r nn y hy
    exact (H y hy).1 (by have := nn y; grind)
  · intro h
    have e := sum_congr ys r (fun _ => 0) fun y hy => (H y hy).2 (h y hy)
    rw [e, Universe.FiniteIdentifiability.sum_const, Rat.mul_zero]

/-- For every pair of branch laws, the conditional increment vanishes
exactly when no new likelihood-ratio distinction is introduced. -/
theorem zero_iff (xs : List X) (ys : List Y) (P Q : X → Y → Rat)
    (hp : ∀ x y, 0 ≤ P x y) (hq : ∀ x y, 0 ≤ Q x y) :
    information (pairs xs ys) (fun o => P o.1 o.2) (fun o => Q o.1 o.2) =
      information xs (fun x => sum ys (P x)) (fun x => sum ys (Q x)) ↔
    ¬ Universe.ObserverContribution.Informative xs ys P Q := by
  let R := fun x => sum ys (fun y =>
    residual (P x y) (Q x y) (sum ys (P x)) (sum ys (Q x)))
  have h := contribution xs ys P Q hp hq
  have nn (x : X) : 0 ≤ R x := sum_nonneg _ _ fun y _ =>
    residual_nonneg _ _ _ _ (hp x y) (hq x y)
  change _ - _ = sum xs R / 2 at h
  constructor
  · intro e inf
    rw [e] at h
    have h0 : sum xs R = 0 := by grind
    obtain ⟨x, hx, y, hy, y', hy', ne⟩ := inf
    have hR := member_le_sum xs R nn x hx
    have hr : R x = 0 := by have := nn x; grind
    have rows := (row_zero ys (P x) (Q x) (hp x) (hq x)).1 hr
    have a := rows y hy
    have b := rows y' hy'
    let A := sum ys (P x)
    let B := sum ys (Q x)
    change P x y * B = Q x y * A at a
    change P x y' * B = Q x y' * A at b
    have dA := member_le_sum ys (P x) (hp x) y hy
    have dB := member_le_sum ys (Q x) (hq x) y hy
    have dA' := member_le_sum ys (P x) (hp x) y' hy'
    have dB' := member_le_sum ys (Q x) (hq x) y' hy'
    have nP := hp x y
    have nQ := hq x y
    have nP' := hp x y'
    have nQ' := hq x y'
    by_cases hA : A = 0
    · change P x y ≤ A at dA
      change P x y' ≤ A at dA'
      have e1 : P x y = 0 := by grind
      have e2 : P x y' = 0 := by grind
      exact ne (by rw [e1, e2]; grind)
    · have k : A * (P x y * Q x y' - P x y' * Q x y) = 0 := by grind
      exact (Rat.mul_eq_zero.mp k).elim hA (fun k => ne (by grind))
  · intro ni
    have eq (x : X) (hx : x ∈ xs) : R x = 0 := by
      apply (row_zero ys _ _ (hp x) (hq x)).2
      intro y hy
      rw [← sum_mul, ← sum_mul]
      apply sum_congr
      intro y' hy'
      apply Classical.byContradiction
      intro e
      exact ni ⟨x,hx,y,hy,y',hy',by grind⟩
    have z := sum_congr xs R (fun _ => 0) eq
    rw [Universe.FiniteIdentifiability.sum_const, Rat.mul_zero] at z
    rw [z] at h
    grind

def credit (p q : Rat) : Rat := p*q/(p+q)

private theorem credit_weight (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)*credit p q = p*q := by
  by_cases h : p+q = 0
  · have e : p = 0 := by grind
    rw [e]; simp [credit] <;> grind
  · have i := Rat.mul_inv_cancel _ h
    rw [credit, Rat.div_def]
    grind

private theorem credit_nonneg (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ credit p q := by
  by_cases h : p+q = 0
  · have e : p = 0 := by grind
    rw [e]; simp [credit, Rat.div_def] <;> grind
  · have hpos : 0 < p+q := by grind
    rw [credit, Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg hp hq) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))

private theorem energy_credit (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    energy p q = (p+q)-4*credit p q := by
  by_cases h : p+q = 0
  · have e : p = 0 := by grind
    have e' : q = 0 := by grind
    rw [e,e']; decide +kernel
  · have w := bias_weight p q hp hq
    have c := credit_weight p q hp hq
    unfold energy
    have h' : (p+q)*((p+q)*(bias p q*bias p q) - ((p+q)-4*credit p q)) = 0 := by
      calc
        _ = ((p+q)*bias p q)*((p+q)*bias p q) - (p+q)*(p+q) +
          4*((p+q)*credit p q) := by grind
        _ = _ := by rw [w, c]; grind
    exact (Rat.mul_eq_zero.mp h').elim (fun e => False.elim (h e)) (by intro e; grind)

private theorem gain_credit (xs : List X) (P Q : X → Rat) (G : X → Gauss)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hg : ∀ x ∈ xs, normSq (G x) ≤ P x * Q x) :
    normSq (total xs G) ≤ sum xs (fun x => P x+Q x) * sum xs (fun x => credit (P x) (Q x)) := by
  induction xs with
  | nil => exact (show normSq 0 ≤ 0*0 by decide +kernel)
  | cons x xs ih =>
    have h := hg x (List.mem_cons_self ..)
    rw [← credit_weight (P x) (Q x) (hp x) (hq x)] at h
    have h' := ih fun y hy => hg y (List.mem_cons_of_mem _ hy)
    exact schwarz_add _ _ _ _ _ _ (Rat.add_nonneg (hp x) (hq x))
      (credit_nonneg _ _ (hp x) (hq x))
      (sum_nonneg _ _ fun y _ => Rat.add_nonneg (hp y) (hq y))
      (sum_nonneg _ _ fun y _ => credit_nonneg _ _ (hp y) (hq y))
      h h'

/-- Rational quadratic complementarity. For normalized pointer laws and
any compatible complex gain, visibility² + branch information ≤ 1.
The contribution need not equal the true change in optimal visibility. -/
theorem visibility_information (xs : List X) (P Q : X → Rat) (G : X → Gauss)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1)
    (hg : ∀ x ∈ xs, normSq (G x) ≤ P x * Q x) :
    normSq (total xs G) + information xs P Q ≤ 1 := by
  have v := gain_credit xs P Q G hp hq hg
  rw [sum_add, nP, nQ] at v
  unfold information
  rw [sum_congr _ _ (fun x => P x + Q x - 4*credit (P x) (Q x))
    (fun x _ => energy_credit _ _ (hp x) (hq x)), sum_sub, sum_add, nP,nQ,sum_mul]
  grind

/-- At equal prior the branch information lies between zero and one. -/
theorem information_range (xs : List X) (P Q : X → Rat)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (nP : sum xs P = 1) (nQ : sum xs Q = 1) :
    0 ≤ information xs P Q ∧ information xs P Q ≤ 1 := by
  have h := visibility_information xs P Q (fun _ => 0) hp hq nP nQ
    (fun x _ => by exact (show normSq 0 ≤ P x * Q x from
      Rat.le_trans (by decide +kernel) (Rat.mul_nonneg (hp x) (hq x))))
  rw [Universe.Recoverability.total_zeros] at h
  have z : normSq 0 = 0 := by decide +kernel
  rw [z] at h
  have nn := sum_nonneg xs (fun x => energy (P x) (Q x)) fun x _ =>
    Rat.mul_nonneg (Rat.add_nonneg (hp x) (hq x)) (sq_nonneg _)
  unfold information at *
  grind

/-- The complementarity bound for the actual grouped contributions
of surviving pointer readers (including correlated readers). -/
theorem readers_visibility [DecidableEq X] (xs : List X) (hx : xs.Nodup)
    (l : List (Share X)) (all : ∀ c ∈ l, c.key ∈ xs)
    (nP : sum xs (massP l) = 1) (nQ : sum xs (massQ l) = 1) :
    normSq (gain l) + information xs (massP l) (massQ l) ≤ 1 := by
  rw [grouped xs hx l all]
  refine visibility_information xs (massP l) (massQ l) (gainAt l) ?_ ?_ nP nQ ?_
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
  · intro x _
    exact bin l x

end Universe.ObserverInformation
