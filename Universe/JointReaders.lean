/-
Lettori correlati: il limite congiunto sulla visibilità.

Ogni contributo al guadagno porta l'esito `key` letto da tutti gli osservatori
e i suoi due pesi. `P` e `Q` sono le distribuzioni congiunte degli esiti nei
due rami. Il coefficiente di Bhattacharyya `Σ √(P Q)` può essere irrazionale:
lo descriviamo con i suoi maggioranti razionali `Upper`. Nessuna ipotesi
di indipendenza entra nel limite.
-/
import Universe.FragmentBudget
import Universe.Recoverability

namespace Universe.JointReaders

open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero normSq_mul)

variable {X : Type} {n m : Nat}

/-! Somme razionali finite. -/

def sum {α : Type} (s : List α) (f : α → Rat) : Rat := s.foldr (fun i a => f i + a) 0

theorem sum_cons {α : Type} (i : α) (s : List α) (f : α → Rat) :
    sum (i :: s) f = f i + sum s f := rfl

theorem sum_le {α : Type} (s : List α) (f g : α → Rat) (h : ∀ i ∈ s, f i ≤ g i) :
    sum s f ≤ sum s g := by
  induction s with
  | nil => exact Rat.le_refl
  | cons i s ih =>
    have h1 := h i (List.mem_cons_self ..)
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [sum_cons, sum_cons]
    grind

theorem sum_congr {α : Type} (s : List α) (f g : α → Rat) (h : ∀ i ∈ s, f i = g i) :
    sum s f = sum s g :=
  Rat.le_antisymm (sum_le _ _ _ fun i hi => by rw [h i hi]; exact Rat.le_refl)
    (sum_le _ _ _ fun i hi => by rw [h i hi]; exact Rat.le_refl)

theorem sum_nonneg {α : Type} (s : List α) (f : α → Rat) (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ sum s f := by
  induction s with
  | nil => exact Rat.le_refl
  | cons i s ih =>
    exact Rat.add_nonneg (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem sum_mul {α : Type} (s : List α) (c : Rat) (f : α → Rat) :
    sum s (fun i => c * f i) = c * sum s f := by
  induction s with
  | nil => exact (Rat.mul_zero c).symm
  | cons i s ih => rw [sum_cons, sum_cons, ih]; grind

/-- Una somma uguale con termini dominati è uguale termine per termine. -/
theorem sum_tight {α : Type} (s : List α) (f g : α → Rat) (h : ∀ i ∈ s, f i ≤ g i)
    (e : sum s f = sum s g) : ∀ i ∈ s, f i = g i := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h1 := h i (List.mem_cons_self ..)
    have h' : ∀ j ∈ s, f j ≤ g j := fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h2 := sum_le s f g h'
    rw [sum_cons, sum_cons] at e
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · grind
    · exact ih h' (by grind) j hj

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  have := normSq_nonneg ⟨x, 0⟩
  simp [normSq] at this
  grind

theorem le_of_sq {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction
  intro n
  have := Rat.mul_pos (show 0 < a - b by grind) (show 0 < a + b by grind)
  grind

/-! I contributi e i loro esiti. -/

/-- Un contributo `g` al guadagno, con esito `key` e pesi `p`, `q` nei due rami. -/
structure Share (X : Type) where
  key : X
  g : Gauss
  p : Rat
  q : Rat
  hp : 0 ≤ p
  hq : 0 ≤ q
  cs : normSq g ≤ p * q

variable [DecidableEq X]

def gain (l : List (Share X)) : Gauss := total l Share.g
def massP (l : List (Share X)) (x : X) : Rat := sum l fun c => if c.key = x then c.p else 0
def massQ (l : List (Share X)) (x : X) : Rat := sum l fun c => if c.key = x then c.q else 0
/-- Parte del guadagno che proviene dall'esito `x`. -/
def gainAt (l : List (Share X)) (x : X) : Gauss := total l fun c => if c.key = x then c.g else 0

private theorem cross_le (a b : Gauss) (r s : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : normSq a ≤ r * r) (hb : normSq b ≤ s * s) : a.re * b.re + a.im * b.im ≤ r * s := by
  apply le_of_sq (Rat.mul_nonneg hr hs)
  have h1 := Rat.mul_le_mul_of_nonneg_right ha (normSq_nonneg b)
  have h2 := Rat.mul_le_mul_of_nonneg_left hb (sq_nonneg r)
  have h3 := sq_nonneg (a.re * b.im - a.im * b.re)
  unfold normSq at h1 h2
  grind

/-- Disuguaglianza triangolare per moduli con maggioranti razionali. -/
theorem triangle (a b : Gauss) (r s : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : normSq a ≤ r * r) (hb : normSq b ≤ s * s) :
    normSq (a + b) ≤ (r + s) * (r + s) := by
  have := cross_le a b r s hr hs ha hb
  simp only [normSq, Gauss.re_add, Gauss.im_add] at ha hb ⊢
  grind

/-- Cauchy–Schwarz si conserva sommando contributi. -/
theorem schwarz_add (a b : Gauss) (p q p' q' : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (ha : normSq a ≤ p * q) (hb : normSq b ≤ p' * q') :
    normSq (a + b) ≤ (p + p') * (q + q') := by
  have h1 := Rat.mul_nonneg hp hq'
  have h2 := Rat.mul_nonneg hp' hq
  have k : 2 * (a.re * b.re + a.im * b.im) ≤ p * q' + p' * q := by
    apply le_of_sq (Rat.add_nonneg h1 h2)
    have e1 := Rat.mul_le_mul_of_nonneg_right ha (normSq_nonneg b)
    have e2 := Rat.mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg hp hq)
    have e3 := sq_nonneg (a.re * b.im - a.im * b.re)
    have e4 := sq_nonneg (p * q' - p' * q)
    unfold normSq at e1 e2
    grind
  simp only [normSq, Gauss.re_add, Gauss.im_add] at ha hb ⊢
  grind

private theorem mass_nonneg (l : List (Share X)) (x : X) : 0 ≤ massP l x ∧ 0 ≤ massQ l x := by
  constructor <;> apply sum_nonneg <;> intro c _ <;> split
  · exact c.hp
  · exact Rat.le_refl
  · exact c.hq
  · exact Rat.le_refl

/-- In ogni esito il contributo è limitato dalle masse di quell'esito. -/
theorem bin (l : List (Share X)) (x : X) :
    normSq (gainAt l x) ≤ massP l x * massQ l x := by
  induction l with
  | nil => exact (show normSq 0 ≤ 0 * 0 by decide +kernel)
  | cons c l ih =>
    change normSq ((if c.key = x then c.g else 0) + gainAt l x) ≤
      ((if c.key = x then c.p else 0) + massP l x) * ((if c.key = x then c.q else 0) + massQ l x)
    have hn := mass_nonneg l x
    split
    · exact schwarz_add _ _ _ _ _ _ c.hp c.hq hn.1 hn.2 c.cs ih
    · exact schwarz_add _ _ _ _ _ _ Rat.le_refl Rat.le_refl hn.1 hn.2 (by decide +kernel) ih

private theorem indicator (xs : List X) (hx : xs.Nodup) (k : X) (g : Gauss) :
    total xs (fun x => if k = x then g else 0) = if k ∈ xs then g else 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hx
    change (if k = x then g else 0) + total xs _ = _
    rw [ih h2]
    by_cases e : k = x
    · subst e
      simp [h1, Gauss.add_zero]
    · simp [e, Gauss.zero_add]

/-- Il guadagno è la somma sugli esiti, se l'elenco degli esiti è completo. -/
theorem grouped (xs : List X) (hx : xs.Nodup) (l : List (Share X)) (all : ∀ c ∈ l, c.key ∈ xs) :
    gain l = total xs (gainAt l) := by
  unfold gain gainAt
  rw [total_comm]
  apply total_congr
  intro c hc
  rw [indicator xs hx, ite_eq_left (all c hc)]

/-! Il limite congiunto. -/

def Covers (xs : List X) (P Q r : X → Rat) : Prop :=
  ∀ x ∈ xs, 0 ≤ r x ∧ P x * Q x ≤ r x * r x

/-- `t` maggiora `Σ √(P Q)`: radici per eccesso `r`, tutte razionali. -/
def Upper (xs : List X) (P Q : X → Rat) (t : Rat) : Prop :=
  ∃ r, Covers xs P Q r ∧ sum xs r ≤ t

omit [DecidableEq X] in
private theorem total_bound (xs : List X) (G : X → Gauss) (r : X → Rat)
    (h : ∀ x ∈ xs, 0 ≤ r x ∧ normSq (G x) ≤ r x * r x) :
    normSq (total xs G) ≤ sum xs r * sum xs r := by
  induction xs with
  | nil => exact (show normSq 0 ≤ 0 * 0 by decide +kernel)
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hs : ∀ y ∈ xs, 0 ≤ r y ∧ normSq (G y) ≤ r y * r y :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact triangle _ _ _ _ hx.1 (sum_nonneg _ _ fun y hy => (hs y hy).1) hx.2 (ih hs)

/-- Limite generale: vale per qualunque correlazione fra gli osservatori. -/
theorem joint_bound (xs : List X) (hx : xs.Nodup) (l : List (Share X))
    (all : ∀ c ∈ l, c.key ∈ xs) (t : Rat) (h : Upper xs (massP l) (massQ l) t) :
    normSq (gain l) ≤ t * t := by
  obtain ⟨r, hr, ht⟩ := h
  rw [grouped xs hx l all]
  have b := total_bound xs (gainAt l) r fun x hm =>
    ⟨(hr x hm).1, Rat.le_trans (bin l x) (hr x hm).2⟩
  have n := sum_nonneg xs r fun x hm => (hr x hm).1
  have h1 := Rat.mul_le_mul_of_nonneg_left ht n
  have h2 := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_trans n ht)
  grind

omit [DecidableEq X] in
theorem total_real (xs : List X) (r : X → Rat) :
    total xs (fun x => (⟨r x, 0⟩ : Gauss)) = ⟨sum xs r, 0⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (⟨r x, 0⟩ : Gauss) + total xs _ = ⟨r x + sum xs r, 0⟩
    rw [ih]
    ext <;> simp <;> grind

/-- Uguaglianza con radici esatte: ogni esito satura Cauchy–Schwarz e tutti
gli esiti condividono la stessa fase `ω`. -/
theorem equality_iff (xs : List X) (hx : xs.Nodup) (l : List (Share X))
    (all : ∀ c ∈ l, c.key ∈ xs) (r : X → Rat)
    (hr : ∀ x, 0 ≤ r x ∧ r x * r x = massP l x * massQ l x) :
    normSq (gain l) = sum xs r * sum xs r ↔
      ∃ ω, normSq ω = 1 ∧ ∀ x ∈ xs, gainAt l x = ⟨r x, 0⟩ * ω := by
  have hb (x : X) : normSq (gainAt l x) ≤ r x * r x := by rw [(hr x).2]; exact bin l x
  have hR := sum_nonneg xs r fun x _ => (hr x).1
  rw [grouped xs hx l all]
  constructor
  · intro e
    by_cases hz : sum xs r = 0
    · refine ⟨1, by decide +kernel, fun x hm => ?_⟩
      have z : r x = 0 := (sum_tight xs (fun _ => 0) r (fun y _ => (hr y).1) (by
        rw [hz]
        have := sum_mul xs 0 r
        simp only [Rat.zero_mul] at this
        exact this) x hm).symm
      have k := hb x
      rw [z] at k
      have g0 : gainAt l x = 0 :=
        normSq_eq_zero (Rat.le_antisymm (by grind) (normSq_nonneg _))
      rw [g0, z]
      decide +kernel
    · let R := sum xs r
      let S := total xs (gainAt l)
      let ω : Gauss := ⟨S.re * R⁻¹, S.im * R⁻¹⟩
      have hi : R * R⁻¹ = 1 := Rat.mul_inv_cancel _ hz
      have hS : S.re * S.re + S.im * S.im = R * R := e
      have hω : normSq ω = 1 := by
        change S.re * R⁻¹ * (S.re * R⁻¹) + S.im * R⁻¹ * (S.im * R⁻¹) = 1
        calc
          _ = (S.re * S.re + S.im * S.im) * (R⁻¹ * R⁻¹) := by grind
          _ = (R * R⁻¹) * (R * R⁻¹) := by rw [hS]; grind
          _ = 1 := by rw [hi]; decide +kernel
      refine ⟨ω, hω, ?_⟩
      let f := fun x => ω.re * (gainAt l x).re + ω.im * (gainAt l x).im
      have hf : ∀ x ∈ xs, f x ≤ r x := by
        intro x _
        have := cross_le ω (gainAt l x) 1 (r x) (by decide) (hr x).1
          (by rw [hω]; decide +kernel) (hb x)
        grind
      have lin : ∀ ys : List X, sum ys f =
          ω.re * (total ys (gainAt l)).re + ω.im * (total ys (gainAt l)).im := by
        intro ys
        induction ys with
        | nil => simp [sum, total]; grind
        | cons y ys ih =>
          rw [sum_cons, ih]
          change _ = ω.re * (gainAt l y + total ys (gainAt l)).re +
            ω.im * (gainAt l y + total ys (gainAt l)).im
          simp only [Gauss.re_add, Gauss.im_add]
          grind
      have tot : sum xs f = sum xs r := by
        rw [lin]
        change S.re * R⁻¹ * S.re + S.im * R⁻¹ * S.im = R
        calc
          _ = (S.re * S.re + S.im * S.im) * R⁻¹ := by grind
          _ = R * (R * R⁻¹) := by rw [hS]; grind
          _ = R := by rw [hi, Rat.mul_one]
      intro x hm
      have ex : ω.re * (gainAt l x).re + ω.im * (gainAt l x).im = r x :=
        sum_tight xs f r hf tot x hm
      have hx' := hb x
      have z : normSq (gainAt l x - ⟨r x, 0⟩ * ω) = 0 := by
        apply Rat.le_antisymm _ (normSq_nonneg _)
        have e2 : normSq (gainAt l x - ⟨r x, 0⟩ * ω) =
            normSq (gainAt l x) -
              2 * r x * (ω.re * (gainAt l x).re + ω.im * (gainAt l x).im) +
              r x * r x * normSq ω := by
          simp [normSq]; grind
        rw [e2, ex, hω]
        grind
      have d := normSq_eq_zero z
      have d1 := congrArg Gauss.re d
      have d2 := congrArg Gauss.im d
      ext <;> simp at d1 d2 ⊢ <;> grind
  · rintro ⟨ω, hω, h⟩
    have e : total xs (gainAt l) = ω * ⟨sum xs r, 0⟩ := by
      rw [total_congr xs _ (fun x => ω * ⟨r x, 0⟩) fun x hm => by rw [h x hm, Gauss.mul_comm],
        total_mul]
      rw [total_real]
    rw [e, normSq_mul, hω]
    simp [normSq]
    grind

/-! Primo impiego: lettori delle parole nascoste, contro ogni porta accessibile. -/

private def entries (x y : Col n) : List (Share Unit) :=
  (List.finRange n).map fun i =>
    ⟨(), (x i).conj * y i, normSq (x i), normSq (y i), normSq_nonneg _, normSq_nonneg _, by
      rw [normSq_mul, show normSq (x i).conj = normSq (x i) by simp [normSq, Gauss.conj]; grind]
      exact Rat.le_refl⟩

/-- Cauchy–Schwarz sulle colonne accessibili. -/
theorem cauchy (x y : Col n) :
    normSq (inner x y) ≤ (inner x x).re * (inner y y).re := by
  have h := bin (entries x y) ()
  have e1 : gainAt (entries x y) () = inner x y := by
    rw [inner_eq]
    unfold gainAt entries
    induction List.finRange n with
    | nil => rfl
    | cons i s ih => exact congrArg ((x i).conj * y i + ·) ih
  have self (z : Col n) : (inner z z).re = sum (List.finRange n) fun i => normSq (z i) := by
    rw [inner_eq]
    induction List.finRange n with
    | nil => rfl
    | cons i s ih =>
      change ((z i).conj * z i + total s _).re = normSq (z i) + sum s _
      rw [Gauss.re_add, ih]
      simp [Gauss.conj, normSq]
      grind
  have e2 : massP (entries x y) () = (inner x x).re := by
    rw [self]
    unfold massP entries
    induction List.finRange n with
    | nil => rfl
    | cons i s ih => exact congrArg (normSq (x i) + ·) ih
  have e3 : massQ (entries x y) () = (inner y y).re := by
    rw [self]
    unfold massQ entries
    induction List.finRange n with
    | nil => rfl
    | cons i s ih => exact congrArg (normSq (y i) + ·) ih
  rwa [e1, e2, e3] at h

/-- Distribuzione dell'esito `f b` letto sulla parola nascosta `b`. -/
def reading (f : Fin m → X) (u : Fin m → Col n) (x : X) : Rat :=
  sum (List.finRange m) fun b => if f b = x then (inner (u b) (u b)).re else 0

/-- Contributi di una porta `U`: uno per parola nascosta. I pesi non dipendono da `U`. -/
def shares (f : Fin m → X) (u v : Fin m → Col n) (U : Col n → Col n) (hU : Unitary U) :
    List (Share X) :=
  (List.finRange m).map fun b =>
    ⟨f b, inner (u b) (U (v b)), (inner (u b) (u b)).re, (inner (v b) (v b)).re,
      inner_nonneg _, inner_nonneg _, by
        have := cauchy (u b) (U (v b))
        rwa [hU.1] at this⟩

omit [DecidableEq X] in
private theorem gain_shares (f : Fin m → X) (u v : Fin m → Col n) (U : Col n → Col n)
    (hU : Unitary U) : gain (shares f u v U hU) = signal u (U ∘ v) := by
  rw [signal_eq]
  unfold gain shares
  induction List.finRange m with
  | nil => rfl
  | cons b s ih => exact congrArg (inner (u b) (U (v b)) + ·) ih

theorem mass_shares (f : Fin m → X) (u v : Fin m → Col n) (U : Col n → Col n)
    (hU : Unitary U) : massP (shares f u v U hU) = reading f u ∧
      massQ (shares f u v U hU) = reading f v := by
  constructor <;> funext x
  · unfold massP shares reading
    induction List.finRange m with
    | nil => rfl
    | cons b s ih => exact congrArg ((if f b = x then (inner (u b) (u b)).re else 0) + ·) ih
  · unfold massQ shares reading
    induction List.finRange m with
    | nil => rfl
    | cons b s ih => exact congrArg ((if f b = x then (inner (v b) (v b)).re else 0) + ·) ih

/-- `V_max² ≤ (Σ √(P₀ P₁))²`: nessuna porta sui siti accessibili supera il
limite dato dalle distribuzioni congiunte degli osservatori inaccessibili. -/
theorem visibility_bound (xs : List X) (hx : xs.Nodup) (f : Fin m → X) (all : ∀ b, f b ∈ xs)
    (u v : Fin m → Col n) (t : Rat) (h : Upper xs (reading f u) (reading f v) t)
    (U : Col n → Col n) (hU : Unitary U) : normSq (signal u (U ∘ v)) ≤ t * t := by
  rw [← gain_shares f u v U hU]
  apply joint_bound xs hx
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    exact all b
  · rw [(mass_shares f u v U hU).1, (mass_shares f u v U hU).2]
    exact h

/-- Una porta raggiunge il limite se e solo se allinea la fase in ogni esito
e vi satura Cauchy–Schwarz. In quel caso è un massimo globale. -/
theorem visibility_equality (xs : List X) (hx : xs.Nodup) (f : Fin m → X) (all : ∀ b, f b ∈ xs)
    (u v : Fin m → Col n) (r : X → Rat)
    (hr : ∀ x, 0 ≤ r x ∧ r x * r x = reading f u x * reading f v x)
    (U : Col n → Col n) (hU : Unitary U) :
    normSq (signal u (U ∘ v)) = sum xs r * sum xs r ↔
      ∃ ω, normSq ω = 1 ∧ ∀ x ∈ xs, gainAt (shares f u v U hU) x = ⟨r x, 0⟩ * ω := by
  rw [← gain_shares f u v U hU]
  apply equality_iff xs hx
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    exact all b
  · intro x
    rw [(mass_shares f u v U hU).1, (mass_shares f u v U hU).2]
    exact hr x

/-! Secondo impiego: una famiglia di frammenti del registro classico. -/

open Universe.FragmentBudget Universe.Interference in
/-- I frammenti possono sovrapporsi ed essere correlati in qualunque modo. -/
theorem fragments_bound (rows : List Row) (fs : List Fragment) (xs : List (List Bool))
    (hx : xs.Nodup) (all : ∀ r ∈ rows, (fs.map fun f => f.decode (f.sites.map r.bits)) ∈ xs)
    (t : Rat)
    (h : let key := fun r : Row => fs.map fun f => f.decode (f.sites.map r.bits)
      Upper xs (fun x => sum rows fun r => if key r = x then normSq r.u else 0)
        (fun x => sum rows fun r => if key r = x then normSq r.v else 0) t) :
    normSq (overlap (view rows blind)) ≤ t * t := by
  let key := fun r : Row => fs.map fun f => f.decode (f.sites.map r.bits)
  let l : List (Share (List Bool)) := rows.map fun r =>
    ⟨key r, r.u.conj * r.v, normSq r.u, normSq r.v, normSq_nonneg _, normSq_nonneg _, by
      rw [normSq_mul, show normSq r.u.conj = normSq r.u by simp [normSq, Gauss.conj]; grind]
      exact Rat.le_refl⟩
  have e1 : gain l = overlap (view rows blind) := by
    unfold l
    clear all h
    induction rows with
    | nil => rfl
    | cons r s ih => exact congrArg (r.u.conj * r.v + ·) ih
  have e2 (x) : massP l x = sum rows fun r => if key r = x then normSq r.u else 0 := by
    unfold l massP
    clear all h e1
    induction rows with
    | nil => rfl
    | cons r s ih => exact congrArg ((if key r = x then normSq r.u else 0) + ·) ih
  have e3 (x) : massQ l x = sum rows fun r => if key r = x then normSq r.v else 0 := by
    unfold l massQ
    clear all h e1 e2
    induction rows with
    | nil => rfl
    | cons r s ih => exact congrArg ((if key r = x then normSq r.v else 0) + ·) ih
  rw [← e1]
  apply joint_bound xs hx l
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact all r hr
  · rw [funext e2, funext e3]
    exact h

end Universe.JointReaders
