/-
Quando un osservatore in più restringe il limite.

`X` è l'esito degli osservatori già presenti, `Y` quello del nuovo. Le
tabelle `P x y` e `Q x y` sono le distribuzioni congiunte nei due rami, con
correlazioni arbitrarie. Il nuovo osservatore restringe strettamente il
limite se e solo se, a un `x` fissato, due suoi esiti hanno rapporti di
verosimiglianza diversi. Altrimenti `X` è una statistica sufficiente.
-/
import Universe.ReaderIndependence

namespace Universe.ObserverContribution

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.LocalRecovery (normSq)

variable {X Y : Type}

/-- Due esiti del nuovo osservatore spostano diversamente il giudizio sul ramo. -/
def Informative (xs : List X) (ys : List Y) (P Q : X → Y → Rat) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ ys, ∃ y' ∈ ys, P x y * Q x y' ≠ P x y' * Q x y

/-- Distribuzione che resta ignorando il nuovo osservatore. -/
def ignore (ys : List Y) (P : X → Y → Rat) (x : X) : Rat := sum ys (P x)

/-! Radici razionali con errore arbitrario. -/

private theorem grid (a d : Rat) (ha : 0 ≤ a) (hd : 0 < d) (N : Nat)
    (h : a ≤ (N * d) * (N * d)) :
    ∃ r s : Rat, 0 ≤ s ∧ s ≤ r ∧ a ≤ r * r ∧ s * s ≤ a ∧ r ≤ s + d := by
  induction N with
  | zero =>
    refine ⟨0, 0, Rat.le_refl, Rat.le_refl, ?_, ?_, by grind⟩
    · simpa [Rat.zero_mul] using h
    · simpa [Rat.zero_mul] using ha
  | succ N ih =>
    by_cases k : a ≤ (N * d) * (N * d)
    · exact ih k
    · have hN : (0 : Rat) ≤ N := Rat.natCast_nonneg
      have := Rat.mul_nonneg hN (Rat.le_of_lt hd)
      have e : ((N + 1 : Nat) : Rat) = N + 1 := Rat.natCast_add N 1
      rw [e] at h
      exact ⟨(N + 1) * d, N * d, this, by grind, h, by grind, by grind⟩

theorem root (a d : Rat) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ r s : Rat, 0 ≤ s ∧ s ≤ r ∧ a ≤ r * r ∧ s * s ≤ a ∧ r ≤ s + d := by
  let N := (a / d).ceil.toNat + (1 / d).ceil.toNat
  have up (z : Rat) : z ≤ (z.ceil.toNat : Rat) := by
    refine Rat.le_trans Rat.le_ceil ?_
    rw [← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
  have cd (z : Rat) : z / d * d = z := Rat.div_mul_cancel (by grind)
  have h1 := Rat.mul_le_mul_of_nonneg_right (up (a / d)) (Rat.le_of_lt hd)
  have h2 := Rat.mul_le_mul_of_nonneg_right (up (1 / d)) (Rat.le_of_lt hd)
  rw [cd] at h1 h2
  have n1 : (0 : Rat) ≤ (a / d).ceil.toNat := Rat.natCast_nonneg
  have n2 : (0 : Rat) ≤ (1 / d).ceil.toNat := Rat.natCast_nonneg
  have k1 := Rat.mul_nonneg n1 (Rat.le_of_lt hd)
  have k2 := Rat.mul_nonneg n2 (Rat.le_of_lt hd)
  apply grid a d ha hd N
  have e : (N : Rat) = (a / d).ceil.toNat + (1 / d).ceil.toNat := Rat.natCast_add _ _
  rw [e, Rat.add_mul]
  generalize ((a / d).ceil.toNat : Rat) * d = p at *
  generalize ((1 / d).ceil.toNat : Rat) * d = q at *
  have m1 := Rat.mul_nonneg k1 (show 0 ≤ q - 1 by grind)
  have m2 := Rat.mul_nonneg k1 k1
  have m3 := Rat.mul_nonneg k1 k2
  have m4 := Rat.mul_nonneg k2 k2
  grind

/-- I maggioranti e i minoranti razionali si avvicinano quanto si vuole. -/
theorem squeeze (xs : List X) (P Q : X → Rat) (nn : ∀ x, 0 ≤ P x * Q x) (d : Rat) (hd : 0 < d) :
    ∃ s t, Lower xs P Q s ∧ Upper xs P Q t ∧ t ≤ s + d := by
  let n : Rat := (xs.length + 1 : Nat)
  have hn : 0 < n := by
    have : (0 : Rat) ≤ xs.length := Rat.natCast_nonneg
    have e : n = xs.length + 1 := Rat.natCast_add _ 1
    grind
  let e := d / n
  have he : e * n = d := Rat.div_mul_cancel (by grind)
  have pe : 0 < e := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ -e by grind) (Rat.le_of_lt hn)
    grind
  let r := fun x => Classical.choose (root (P x * Q x) e (nn x) pe)
  have h1 := fun x => Classical.choose_spec (root (P x * Q x) e (nn x) pe)
  let s := fun x => Classical.choose (h1 x)
  have h : ∀ x, 0 ≤ s x ∧ s x ≤ r x ∧ P x * Q x ≤ r x * r x ∧ s x * s x ≤ P x * Q x ∧
      r x ≤ s x + e := fun x => Classical.choose_spec (h1 x)
  refine ⟨sum xs s, sum xs r, ⟨s, fun x _ => ⟨(h x).1, (h x).2.2.2.1⟩, Rat.le_refl⟩,
    ⟨r, fun x _ => ⟨Rat.le_trans (h x).1 (h x).2.1, (h x).2.2.1⟩, Rat.le_refl⟩, ?_⟩
  have k (ys : List X) : sum ys r ≤ sum ys s + ys.length * e := by
    induction ys with
    | nil => simp [sum]; grind
    | cons y ys ih =>
      have := (h y).2.2.2.2
      rw [sum_cons, sum_cons, List.length_cons, Rat.natCast_add]
      grind
  have k1 := k xs
  have e2 : n = xs.length + 1 := Rat.natCast_add _ 1
  rw [e2] at he
  grind

/-! Una riga: il nuovo osservatore a `x` fissato. -/

private theorem merge {a b p q p' q' : Rat} (γ : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (ha : a * a + γ ≤ p * q) (ha' : a * a ≤ p * q)
    (hb : b * b ≤ p' * q') : (a + b) * (a + b) + γ ≤ (p + p') * (q + q') := by
  have h1 := Rat.mul_nonneg hp hq'
  have h2 := Rat.mul_nonneg hp' hq
  have k : 2 * (a * b) ≤ p * q' + p' * q := by
    apply le_of_sq (Rat.add_nonneg h1 h2)
    have e1 := Rat.mul_le_mul_of_nonneg_right ha' (sq_nonneg b)
    have e2 := Rat.mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg hp hq)
    have e3 := sq_nonneg (p * q' - p' * q)
    grind
  grind

/-- Fondere esiti non riduce mai il limite. -/
theorem fuse (ys : List Y) (p q s : Y → Rat) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hs : ∀ y ∈ ys, s y * s y ≤ p y * q y) :
    sum ys s * sum ys s ≤ sum ys p * sum ys q := by
  induction ys with
  | nil => exact (show (0 : Rat) * 0 ≤ 0 * 0 by decide +kernel)
  | cons y ys ih =>
    have h0 := hs y (List.mem_cons_self ..)
    have := merge 0 (hp y) (hq y) (sum_nonneg ys p fun z _ => hp z)
      (sum_nonneg ys q fun z _ => hq z) (by grind) h0
      (ih fun z hz => hs z (List.mem_cons_of_mem _ hz))
    simp only [sum_cons]
    grind

private theorem sum_perm {s t : List Y} (h : s.Perm t) (f : Y → Rat) : sum s f = sum t f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [sum_cons, sum_cons, ih]
  | swap x y s => simp only [sum_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Due esiti con rapporti diversi lasciano uno scarto positivo uniforme. -/
private theorem two (a b c d : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ne : a * d ≠ c * b) : ∃ γ, 0 < γ ∧ ∀ s t : Rat, s * s ≤ a * b → t * t ≤ c * d →
      (s + t) * (s + t) + γ ≤ (a + c) * (b + d) := by
  let D := a * d - c * b
  let M := a * d + c * b
  have h1 := Rat.mul_nonneg ha hd
  have h2 := Rat.mul_nonneg hc hb
  have hM : 0 < M := by unfold M; grind
  have hD : 0 < D * D := by
    have := sq_nonneg D
    have : D * D ≠ 0 := fun h => by
      rcases Rat.mul_eq_zero.mp h with e | e <;> exact ne (by unfold D at e; grind)
    grind
  let γ := D * D / (2 * M)
  have hγ : γ * (2 * M) = D * D := Rat.div_mul_cancel (by grind)
  have pos : 0 < γ := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ -γ by grind) (show 0 ≤ 2 * M by grind)
    grind
  have small : γ ≤ M := by
    apply Classical.byContradiction
    intro h
    have k := Rat.mul_pos (show 0 < γ - M by grind) hM
    have := Rat.mul_nonneg h1 h2
    have := Rat.mul_pos hM hM
    unfold D M at *
    grind
  refine ⟨γ, pos, fun s t hs ht => ?_⟩
  have k : 2 * (s * t) ≤ M - γ := by
    apply le_of_sq (by grind)
    have e1 := Rat.mul_le_mul_of_nonneg_right hs (sq_nonneg t)
    have e2 := Rat.mul_le_mul_of_nonneg_left ht (Rat.mul_nonneg ha hb)
    have e3 := sq_nonneg γ
    have e4 : M * M - D * D = 4 * (a * b * (c * d)) := by unfold M D; grind
    grind
  unfold M at k
  grind

private theorem row_gap (ys : List Y) (p q : Y → Rat) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (y y' : Y) (hy : y ∈ ys) (hy' : y' ∈ ys) (ne : p y * q y' ≠ p y' * q y) :
    ∃ γ, 0 < γ ∧ ∀ s : Y → Rat, (∀ z ∈ ys, s z * s z ≤ p z * q z) →
      sum ys s * sum ys s + γ ≤ sum ys p * sum ys q := by
  classical
  have hne : y' ≠ y := fun e => ne (by rw [e])
  have perm : ys.Perm (y :: y' :: (ys.erase y).erase y') :=
    (List.perm_cons_erase hy).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne hne).mpr hy')).cons y)
  obtain ⟨γ, pos, h⟩ := two (p y) (q y) (p y') (q y') (hp _) (hq _) (hp _) (hq _) ne
  refine ⟨γ, pos, fun s hs => ?_⟩
  let rest := (ys.erase y).erase y'
  have hr : ∀ z ∈ rest, s z * s z ≤ p z * q z := fun z hz =>
    hs z (List.mem_of_mem_erase (List.mem_of_mem_erase hz))
  have k := h (s y) (s y') (hs y hy) (hs y' hy')
  have := merge γ (Rat.add_nonneg (hp y) (hp y')) (Rat.add_nonneg (hq y) (hq y'))
    (sum_nonneg rest p fun z _ => hp z) (sum_nonneg rest q fun z _ => hq z)
    k (by grind) (fuse rest p q s hp hq hr)
  have e (f : Y → Rat) : sum ys f = f y + f y' + sum rest f := by
    rw [sum_perm perm, sum_cons, sum_cons]; grind
  rw [e s, e p, e q]
  exact this

/-- Lo scarto sui quadrati diventa uno scarto sulle radici. -/
private theorem linear_gap (A γ : Rat) (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∃ δ, 0 < δ ∧ ∀ S R : Rat, 0 ≤ S → 0 ≤ R → S * S + γ ≤ A → A ≤ R * R → S + δ ≤ R := by
  let K := 2 * A + 3
  have hK : 0 < K := by unfold K; grind
  let δ := γ / K
  have e : δ * K = γ := Rat.div_mul_cancel (by grind)
  have pos : 0 < δ := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ -δ by grind) (Rat.le_of_lt hK)
    grind
  refine ⟨δ, pos, fun S R hS hR h1 h2 => ?_⟩
  have s1 : S ≤ A + 1 := by
    apply le_of_sq (by grind)
    have := sq_nonneg A
    grind
  have d1 : δ ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_pos (show 0 < δ - 1 by grind) hK
    have := sq_nonneg S
    unfold K at *
    grind
  apply le_of_sq hR
  have := Rat.mul_nonneg (Rat.le_of_lt pos) (show 0 ≤ K - (2 * S + δ) by unfold K; grind)
  grind

private theorem sum_gap (xs : List X) (f g : X → Rat) (δ : Rat) (h : ∀ x ∈ xs, f x ≤ g x)
    (x : X) (hx : x ∈ xs) (k : f x + δ ≤ g x) : sum xs f + δ ≤ sum xs g := by
  induction xs with
  | nil => cases hx
  | cons z xs ih =>
    have h0 := h z (List.mem_cons_self ..)
    have ht : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [sum_cons, sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sum_le xs f g ht
      grind
    · have := ih ht hx
      grind

/-! Il criterio. -/

/-- Ignorare un osservatore non può mai restringere il limite. -/
theorem monotone (xs : List X) (ys : List Y) (P Q : X → Y → Rat)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) (s t : Rat)
    (hs : Lower (pairs xs ys) (fun z => P z.1 z.2) (fun z => Q z.1 z.2) s)
    (ht : Upper xs (ignore ys P) (ignore ys Q) t) : s ≤ t := by
  obtain ⟨a, ha, h1⟩ := hs
  obtain ⟨R, hR, h2⟩ := ht
  rw [sum_pairs] at h1
  refine Rat.le_trans h1 (Rat.le_trans (sum_le _ _ _ fun x hx => ?_) h2)
  apply le_of_sq (hR x hx).1
  exact Rat.le_trans (fuse ys (P x) (Q x) _ (hP x) (hQ x) fun y hy =>
    (ha (x, y) (mem_pairs.mpr ⟨hx, hy⟩)).2) (hR x hx).2

/-- Con rapporti costanti le radici per eccesso si sommano senza perdita. -/
private theorem proportional (ys : List Y) (p q r : Y → Rat) (hp : ∀ y, 0 ≤ p y)
    (hq : ∀ y, 0 ≤ q y) (hr : ∀ y ∈ ys, 0 ≤ r y ∧ p y * q y ≤ r y * r y)
    (same : ∀ y ∈ ys, ∀ y' ∈ ys, p y * q y' = p y' * q y) :
    sum ys p * sum ys q ≤ sum ys r * sum ys r := by
  induction ys with
  | nil => exact (show (0 : Rat) * 0 ≤ 0 * 0 by decide +kernel)
  | cons y ys ih =>
    have h0 := hr y (List.mem_cons_self ..)
    have ht : ∀ z ∈ ys, 0 ≤ r z ∧ p z * q z ≤ r z * r z :=
      fun z hz => hr z (List.mem_cons_of_mem _ hz)
    have h1 := ih ht fun a ha b hb =>
      same a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have nS := sum_nonneg ys r fun z hz => (ht z hz).1
    have nP := sum_nonneg ys p fun z _ => hp z
    have nQ := sum_nonneg ys q fun z _ => hq z
    have e : p y * sum ys q = q y * sum ys p := by
      rw [← sum_mul, ← sum_mul]
      apply sum_congr
      intro z hz
      rw [same y (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz), Rat.mul_comm]
    have k : p y * sum ys q ≤ r y * sum ys r := by
      apply le_of_sq (Rat.mul_nonneg h0.1 nS)
      have e1 := Rat.mul_le_mul_of_nonneg_right h0.2 (Rat.mul_nonneg nP nQ)
      have e2 := Rat.mul_le_mul_of_nonneg_left h1 (sq_nonneg (r y))
      have e3 : p y * sum ys q * (p y * sum ys q) = p y * q y * (sum ys p * sum ys q) := by
        calc
          _ = p y * sum ys q * (q y * sum ys p) := by rw [e]
          _ = _ := by grind
      grind
    simp only [sum_cons]
    grind

/-- Il nuovo osservatore restringe strettamente il limite se e solo se è
informativo a esito noto degli altri. Le correlazioni sono arbitrarie. -/
theorem contribution_iff (xs : List X) (ys : List Y) (P Q : X → Y → Rat)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) :
    (∃ t, Upper (pairs xs ys) (fun z => P z.1 z.2) (fun z => Q z.1 z.2) t ∧
      ¬ Upper xs (ignore ys P) (ignore ys Q) t) ↔ Informative xs ys P Q := by
  constructor
  · rintro ⟨t, ⟨r, hr, ht⟩, no⟩
    apply Classical.byContradiction
    intro ni
    apply no
    have hr' : ∀ x ∈ xs, ∀ y ∈ ys, 0 ≤ r (x, y) ∧ P x y * Q x y ≤ r (x, y) * r (x, y) :=
      fun x hx y hy => hr (x, y) (mem_pairs.mpr ⟨hx, hy⟩)
    refine ⟨fun x => sum ys fun y => r (x, y), fun x hx => ⟨?_, ?_⟩, ?_⟩
    · exact sum_nonneg _ _ fun y hy => (hr' x hx y hy).1
    · refine proportional ys (P x) (Q x) _ (hP x) (hQ x) (hr' x hx) fun y hy y' hy' => ?_
      exact Classical.byContradiction fun ne => ni ⟨x, hx, y, hy, y', hy', ne⟩
    · rw [← sum_pairs]
      exact ht
  · rintro ⟨x, hx, y, hy, y', hy', ne⟩
    obtain ⟨γ, hγ, gap⟩ := row_gap ys (P x) (Q x) (hP x) (hQ x) y y' hy hy' ne
    obtain ⟨δ, hδ, lin⟩ := linear_gap (ignore ys P x * ignore ys Q x) γ
      (Rat.mul_nonneg (sum_nonneg _ _ fun y _ => hP x y) (sum_nonneg _ _ fun y _ => hQ x y)) hγ
    obtain ⟨s, t, ⟨a, ha, hs⟩, ht, near⟩ := squeeze (pairs xs ys) (fun z => P z.1 z.2)
      (fun z => Q z.1 z.2) (fun z => Rat.mul_nonneg (hP _ _) (hQ _ _)) (δ / 2) (by grind)
    refine ⟨t, ht, ?_⟩
    rintro ⟨R, hR, hRt⟩
    have ha' : ∀ x ∈ xs, ∀ y ∈ ys, 0 ≤ a (x, y) ∧ a (x, y) * a (x, y) ≤ P x y * Q x y :=
      fun x hx y hy => ha (x, y) (mem_pairs.mpr ⟨hx, hy⟩)
    have k := sum_gap xs (fun x => sum ys fun y => a (x, y)) R δ
      (fun z hz => le_of_sq (hR z hz).1 (Rat.le_trans
        (fuse ys (P z) (Q z) _ (hP z) (hQ z) fun y hy => (ha' z hz y hy).2) (hR z hz).2))
      x hx (lin _ _ (sum_nonneg _ _ fun y hy => (ha' x hx y hy).1) (hR x hx).1
        (gap _ fun y hy => (ha' x hx y hy).2) (hR x hx).2)
    rw [sum_pairs] at hs
    grind

/-- Chi rilegge un esito già noto non contribuisce, qualunque sia l'errore. -/
theorem copy_silent [DecidableEq Y] (xs : List X) (ys : List Y) (p q : X → Rat) (f : X → Y) :
    ¬ Informative xs ys (fun x y => if y = f x then p x else 0)
      (fun x y => if y = f x then q x else 0) := by
  rintro ⟨x, _, y, _, y', _, ne⟩
  apply ne
  by_cases h : y = f x <;> by_cases h' : y' = f x <;> simp [h, h'] <;> grind

/-- Un osservatore indipendente contribuisce se e solo se sa distinguere i
rami e gli altri lasciano almeno un esito possibile in entrambi. -/
theorem independent_iff (xs : List X) (ys : List Y) (p q : X → Rat) (c d : Y → Rat) :
    Informative xs ys (fun x y => p x * c y) (fun x y => q x * d y) ↔
      (∃ x ∈ xs, p x * q x ≠ 0) ∧ ∃ y ∈ ys, ∃ y' ∈ ys, c y * d y' ≠ c y' * d y := by
  have e (x : X) (y y' : Y) : p x * c y * (q x * d y') = p x * q x * (c y * d y') := by grind
  constructor
  · rintro ⟨x, hx, y, hy, y', hy', ne⟩
    rw [e, e] at ne
    exact ⟨⟨x, hx, fun h => ne (by rw [h]; grind)⟩, y, hy, y', hy', fun h => ne (by rw [h])⟩
  · rintro ⟨⟨x, hx, h⟩, y, hy, y', hy', ne⟩
    refine ⟨x, hx, y, hy, y', hy', fun k => ne ?_⟩
    rw [e, e] at k
    have z : p x * q x * (c y * d y' - c y' * d y) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with w | w
    · exact absurd w h
    · grind

end Universe.ObserverContribution
