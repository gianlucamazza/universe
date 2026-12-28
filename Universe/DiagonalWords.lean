/-
Matrici incrociate diagonali, con un numero qualsiasi di parole accessibili.

Per `G = diag g` l'estremo superiore dei guadagni è `(Σ |gᵢ|)²`, con tante
radici quante sono le parole. Qui è descritto da due tagli razionali senza
radici: `Below` con razionali `rᵢ ≥ 0`, `rᵢ² ≤ |gᵢ|²`, e `Above` con razionali
`sᵢ ≥ 0`, `|gᵢ|² ≤ sᵢ²`. Sotto il taglio c'è una porta diagonale su ℚ(i)
(`beat`), sopra c'è una fattorizzazione razionale (`certificate`), e fra i due
non resta nessun intervallo razionale (`no_gap`). `criterion` decide quando
un massimo esiste: esattamente quando `|gᵢ|² = t ρᵢ²` con `ρᵢ` razionali di
somma uno. Nessuna radice reale, nessun autovalore.
-/
import Universe.RationalCut
import Universe.VisibilityMaximum

namespace Universe.DiagonalWords

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds
open Universe.Recoverability Universe.VisibilityMaximum
open Universe.RationalCut (square_between circle_support)
open Universe.JointReaders (sq_nonneg)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)

variable {n : Nat}

/-! Somme razionali finite. -/

/-- Somma razionale su una lista di indici. -/
def sum {α : Type} (s : List α) (f : α → Rat) : Rat :=
  s.foldr (fun i a => f i + a) 0

theorem sum_congr {α : Type} (s : List α) (f g : α → Rat) (h : ∀ i ∈ s, f i = g i) :
    sum s f = sum s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change f i + sum s f = g i + sum s g
    rw [h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem sum_le {α : Type} (s : List α) (f g : α → Rat) (h : ∀ i ∈ s, f i ≤ g i) :
    sum s f ≤ sum s g := by
  induction s with
  | nil => exact Rat.le_refl
  | cons i s ih =>
    change f i + sum s f ≤ g i + sum s g
    have a := h i (List.mem_cons_self ..)
    have b := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    grind

theorem sum_lt {α : Type} (s : List α) (f g : α → Rat) (h : ∀ i ∈ s, f i ≤ g i)
    (j : α) (hj : j ∈ s) (lt : f j < g j) : sum s f < sum s g := by
  induction s with
  | nil => cases hj
  | cons i s ih =>
    change f i + sum s f < g i + sum s g
    have a := h i (List.mem_cons_self ..)
    have b := sum_le s f g fun k hk => h k (List.mem_cons_of_mem _ hk)
    rcases List.mem_cons.mp hj with rfl | t
    · grind
    · have := ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) t
      grind

theorem sum_zero {α : Type} (s : List α) (f : α → Rat) (h : ∀ i ∈ s, f i = 0) :
    sum s f = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change f i + sum s f = 0
    rw [h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    grind

theorem sum_nonneg {α : Type} (s : List α) (f : α → Rat) (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ sum s f := by
  have := sum_le s (fun _ => 0) f h
  rw [sum_zero s (fun _ => 0) fun _ _ => rfl] at this
  exact this

theorem sum_add {α : Type} (s : List α) (f g : α → Rat) :
    sum s (fun i => f i + g i) = sum s f + sum s g := by
  induction s with
  | nil => change (0 : Rat) = 0 + 0; grind
  | cons i s ih =>
    change f i + g i + sum s _ = (f i + sum s f) + (g i + sum s g)
    rw [ih]
    grind

theorem sum_mul {α : Type} (s : List α) (c : Rat) (f : α → Rat) :
    sum s (fun i => c * f i) = c * sum s f := by
  induction s with
  | nil => change (0 : Rat) = c * 0; grind
  | cons i s ih =>
    change c * f i + sum s _ = c * (f i + sum s f)
    rw [ih]
    grind

/-- Un addendo non supera la somma, se tutti sono non negativi. -/
theorem sum_mem {α : Type} (s : List α) (f : α → Rat) (h : ∀ i ∈ s, 0 ≤ f i)
    (j : α) (hj : j ∈ s) : f j ≤ sum s f := by
  induction s with
  | nil => cases hj
  | cons i s ih =>
    change f j ≤ f i + sum s f
    have a := h i (List.mem_cons_self ..)
    have b := sum_nonneg s f fun k hk => h k (List.mem_cons_of_mem _ hk)
    rcases List.mem_cons.mp hj with rfl | t
    · grind
    · have := ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) t
      grind

theorem re_total {α : Type} (s : List α) (f : α → Gauss) :
    (total s f).re = sum s fun i => (f i).re := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (f i + total s f).re = (f i).re + sum s _
    rw [← ih]
    rfl

theorem total_real {α : Type} (s : List α) (r : α → Rat) :
    total s (fun i => (⟨r i, 0⟩ : Gauss)) = ⟨sum s r, 0⟩ := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (⟨r i, 0⟩ : Gauss) + total s _ = ⟨r i + sum s r, 0⟩
    rw [ih]
    ext <;> simp <;> grind

/-- Una somma con un solo addendo non nullo. -/
theorem total_pick (k : Fin n) (f : Fin n → Gauss) :
    total (List.finRange n) (fun i => if i = k then f i else 0) = f k := by
  have t := total_indicator (List.finRange n) (List.nodup_finRange n) k f
  simpa using t

/-! Matrici diagonali. -/

/-- La matrice diagonale di entrate `g`. -/
def diag (g : Fin n → Gauss) : Matrix n := fun i j => if i = j then g i else 0

theorem act_diag (ω : Fin n → Gauss) (y : Col n) : act (diag ω) y = fun i => ω i * y i := by
  funext i
  change total (List.finRange n) (fun j => diag ω i j * y j) = _
  rw [← total_pick i (fun j => ω j * y j)]
  apply total_congr
  intro j _
  unfold diag
  by_cases h : j = i
  · subst h
    simp
  · have h' : ¬ i = j := fun e => h e.symm
    simp [h, h', Gauss.zero_mul]

theorem pair_diag (W : Matrix n) (g : Fin n → Gauss) :
    pair W (diag g) = total (List.finRange n) fun i => W i i * g i := by
  change total (List.finRange n) (fun i => total (List.finRange n) fun j => W i j * diag g i j) = _
  apply total_congr
  intro i _
  rw [← total_pick i (fun j => W i j * g j)]
  apply total_congr
  intro j _
  unfold diag
  by_cases h : j = i
  · subst h
    simp
  · have h' : ¬ i = j := fun e => h e.symm
    simp [h, h', Gauss.mul_zero]

theorem diag_unitary (ω : Fin n → Gauss) (h : ∀ i, normSq (ω i) = 1) :
    Unitary (act (diag ω)) := by
  constructor
  · intro x y
    rw [act_diag, act_diag, inner_eq, inner_eq]
    apply total_congr
    intro i _
    have u := h i
    generalize ω i = w, x i = a, y i = b at u ⊢
    ext <;> simp [normSq, Gauss.conj] at u ⊢ <;> grind
  · intro y
    refine ⟨fun i => (ω i).conj * y i, ?_⟩
    rw [act_diag]
    funext i
    have u := h i
    generalize ω i = w, y i = b at u ⊢
    ext <;> simp [normSq, Gauss.conj] at u ⊢ <;> grind

/-- Il guadagno di una porta diagonale. -/
theorem pair_phases (ω g : Fin n → Gauss) :
    pair (diag ω) (diag g) = total (List.finRange n) fun i => ω i * g i := by
  rw [pair_diag]
  apply total_congr
  intro i _
  unfold diag
  simp

/-! Fasi razionali. -/

/-- Una fase razionale porta `z` a parte reale almeno `r`, per `0 ≤ r` e
`r² ≤ |z|²`, anche quando `r² = |z|²`. -/
theorem phase (z : Gauss) (r : Rat) (h0 : 0 ≤ r) (h : r * r ≤ normSq z) :
    ∃ ω : Gauss, normSq ω = 1 ∧ r ≤ (ω * z).re := by
  by_cases hr : r = 0
  · by_cases hp : 0 ≤ z.re
    · exact ⟨1, by decide +kernel, by rw [Gauss.one_mul]; grind⟩
    · refine ⟨-1, by decide +kernel, ?_⟩
      rw [Gauss.neg_one_mul]
      simp only [Gauss.re_neg]
      grind
  · have rp : 0 < r := by grind
    by_cases hs : r * r < normSq z
    · obtain ⟨x, y, hu, hd⟩ := circle_support z.re (-z.im) r rp (by unfold normSq at hs; grind)
      refine ⟨⟨x, y⟩, hu, ?_⟩
      change r ≤ x * z.re - y * z.im
      grind
    · have e : r * r = normSq z := by grind
      have k := Rat.mul_inv_cancel r hr
      unfold normSq at e
      refine ⟨⟨z.re * r⁻¹, -z.im * r⁻¹⟩, ?_, ?_⟩
      · change z.re * r⁻¹ * (z.re * r⁻¹) + -z.im * r⁻¹ * (-z.im * r⁻¹) = 1
        grind
      · change r ≤ z.re * r⁻¹ * z.re - -z.im * r⁻¹ * z.im
        have c : r⁻¹ * (r * r) = r := by
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel r hr, Rat.one_mul]
        have d : z.re * r⁻¹ * z.re - -z.im * r⁻¹ * z.im = r⁻¹ * (r * r) := by
          rw [e]
          grind
        rw [d, c]
        exact Rat.le_refl

/-- Una fase per ogni parola. -/
theorem phases (g : Fin n → Gauss) (r : Fin n → Rat)
    (h : ∀ i, 0 ≤ r i ∧ r i * r i ≤ normSq (g i)) :
    ∃ ω : Fin n → Gauss, (∀ i, normSq (ω i) = 1) ∧ ∀ i, r i ≤ (ω i * g i).re :=
  ⟨fun i => Classical.choose (phase (g i) (r i) (h i).1 (h i).2),
    fun i => (Classical.choose_spec (phase (g i) (r i) (h i).1 (h i).2)).1,
    fun i => (Classical.choose_spec (phase (g i) (r i) (h i).1 (h i).2)).2⟩

/-! I due tagli. -/

/-- Taglio inferiore stretto di `(Σ |gᵢ|)²`, senza radici. -/
def Below (g : Fin n → Gauss) (q : Rat) : Prop :=
  ∃ r : Fin n → Rat, (∀ i, 0 ≤ r i ∧ r i * r i ≤ normSq (g i)) ∧
    q < sum (List.finRange n) r * sum (List.finRange n) r

/-- Taglio superiore stretto di `(Σ |gᵢ|)²`, senza radici. -/
def Above (g : Fin n → Gauss) (q : Rat) : Prop :=
  ∃ s : Fin n → Rat, (∀ i, 0 ≤ s i ∧ normSq (g i) ≤ s i * s i) ∧
    sum (List.finRange n) s * sum (List.finRange n) s < q

/-- Sotto il taglio una porta diagonale su ℚ(i) supera la soglia. -/
theorem beat (g : Fin n → Gauss) (q : Rat) (h : Below g q) :
    ∃ W, Unitary (act W) ∧ q < normSq (pair W (diag g)) := by
  obtain ⟨r, hr, lt⟩ := h
  obtain ⟨ω, unit, low⟩ := phases g r hr
  refine ⟨diag ω, diag_unitary ω unit, ?_⟩
  rw [pair_phases]
  have a := sum_le (List.finRange n) r (fun i => (ω i * g i).re) fun i _ => low i
  rw [← re_total] at a
  have b := sum_nonneg (List.finRange n) r fun i _ => (hr i).1
  generalize total (List.finRange n) (fun i => ω i * g i) = p at a ⊢
  generalize sum (List.finRange n) r = X at a b lt
  have m := Rat.mul_nonneg (show 0 ≤ p.re - X by grind) (show 0 ≤ p.re + X by grind)
  have i := sq_nonneg p.im
  unfold normSq
  grind

/-! Certificati diagonali. -/

/-- Il vettore con una sola entrata non nulla. -/
def single (i : Fin n) (z : Gauss) : Col n := fun j => if j = i then z else 0

theorem inner_single (i : Fin n) (z w : Gauss) :
    inner (single i z) (single i w) = z.conj * w := by
  rw [inner_eq, ← total_pick i (fun _ => z.conj * w)]
  apply total_congr
  intro j _
  unfold single
  by_cases e : j = i
  · simp [e]
  · simp [e]
    exact Gauss.mul_zero _

/-- Il termine della parola `i`: peso `dᵢ`, `x = eᵢ`, `y = (gᵢ/dᵢ) eᵢ`. Dove
`dᵢ = 0` il termine è nullo e ha peso uno. -/
def term (g : Fin n → Gauss) (d : Fin n → Rat) (i : Fin n) : Term n :=
  ⟨single i (if 0 < d i then 1 else 0), single i ((⟨(d i)⁻¹, 0⟩ : Gauss) * g i),
    if 0 < d i then d i else 1, by split <;> first | assumption | decide⟩

/-- Un termine per parola. -/
def terms (g : Fin n → Gauss) (d : Fin n → Rat) : List (Term n) :=
  (List.finRange n).map (term g d)

private theorem cross_map (t : Fin n → Term n) (l : List (Fin n)) (a b : Fin n) :
    cross (l.map t) a b =
      total l fun i => (⟨(t i).d, 0⟩ : Gauss) * (((t i).x a).conj * (t i).y b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change _ + cross (l.map t) a b = _ + total l _
    rw [ih]

private theorem cost_map (f : Term n → Col n) (t : Fin n → Term n) (l : List (Fin n)) :
    cost f (l.map t) = sum l fun i => (t i).d * (inner (f (t i)) (f (t i))).re := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change _ + cost f (l.map t) = _ + sum l _
    rw [ih]

/-- La fattorizzazione ricostruisce `diag g`, se `gᵢ = 0` dove `dᵢ = 0`. -/
theorem terms_cross (g : Fin n → Gauss) (d : Fin n → Rat)
    (h : ∀ i, 0 ≤ d i ∧ (d i = 0 → g i = 0)) : cross (terms g d) = diag g := by
  funext a b
  unfold terms
  rw [cross_map]
  refine Eq.trans ?_ (total_pick a (fun i => if i = b then g i else 0))
  apply total_congr
  intro i _
  simp only [term, single]
  by_cases ia : i = a
  · subst ia
    by_cases ib : b = i
    · subst ib
      simp only [ite_true]
      by_cases pos : 0 < d b
      · have k := Rat.mul_inv_cancel (d b) (Rat.ne_of_gt pos)
        simp only [pos, ite_true]
        generalize g b = z, d b = r, (d b)⁻¹ = v at k ⊢
        ext <;> simp [Gauss.conj] <;> grind
      · have z := (h b).2 (by have := (h b).1; grind)
        simp only [pos, ite_false, z]
        ext <;> simp [Gauss.conj] <;> grind
    · have ib' : ¬ i = b := fun e => ib e.symm
      simp only [ib, ib', ite_false, ite_true]
      ext <;> simp <;> grind
  · have ia' : ¬ a = i := fun e => ia e.symm
    simp only [ia, ia', ite_false]
    ext <;> simp [Gauss.conj] <;> grind

/-- Il costo sul lato `x` è `Σ dᵢ`. -/
theorem cost_x (g : Fin n → Gauss) (d : Fin n → Rat) (h : ∀ i, 0 ≤ d i) :
    cost Term.x (terms g d) = sum (List.finRange n) d := by
  unfold terms
  rw [cost_map]
  apply sum_congr
  intro i _
  simp only [term, inner_single]
  by_cases pos : 0 < d i
  · simp [pos, Gauss.conj]
    grind
  · have := h i
    simp [pos, Gauss.conj]
    grind

/-- Il costo sul lato `y` è `Σ |gᵢ|²/dᵢ`. -/
theorem cost_y (g : Fin n → Gauss) (d : Fin n → Rat)
    (h : ∀ i, 0 ≤ d i ∧ (d i = 0 → g i = 0)) :
    cost Term.y (terms g d) = sum (List.finRange n) fun i => (d i)⁻¹ * normSq (g i) := by
  unfold terms
  rw [cost_map]
  apply sum_congr
  intro i _
  simp only [term, inner_single]
  by_cases pos : 0 < d i
  · have k := Rat.mul_inv_cancel (d i) (Rat.ne_of_gt pos)
    simp only [pos, ite_true]
    generalize g i = z, d i = r, (d i)⁻¹ = v at k ⊢
    simp [Gauss.conj, normSq]
    grind
  · have z := (h i).2 (by have := (h i).1; grind)
    simp only [pos, ite_false, z]
    simp [Gauss.conj, normSq]
    grind

/-- Ogni fattorizzazione limita ogni porta. -/
theorem sound (G : Matrix n) (ts : List (Term n)) (e : cross ts = G)
    (W : Matrix n) (h : Unitary (act W)) :
    normSq (pair W G) ≤ cost Term.x ts * cost Term.y ts := by
  rw [← e, factor_signal]
  exact bound W h ts

/-- Sopra il taglio una fattorizzazione razionale costa meno della soglia. -/
theorem certificate (g : Fin n → Gauss) (q : Rat) (h : Above g q) :
    ∃ ts : List (Term n), cross ts = diag g ∧ cost Term.x ts * cost Term.y ts < q := by
  obtain ⟨s, hs, lt⟩ := h
  have hd : ∀ i, 0 ≤ s i ∧ (s i = 0 → g i = 0) := fun i => ⟨(hs i).1, fun z => by
    have := (hs i).2
    rw [z] at this
    exact normSq_eq_zero (Rat.le_antisymm (by grind) (normSq_nonneg _))⟩
  refine ⟨terms g s, terms_cross g s hd, ?_⟩
  rw [cost_x g s fun i => (hs i).1, cost_y g s hd]
  have le : sum (List.finRange n) (fun i => (s i)⁻¹ * normSq (g i)) ≤ sum (List.finRange n) s := by
    apply sum_le
    intro i _
    by_cases pos : 0 < s i
    · have k := Rat.inv_mul_cancel (s i) (Rat.ne_of_gt pos)
      have m := Rat.mul_le_mul_of_nonneg_left (hs i).2 (Rat.le_of_lt (Rat.inv_pos.mpr pos))
      rw [← Rat.mul_assoc, k, Rat.one_mul] at m
      exact m
    · have z : s i = 0 := by have := (hs i).1; grind
      rw [hd i |>.2 z, z]
      decide +kernel
  have p := sum_nonneg (List.finRange n) s fun i _ => (hs i).1
  have m := Rat.mul_le_mul_of_nonneg_left le p
  grind

/-! Nessun intervallo fra i due tagli. -/

/-- Due razionali che stringono una radice a meno di `ε`. -/
theorem approx (a ε : Rat) (ha : 0 ≤ a) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ r s : Rat, 0 ≤ r ∧ r * r ≤ a ∧ 0 ≤ s ∧ a ≤ s * s ∧ r ≤ s ∧ s ≤ r + ε ∧ s ≤ a + 1 := by
  have e2 := Rat.mul_pos hε hε
  have aa := sq_nonneg a
  by_cases small : a < ε * ε
  · obtain ⟨s, hs, lo, hi⟩ := square_between a (ε * ε) ha small
    have lt : s < ε := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (show 0 ≤ s - ε by grind) (show 0 ≤ s + ε by grind)
      grind
    exact ⟨0, s, Rat.le_refl, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · obtain ⟨r, hr, rlo, rhi⟩ := square_between (a - ε * ε / 2) a (by grind) (by grind)
    obtain ⟨s, hs, slo, shi⟩ := square_between a (a + ε * ε / 2) ha (by grind)
    have es : ε < s := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (show 0 ≤ ε - s by grind) (show 0 ≤ ε + s by grind)
      grind
    have rs : r ≤ s := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_pos (show 0 < r - s by grind) (show 0 < r + s by grind)
      grind
    have close : s ≤ r + ε := by
      apply Classical.byContradiction
      intro hn
      have p := Rat.mul_pos (show 0 < s - r - ε by grind) (show 0 < s + r by grind)
      have q := Rat.mul_pos hε (show 0 < s - ε by grind)
      have t := Rat.mul_pos hε hr
      grind
    have top : s ≤ a + 1 := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_pos (show 0 < s - (a + 1) by grind) (show 0 < s + (a + 1) by grind)
      grind
    exact ⟨r, s, by grind, by grind, by grind, by grind, rs, close, top⟩

private theorem squeeze (X Y c B ε δ : Rat) (X0 : 0 ≤ X) (XY : X ≤ Y) (YX : Y ≤ X + ε * c)
    (YB : Y ≤ B) (hε : 0 < ε) (hc : 0 ≤ c) (hδ : 0 < δ)
    (eK : ε * (2 * (c * B) + δ + 1) = δ) : Y * Y < X * X + δ := by
  have εc := Rat.mul_nonneg (Rat.le_of_lt hε) hc
  have p1 := Rat.mul_nonneg (show 0 ≤ X + ε * c - Y by grind) (show 0 ≤ Y by grind)
  have p2 := Rat.mul_nonneg X0 (show 0 ≤ X + ε * c - Y by grind)
  have p3 := Rat.mul_nonneg εc (show 0 ≤ B - Y by grind)
  have p4 := Rat.mul_nonneg εc (show 0 ≤ B - X by grind)
  have p5 := Rat.mul_pos hε (show 0 < δ + 1 by grind)
  grind

/-- Per `q₁ < q₂` razionali, `q₁` sta sotto oppure `q₂` sta sopra. -/
theorem cuts_meet (g : Fin n → Gauss) (q₁ q₂ : Rat) (lt : q₁ < q₂) :
    Below g q₁ ∨ Above g q₂ := by
  have hc : 0 ≤ sum (List.finRange n) (fun _ => (1 : Rat)) :=
    sum_nonneg _ _ fun _ _ => by decide +kernel
  have hB : 0 ≤ sum (List.finRange n) (fun i => normSq (g i) + 1) :=
    sum_nonneg _ _ fun i _ => by have := normSq_nonneg (g i); grind
  generalize hcd : sum (List.finRange n) (fun _ => (1 : Rat)) = c at hc
  generalize hBd : sum (List.finRange n) (fun i => normSq (g i) + 1) = B at hB
  have cB := Rat.mul_nonneg hc hB
  have hK : 0 < 2 * (c * B) + (q₂ - q₁) + 1 := by grind
  generalize hKd : 2 * (c * B) + (q₂ - q₁) + 1 = K at hK
  have hε : 0 < (q₂ - q₁) / K := by
    rw [Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hK)
  have eK : (q₂ - q₁) / K * K = q₂ - q₁ := Rat.div_mul_cancel (Rat.ne_of_gt hK)
  generalize (q₂ - q₁) / K = ε at hε eK
  have h1 : ε ≤ 1 := by
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (show 0 < ε - 1 by grind) hK
    grind
  have ap := fun i => approx (normSq (g i)) ε (normSq_nonneg _) hε h1
  let r : Fin n → Rat := fun i => Classical.choose (ap i)
  let s : Fin n → Rat := fun i => Classical.choose (Classical.choose_spec (ap i))
  have sp : ∀ i, 0 ≤ r i ∧ r i * r i ≤ normSq (g i) ∧ 0 ≤ s i ∧ normSq (g i) ≤ s i * s i ∧
      r i ≤ s i ∧ s i ≤ r i + ε ∧ s i ≤ normSq (g i) + 1 :=
    fun i => Classical.choose_spec (Classical.choose_spec (ap i))
  have X0 : 0 ≤ sum (List.finRange n) r := sum_nonneg _ _ fun i _ => (sp i).1
  have XY : sum (List.finRange n) r ≤ sum (List.finRange n) s :=
    sum_le _ _ _ fun i _ => (sp i).2.2.2.2.1
  have YX : sum (List.finRange n) s ≤ sum (List.finRange n) r + ε * c := by
    have a := sum_le (List.finRange n) s (fun i => r i + ε * 1) fun i _ => by
      have := (sp i).2.2.2.2.2.1
      grind
    rw [sum_add, sum_mul, hcd] at a
    exact a
  have YB : sum (List.finRange n) s ≤ B := by
    rw [← hBd]
    exact sum_le _ _ _ fun i _ => (sp i).2.2.2.2.2.2
  have key : sum (List.finRange n) s * sum (List.finRange n) s <
      sum (List.finRange n) r * sum (List.finRange n) r + (q₂ - q₁) := by
    rw [← hKd] at eK
    exact squeeze _ _ c B ε (q₂ - q₁) X0 XY YX YB hε hc (by grind) eK
  by_cases hq : q₁ < sum (List.finRange n) r * sum (List.finRange n) r
  · exact Or.inl ⟨r, fun i => ⟨(sp i).1, (sp i).2.1⟩, hq⟩
  · exact Or.inr ⟨s, fun i => ⟨(sp i).2.2.1, (sp i).2.2.2.1⟩, by grind⟩

/-- **Nessun intervallo.** Per `q₁ < q₂` una porta su ℚ(i) supera `q₁` oppure
una fattorizzazione razionale costa meno di `q₂`. -/
theorem no_gap (g : Fin n → Gauss) (q₁ q₂ : Rat) (lt : q₁ < q₂) :
    (∃ W, Unitary (act W) ∧ q₁ < normSq (pair W (diag g))) ∨
      ∃ ts : List (Term n), cross ts = diag g ∧ cost Term.x ts * cost Term.y ts < q₂ := by
  rcases cuts_meet g q₁ q₂ lt with h | h
  · exact Or.inl (beat g q₁ h)
  · exact Or.inr (certificate g q₂ h)

/-- I due tagli non si sovrappongono. -/
theorem disjoint (g : Fin n → Gauss) (q : Rat) : ¬ (Below g q ∧ Above g q) := by
  rintro ⟨b, a⟩
  obtain ⟨W, hW, lo⟩ := beat g q b
  obtain ⟨ts, e, hi⟩ := certificate g q a
  have := sound _ ts e W hW
  grind

/-- **Taglio dei guadagni.** `q` sta sotto se e solo se una porta su ℚ(i) lo
supera. -/
theorem cut (g : Fin n → Gauss) (q : Rat) :
    Below g q ↔ ∃ W, Unitary (act W) ∧ q < normSq (pair W (diag g)) := by
  constructor
  · exact beat g q
  · rintro ⟨W, hW, lo⟩
    rcases cuts_meet g q _ lo with h | h
    · exact h
    · obtain ⟨ts, e, hi⟩ := certificate g _ h
      have := sound _ ts e W hW
      grind

/-- **Completezza dei certificati.** `q` sta sopra se e solo se una
fattorizzazione razionale di `diag g` costa meno di `q`. -/
theorem certificate_cut (g : Fin n → Gauss) (q : Rat) :
    Above g q ↔ ∃ ts : List (Term n), cross ts = diag g ∧
      cost Term.x ts * cost Term.y ts < q := by
  constructor
  · exact certificate g q
  · rintro ⟨ts, e, hi⟩
    rcases cuts_meet g _ q hi with h | h
    · obtain ⟨W, hW, lo⟩ := beat g _ h
      have := sound _ ts e W hW
      grind
    · exact h

/-! Il criterio del massimo. -/

private theorem normSq_conj (z : Gauss) : normSq z.conj = normSq z := by
  simp [normSq, Gauss.conj]
  grind

private theorem act_basis (W : Matrix n) (i k : Fin n) : act W (basis i) k = W k i := by
  change total (List.finRange n) (fun j => W k j * basis i j) = _
  rw [← total_pick i (fun j => W k j)]
  apply total_congr
  intro j _
  unfold basis
  by_cases e : j = i
  · simp [e, Gauss.mul_one]
  · simp [e, Gauss.mul_zero]

/-- Le entrate diagonali di una porta hanno modulo al più uno. -/
theorem entry_bound (W : Matrix n) (hW : Unitary (act W)) (i : Fin n) : normSq (W i i) ≤ 1 := by
  have h := congrArg Gauss.re (hW.1 (basis i) (basis i))
  rw [basis_inner, inner_eq, re_total] at h
  have one : (basis i i).re = 1 := by simp [basis]
  have e : ∀ k, ((act W (basis i) k).conj * act W (basis i) k).re = normSq (W k i) := fun k => by
    rw [act_basis]
    simp [Gauss.conj, normSq]
    grind
  rw [one, sum_congr _ _ (fun k => normSq (W k i)) (fun k _ => e k)] at h
  have m := sum_mem (List.finRange n) (fun k => normSq (W k i)) (fun k _ => normSq_nonneg _) i
    (List.mem_finRange i)
  rw [h] at m
  exact m

/-- Il caso di uguaglianza nella disuguaglianza triangolare, senza radici:
se nessuna porta diagonale supera `|c|²` e le parti `aᵢ` sommano a `|c|²`,
ogni `aᵢ` è non negativa e `aᵢ² = |c|² |gᵢ|²`. -/
private theorem equal_case (g : Fin n → Gauss) (c : Gauss) (hc0 : normSq c ≠ 0)
    (a : Fin n → Rat) (suma : sum (List.finRange n) a = normSq c)
    (ab : ∀ i, a i * a i ≤ normSq c * normSq (g i))
    (hmax : ∀ ω : Fin n → Gauss, (∀ i, normSq (ω i) = 1) →
      normSq (total (List.finRange n) fun i => ω i * g i) ≤ normSq c) :
    ∀ j, 0 ≤ a j ∧ a j * a j = normSq c * normSq (g j) := by
  intro j
  apply Classical.byContradiction
  intro hn
  have t0 : 0 < normSq c := by have := normSq_nonneg c; grind
  have tg : ∀ i, 0 ≤ normSq c * normSq (g i) := fun i =>
    Rat.mul_nonneg (Rat.le_of_lt t0) (normSq_nonneg _)
  have ex : ∃ b, a j < b ∧ 0 ≤ b ∧ b * b ≤ normSq c * normSq (g j) := by
    by_cases neg : a j < 0
    · exact ⟨0, neg, Rat.le_refl, by have := tg j; grind⟩
    · have lt : a j * a j < normSq c * normSq (g j) := by have := ab j; grind
      obtain ⟨b, hb, lo, hi⟩ := square_between (a j * a j) _ (sq_nonneg _) lt
      have : a j < b := by
        apply Classical.byContradiction
        intro hx
        have := Rat.mul_nonneg (show 0 ≤ a j - b by grind) (show 0 ≤ a j + b by grind)
        grind
      exact ⟨b, this, Rat.le_of_lt hb, Rat.le_of_lt hi⟩
  obtain ⟨b, ajb, b0, bb⟩ := ex
  let r : Fin n → Rat := fun i => if i = j then b else if 0 ≤ a i then a i else 0
  have rj : r j = b := by simp [r]
  have hr : ∀ i, 0 ≤ r i ∧ r i * r i ≤ normSq (c.conj * g i) := by
    intro i
    rw [Gauss.normSq_mul, normSq_conj]
    by_cases ij : i = j
    · subst ij
      rw [rj]
      exact ⟨b0, bb⟩
    · by_cases p : 0 ≤ a i
      · have ri : r i = a i := by simp [r, ij, p]
        rw [ri]
        exact ⟨p, ab i⟩
      · have ri : r i = 0 := by simp [r, ij, p]
        rw [ri]
        exact ⟨Rat.le_refl, by have := tg i; grind⟩
  have ar : ∀ i, a i ≤ r i := by
    intro i
    by_cases ij : i = j
    · subst ij
      rw [rj]
      exact Rat.le_of_lt ajb
    · by_cases p : 0 ≤ a i
      · have ri : r i = a i := by simp [r, ij, p]
        rw [ri]
        exact Rat.le_refl
      · have ri : r i = 0 := by simp [r, ij, p]
        rw [ri]
        grind
  have big : normSq c < sum (List.finRange n) r := by
    rw [← suma]
    exact sum_lt _ a r (fun i _ => ar i) j (List.mem_finRange j) (by rw [rj]; exact ajb)
  obtain ⟨ω, unit, low⟩ := phases (fun i => c.conj * g i) r hr
  have m := hmax ω unit
  have lower := sum_le (List.finRange n) r (fun i => (ω i * (c.conj * g i)).re) fun i _ => low i
  have e2 : sum (List.finRange n) (fun i => (ω i * (c.conj * g i)).re) =
      (c.conj * total (List.finRange n) (fun i => ω i * g i)).re := by
    rw [← total_mul, re_total]
    apply sum_congr
    intro i _
    simp
    grind
  rw [e2] at lower
  generalize total (List.finRange n) (fun i => ω i * g i) = p at m lower
  have nm : normSq (c.conj * p) = normSq c * normSq p := by rw [Gauss.normSq_mul, normSq_conj]
  have sq : (c.conj * p).re * (c.conj * p).re ≤ normSq (c.conj * p) := by
    have := sq_nonneg (c.conj * p).im
    unfold normSq
    grind
  rw [nm] at sq
  generalize (c.conj * p).re = R at lower sq
  generalize sum (List.finRange n) r = S at big lower
  generalize normSq c = t at t0 m sq big
  generalize normSq p = P at m sq
  have pr := Rat.mul_pos (show 0 < R - t by grind) (show 0 < R + t by grind)
  have ml := Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt t0)
  grind

/-- **Necessità.** Un massimo non nullo di `diag g` dà pesi razionali `ρᵢ ≥ 0`
di somma uno con `|gᵢ|² = t ρᵢ²`, dove `t` è il valore del massimo. -/
theorem necessary (g : Fin n → Gauss) (W : Matrix n) (h : Maximum W (diag g))
    (h0 : normSq (pair W (diag g)) ≠ 0) :
    ∃ ρ : Fin n → Rat,
      (∀ i, 0 ≤ ρ i ∧ normSq (g i) = normSq (pair W (diag g)) * (ρ i * ρ i)) ∧
        sum (List.finRange n) ρ = 1 := by
  obtain ⟨hW, hmax⟩ := h
  have hc := pair_diag W g
  generalize pair W (diag g) = c at h0 hmax hc
  have t0 : 0 < normSq c := by have := normSq_nonneg c; grind
  have k := Rat.inv_mul_cancel (normSq c) h0
  have suma : sum (List.finRange n) (fun i => (c.conj * (W i i * g i)).re) = normSq c := by
    rw [← re_total, total_mul, ← hc]
    simp [normSq, Gauss.conj]
    grind
  have ab : ∀ i, (c.conj * (W i i * g i)).re * (c.conj * (W i i * g i)).re ≤
      normSq c * normSq (g i) := by
    intro i
    have e : normSq (c.conj * (W i i * g i)) = normSq c * (normSq (W i i) * normSq (g i)) := by
      rw [Gauss.normSq_mul, Gauss.normSq_mul, normSq_conj]
    have b := entry_bound W hW i
    have m := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt t0) (normSq_nonneg (g i)))
      (show 0 ≤ 1 - normSq (W i i) by grind)
    have s := sq_nonneg (c.conj * (W i i * g i)).im
    have u : (c.conj * (W i i * g i)).re * (c.conj * (W i i * g i)).re ≤
        normSq (c.conj * (W i i * g i)) := by unfold normSq; grind
    rw [e] at u
    grind
  have eq := equal_case g c h0 _ suma ab fun ω unit => by
    have := hmax (diag ω) (diag_unitary ω unit)
    rw [pair_phases] at this
    exact this
  refine ⟨fun i => (normSq c)⁻¹ * (c.conj * (W i i * g i)).re, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr t0)) (eq i).1
  · have e := (eq i).2
    dsimp only
    generalize (c.conj * (W i i * g i)).re = a at e
    generalize normSq c = t, (normSq c)⁻¹ = v, normSq (g i) = G at k e ⊢
    grind
  · rw [sum_mul, suma]
    exact k

/-- **Sufficienza.** Da pesi razionali `ρᵢ ≥ 0` di somma uno con
`|gᵢ|² = t ρᵢ²` e `t ≠ 0` si costruisce una porta diagonale massima di valore
`t`. Che `t` sia somma di due quadrati segue: `t = |gⱼ/ρⱼ|²`. -/
theorem sufficient (g : Fin n → Gauss) (t : Rat) (ht : t ≠ 0) (ρ : Fin n → Rat)
    (h : ∀ i, 0 ≤ ρ i ∧ normSq (g i) = t * (ρ i * ρ i))
    (one : sum (List.finRange n) ρ = 1) :
    ∃ W, Maximum W (diag g) ∧ normSq (pair W (diag g)) = t := by
  have hd : ∀ i, 0 ≤ ρ i ∧ (ρ i = 0 → g i = 0) := fun i => ⟨(h i).1, fun z =>
    normSq_eq_zero (by rw [(h i).2, z]; grind)⟩
  have top : ∀ V, Unitary (act V) → normSq (pair V (diag g)) ≤ t := by
    intro V hV
    have s := sound _ (terms g ρ) (terms_cross g ρ hd) V hV
    have e : sum (List.finRange n) (fun i => (ρ i)⁻¹ * normSq (g i)) = t := by
      rw [sum_congr _ _ (fun i => t * ρ i) (fun i _ => ?_), sum_mul, one]
      · grind
      · rw [(h i).2]
        by_cases z : ρ i = 0
        · rw [z]
          grind
        · have k := Rat.inv_mul_cancel (ρ i) z
          generalize (ρ i)⁻¹ = v at k ⊢
          grind
    rw [cost_x g ρ (fun i => (h i).1), cost_y g ρ hd, one, e] at s
    grind
  have ex : ∃ j, ρ j ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have z := sum_zero (List.finRange n) ρ fun i _ =>
      Classical.byContradiction fun e => hn ⟨i, e⟩
    rw [one] at z
    exact absurd z (by decide +kernel)
  obtain ⟨j, hj⟩ := ex
  have nc : normSq ((⟨(ρ j)⁻¹, 0⟩ : Gauss) * g j) = t := by
    have k := Rat.inv_mul_cancel (ρ j) hj
    rw [Gauss.normSq_mul, (h j).2]
    generalize (ρ j)⁻¹ = v at k ⊢
    simp [normSq]
    grind
  generalize (⟨(ρ j)⁻¹, 0⟩ : Gauss) * g j = c at nc
  let ω : Fin n → Gauss := fun i =>
    if ρ i = 0 then 1 else (⟨(t * ρ i)⁻¹, 0⟩ : Gauss) * (c * (g i).conj)
  have unit : ∀ i, normSq (ω i) = 1 := by
    intro i
    by_cases z : ρ i = 0
    · simp only [ω, z, ite_true]
      decide +kernel
    · simp only [ω, z, ite_false]
      have k := Rat.inv_mul_cancel (t * ρ i) (fun e => by
        rcases Rat.mul_eq_zero.mp e with e | e
        · exact ht e
        · exact z e)
      rw [Gauss.normSq_mul, Gauss.normSq_mul, normSq_conj, nc, (h i).2]
      generalize (t * ρ i)⁻¹ = v at k ⊢
      simp [normSq]
      grind
  have prod : ∀ i, ω i * g i = c * (⟨ρ i, 0⟩ : Gauss) := by
    intro i
    by_cases z : ρ i = 0
    · simp only [ω, z, ite_true, (hd i).2 z]
      ext <;> simp
    · simp only [ω, z, ite_false]
      have k := Rat.inv_mul_cancel (t * ρ i) (fun e => by
        rcases Rat.mul_eq_zero.mp e with e | e
        · exact ht e
        · exact z e)
      have hn := (h i).2
      generalize (t * ρ i)⁻¹ = v, g i = z, ρ i = p at k hn ⊢
      simp only [normSq] at hn
      ext <;> simp [Gauss.conj] <;> grind
  have val : pair (diag ω) (diag g) = c := by
    rw [pair_phases, total_congr _ _ (fun i => c * (⟨ρ i, 0⟩ : Gauss)) (fun i _ => prod i),
      total_mul, total_real, one]
    ext <;> simp <;> grind
  refine ⟨diag ω, ⟨diag_unitary ω unit, fun V hV => ?_⟩, by rw [val, nc]⟩
  rw [val, nc]
  exact top V hV

/-- **Criterio diagonale.** Per `t ≠ 0`, una porta su ℚ(i) massima di valore
`t` esiste se e solo se `|gᵢ|² = t ρᵢ²` con razionali `ρᵢ ≥ 0` di somma uno. -/
theorem criterion (g : Fin n → Gauss) (t : Rat) (ht : t ≠ 0) :
    (∃ W, Maximum W (diag g) ∧ normSq (pair W (diag g)) = t) ↔
      ∃ ρ : Fin n → Rat, (∀ i, 0 ≤ ρ i ∧ normSq (g i) = t * (ρ i * ρ i)) ∧
        sum (List.finRange n) ρ = 1 := by
  constructor
  · rintro ⟨W, h, e⟩
    have := necessary g W h (by rw [e]; exact ht)
    rw [e] at this
    exact this
  · rintro ⟨ρ, h, one⟩
    exact sufficient g t ht ρ h one

/-- Un massimo di valore nullo esiste solo per la matrice nulla. -/
theorem zero_maximum (g : Fin n → Gauss) (W : Matrix n) (h : Maximum W (diag g))
    (h0 : normSq (pair W (diag g)) = 0) (j : Fin n) : g j = 0 := by
  apply Classical.byContradiction
  intro hn
  have pos : 0 < normSq (g j) := by
    have := normSq_nonneg (g j)
    have : normSq (g j) ≠ 0 := fun e => hn (normSq_eq_zero e)
    grind
  obtain ⟨b, hb, _, hi⟩ := square_between 0 _ Rat.le_refl pos
  let r : Fin n → Rat := fun i => if i = j then b else 0
  have rj : r j = b := by simp [r]
  have r0 : ∀ i, 0 ≤ r i := fun i => by
    by_cases ij : i = j
    · simp only [r, ij, ite_true]
      exact Rat.le_of_lt hb
    · simp only [r, ij, ite_false]
      exact Rat.le_refl
  have below : Below g 0 := by
    refine ⟨r, fun i => ⟨r0 i, ?_⟩, ?_⟩
    · by_cases ij : i = j
      · subst ij
        rw [rj]
        exact Rat.le_of_lt hi
      · simp only [r, ij, ite_false]
        have := normSq_nonneg (g i)
        grind
    · have m := sum_mem (List.finRange n) r (fun i _ => r0 i) j (List.mem_finRange j)
      rw [rj] at m
      exact Rat.mul_pos (by grind) (by grind)
  obtain ⟨U, hU, lt⟩ := beat g 0 below
  have := h.2 U hU
  grind

/-- **Esistenza.** `diag g` ha una porta massima su ℚ(i) se e solo se è nulla
oppure `|gᵢ|² = t ρᵢ²` con `t ≠ 0` e razionali `ρᵢ ≥ 0` di somma uno. -/
theorem maximum_iff (g : Fin n → Gauss) :
    (∃ W, Maximum W (diag g)) ↔
      (∀ i, g i = 0) ∨ ∃ (t : Rat) (ρ : Fin n → Rat), t ≠ 0 ∧
        (∀ i, 0 ≤ ρ i ∧ normSq (g i) = t * (ρ i * ρ i)) ∧ sum (List.finRange n) ρ = 1 := by
  constructor
  · rintro ⟨W, h⟩
    by_cases h0 : normSq (pair W (diag g)) = 0
    · exact Or.inl (zero_maximum g W h h0)
    · obtain ⟨ρ, hρ, one⟩ := necessary g W h h0
      exact Or.inr ⟨_, ρ, h0, hρ, one⟩
  · rintro (z | ⟨t, ρ, ht, hρ, one⟩)
    · refine ⟨diag fun _ => 1, diag_unitary _ fun _ => by decide +kernel, fun V _ => ?_⟩
      have e : ∀ U : Matrix n, pair U (diag g) = 0 := fun U => by
        rw [pair_diag]
        exact total_zero _ _ fun i _ => by rw [z i, Gauss.mul_zero]
      rw [e, e]
      exact Rat.le_refl
    · obtain ⟨W, h, _⟩ := sufficient g t ht ρ hρ one
      exact ⟨W, h⟩

/-- **Esistenza, senza pesi.** Se `g j ≠ 0`, `diag g` ha una porta massima su
ℚ(i) se e solo se ogni rapporto `|gᵢ|² / |gⱼ|²` è un quadrato razionale. -/
theorem maximum_iff_squares (g : Fin n → Gauss) (j : Fin n) (hj : g j ≠ 0) :
    (∃ W, Maximum W (diag g)) ↔
      ∀ i, ∃ k : Rat, 0 ≤ k ∧ normSq (g i) = normSq (g j) * (k * k) := by
  have nj : normSq (g j) ≠ 0 := fun e => hj (normSq_eq_zero e)
  rw [maximum_iff]
  constructor
  · rintro (z | ⟨t, ρ, ht, hρ, _⟩)
    · exact absurd (z j) hj
    · have rj : ρ j ≠ 0 := fun e => nj (by rw [(hρ j).2, e]; grind)
      have c := Rat.mul_inv_cancel (ρ j) rj
      have pj : 0 ≤ (ρ j)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by have := (hρ j).1; grind))
      intro i
      refine ⟨ρ i * (ρ j)⁻¹, Rat.mul_nonneg (hρ i).1 pj, ?_⟩
      rw [(hρ i).2, (hρ j).2]
      calc t * (ρ i * ρ i) = t * (ρ i * ρ i) * ((ρ j * (ρ j)⁻¹) * (ρ j * (ρ j)⁻¹)) := by
            rw [c]; grind
        _ = _ := by grind
  · intro h
    let k : Fin n → Rat := fun i => Classical.choose (h i)
    have hk : ∀ i, 0 ≤ k i ∧ normSq (g i) = normSq (g j) * (k i * k i) :=
      fun i => Classical.choose_spec (h i)
    have kj : k j = 1 := by
      have e := (hk j).2
      have p := (hk j).1
      have q : normSq (g j) * (k j * k j - 1) = 0 := by grind
      have := (Rat.mul_eq_zero.mp q).resolve_left nj
      have f : (k j - 1) * (k j + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp f with a | a <;> grind
    let S := sum (List.finRange n) k
    have Sp : 0 < S := by
      have m := sum_mem (List.finRange n) k (fun i _ => (hk i).1) j (List.mem_finRange j)
      rw [kj] at m
      grind
    have S0 : S ≠ 0 := by grind
    have c := Rat.inv_mul_cancel S S0
    have ip : 0 ≤ S⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr Sp)
    refine Or.inr ⟨normSq (g j) * (S * S), fun i => S⁻¹ * k i, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · intro e
      rcases Rat.mul_eq_zero.mp e with a | a
      · exact nj a
      · rcases Rat.mul_eq_zero.mp a with b | b <;> exact S0 b
    · exact Rat.mul_nonneg ip (hk i).1
    · rw [(hk i).2]
      calc normSq (g j) * (k i * k i) =
            normSq (g j) * (k i * k i) * ((S⁻¹ * S) * (S⁻¹ * S)) := by rw [c]; grind
        _ = _ := by grind
    · rw [sum_mul]
      exact c

/-! Tre parole. -/
namespace Example

/-- `diag (1, 1 + i, 2)`: l'estremo superiore è `(3 + √2)²`, irrazionale. -/
def three : Fin 3 → Gauss := fun i =>
  if i.val = 0 then 1 else if i.val = 1 then ⟨1, 1⟩ else 2

/-- `diag (1, i, 2)`: l'estremo superiore è `16`. -/
def units : Fin 3 → Gauss := fun i =>
  if i.val = 0 then 1 else if i.val = 1 then Gauss.i else 2

/-- Con tre parole e un estremo irrazionale: una porta supera `97/5` e una
fattorizzazione ferma ogni porta sotto `98/5`. -/
theorem bracket :
    (∃ W, Unitary (act W) ∧ 97 / 5 < normSq (pair W (diag three))) ∧
      ∃ ts : List (Term 3), cross ts = diag three ∧
        cost Term.x ts * cost Term.y ts < 98 / 5 ∧
        ∀ W, Unitary (act W) → normSq (pair W (diag three)) ≤ cost Term.x ts * cost Term.y ts := by
  constructor
  · exact beat three _ ⟨fun i => if i.val = 0 then 1 else if i.val = 1 then 141 / 100 else 2,
      by decide +kernel, by decide +kernel⟩
  · obtain ⟨ts, e, lt⟩ := certificate three (98 / 5)
      ⟨fun i => if i.val = 0 then 1 else if i.val = 1 then 71 / 50 else 2,
        by decide +kernel, by decide +kernel⟩
    exact ⟨ts, e, lt, fun W hW => sound _ ts e W hW⟩

/-- Ostacolo stretto con tre parole: nessuna porta su ℚ(i) è massima per
`diag (1, 1 + i, 2)`, perché `|1 + i|² / |1|² = 2` non è un quadrato razionale. -/
theorem no_maximum : ¬ ∃ W, Maximum W (diag three) := by
  intro h
  rcases (maximum_iff three).mp h with z | ⟨t, ρ, _, hρ, _⟩
  · exact absurd (z 0) (by decide +kernel)
  · have h0 := (hρ 0).2
    have h1 := (hρ 1).2
    rw [show normSq (three 0) = 1 by decide +kernel] at h0
    rw [show normSq (three 1) = 2 by decide +kernel] at h1
    have nz : ρ 0 ≠ 0 := fun e => by rw [e] at h0; grind
    have k := Rat.mul_inv_cancel (ρ 0) nz
    apply VisibilityCut.irrational (ρ 1 * (ρ 0)⁻¹)
    generalize (ρ 0)⁻¹ = v, ρ 0 = a, ρ 1 = b at h0 h1 k ⊢
    grind

/-- Ogni porta su ℚ(i) è migliorabile per `diag (1, 1 + i, 2)`. -/
theorem improvable (W : Matrix 3) (hW : Unitary (act W)) :
    ∃ U, Unitary (act U) ∧ normSq (pair W (diag three)) < normSq (pair U (diag three)) := by
  apply Classical.byContradiction
  intro hn
  apply no_maximum
  refine ⟨W, hW, fun U hU => ?_⟩
  apply Classical.byContradiction
  intro lt
  exact hn ⟨U, hU, by grind⟩

/-- Con tre parole il massimo può esistere: per `diag (1, i, 2)` vale `16`. -/
theorem attained : ∃ W, Maximum W (diag units) ∧ normSq (pair W (diag units)) = 16 :=
  sufficient units 16 (by decide +kernel)
    (fun i => if i.val = 0 then 1 / 4 else if i.val = 1 then 1 / 4 else 1 / 2)
    (by decide +kernel) (by decide +kernel)

end Example

end Universe.DiagonalWords
