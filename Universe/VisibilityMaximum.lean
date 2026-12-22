/-
Quando una porta razionale è ottima, in dimensione arbitraria.

`M` è il prodotto della porta per la matrice incrociata trasposta, dato per
colonne. `aligned_iff` caratterizza l'ottimo fra tutte le porte su ℚ(i):
`conj (tr M) · M` è hermitiana e positiva. La necessità confronta la porta
con le sole riflessioni complesse `step w d`; la sufficienza è la positività
di `(V − a) N (V − a)*`. Non servono SVD, densità, reali o teoria di Galois.
`maximum_iff` toglie la porta dall'enunciato: un massimo esiste se e solo se
esiste una matrice allineata con la stessa matrice di Gram.
-/
import Universe.Recoverability

namespace Universe.VisibilityMaximum

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds
open Universe.Recoverability
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)

variable {n : Nat}

/-- Matrici per colonne: `m j i` è l'entrata di riga `i` e colonna `j`. -/
abbrev Columns (n : Nat) := Fin n → Col n

def trace (m : Columns n) : Gauss := total (List.finRange n) fun j => m j j

/-- `x* M y`. -/
def sesq (m : Columns n) (x y : Col n) : Gauss :=
  total (List.finRange n) fun j => inner x (m j) * y j

/-- Hermitiana e positiva, letto sulla forma quadratica. -/
def Positive (m : Columns n) : Prop :=
  ∀ w, (sesq m w w).im = 0 ∧ 0 ≤ (sesq m w w).re

/-- `conj (tr M) · M` è positiva e domina `M` dove la traccia si annulla. -/
def Aligned (m : Columns n) : Prop :=
  ∀ w, ((trace m).conj * sesq m w w).im = 0 ∧
    normSq (sesq m w w) ≤ ((trace m).conj * sesq m w w).re * (inner w w).re

def Optimal (m : Columns n) : Prop :=
  ∀ V, Unitary V → normSq (trace (V ∘ m)) ≤ normSq (trace m)

/-! Necessità: riflessioni complesse. -/

theorem trace_step (m : Columns n) (w : Col n) (d : Gauss) :
    trace (step w d ∘ m) = trace m - inv d * sesq m w w := by
  have h := total_lin (List.finRange n) (fun j => m j j)
    (fun j => inner w (m j) * w j) (fun _ => 0) (fun _ => 0) (inv d) 0 0
  have e : trace (step w d ∘ m) = total (List.finRange n) fun j =>
      m j j - inv d * (inner w (m j) * w j) - 0 * (0 : Gauss) + 0 * 0 := by
    apply total_congr
    intro j _
    simp only [Function.comp, step, diff]
    ext <;> simp <;> grind
  rw [e, h, total_zeros]
  unfold trace sesq
  ext <;> simp <;> grind

private theorem linear_zero {a b : Rat} (h : ∀ s : Rat, a ≤ b * s) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · have q := h ((a - 1) / b)
    have e : b * ((a - 1) / b) = a - 1 := by rw [Rat.mul_comm, Rat.div_mul_cancel hb]
    rw [e] at q
    grind

private theorem self_im (w : Col n) : (inner w w).im = 0 := by
  have h := congrArg Gauss.im (symm w w)
  simp only [Gauss.conj] at h
  grind

/-- Moltiplicata per `|d|²`, la perdita di una riflessione è lineare in `Im d`. -/
private theorem loss (c q d : Gauss) (hd : d ≠ 0)
    (h : normSq (c - inv d * q) ≤ normSq c) :
    normSq q ≤ 2 * ((c.conj * q).re * d.re + (c.conj * q).im * d.im) := by
  have hn : normSq d ≠ 0 := fun h => hd (normSq_eq_zero h)
  have hdi : d * inv d = 1 := by
    have he := Rat.mul_inv_cancel _ hn
    simp only [normSq] at he
    ext <;> simp [inv, normSq, Rat.div_def] <;> grind
  have e : d * (c - inv d * q) = d * c - q := by
    calc d * (c - inv d * q) = d * c - (d * inv d) * q := by ext <;> simp <;> grind
      _ = _ := by rw [hdi, Gauss.one_mul]
  have m := Rat.mul_le_mul_of_nonneg_left h (normSq_nonneg d)
  have mul (x y : Gauss) : normSq x * normSq y = normSq (x * y) := by
    simp only [normSq, Gauss.re_mul, Gauss.im_mul]; grind
  rw [mul, mul, e] at m
  simp only [normSq, Gauss.conj, Gauss.re_mul, Gauss.im_mul, Gauss.re_sub, Gauss.im_sub] at m ⊢
  grind

theorem aligned_of_optimal {m : Columns n} (h : Optimal m) : Aligned m := by
  intro w
  let c := trace m
  let q := sesq m w w
  let l := (inner w w).re
  by_cases hl : l = 0
  · have hw : inner w w = 0 := Gauss.ext hl (self_im w)
    have z : w = fun _ => 0 := by
      have g := (full_iff (fun _ : Fin 1 => w) (fun _ => fun _ => 0)).mpr (by
        funext i j
        change inner w w = inner (fun _ => 0) (fun _ => 0)
        rw [hw, inner_eq]
        exact (total_zero _ _ fun _ _ => Gauss.mul_zero _).symm)
      obtain ⟨U, un, hU⟩ := g
      funext i
      have e := un.1 (w) (w)
      have := un.1 (basis i) w
      rw [basis_inner, hU 0, inner_eq] at this
      rw [← this]
      exact total_zero _ _ fun _ _ => Gauss.mul_zero _
    have hq : sesq m w w = 0 := total_zero _ _ fun j _ => by rw [z]; exact Gauss.mul_zero _
    rw [hq, Gauss.mul_zero, hw]
    decide +kernel
  · have key (s : Rat) : normSq q ≤ (c.conj * q).re * l + 2 * (c.conj * q).im * s := by
      let d : Gauss := ⟨l / 2, s⟩
      have hd : d ≠ 0 := fun e => hl (by have := congrArg Gauss.re e; simp [d] at this; grind)
      have hw : inner w w = d + d.conj := by
        ext
        · simp [d, Gauss.conj]; grind
        · rw [self_im]; simp [d, Gauss.conj]; grind
      have := loss c q d hd (by rw [← trace_step]; exact h _ (step_unitary w d hd hw))
      simp only [d] at this
      grind
    have im : (c.conj * q).im = 0 := by
      have := linear_zero (a := normSq q - (c.conj * q).re * l) (b := 2 * (c.conj * q).im)
        (fun s => by have := key s; grind)
      grind
    refine ⟨im, ?_⟩
    have := key 0
    change normSq q ≤ (c.conj * q).re * l
    grind

/-! Sufficienza. -/

private theorem sesq_diff (m : Columns n) (x y : Col n) (a : Gauss) :
    sesq m (diff x y a) (diff x y a) =
      sesq m x x - a * sesq m x y - a.conj * sesq m y x + (a.conj * a) * sesq m y y := by
  unfold sesq
  rw [← total_lin]
  apply total_congr
  intro j _
  rw [left]
  simp only [diff]
  ext <;> simp <;> grind

/-- Una forma quadratica reale viene da una forma hermitiana. -/
theorem hermitian {m : Columns n} {c : Gauss} (h : ∀ w, (c * sesq m w w).im = 0)
    (x y : Col n) : c * sesq m y x = (c * sesq m x y).conj := by
  have a := h (diff x y 1)
  have b := h (diff x y Gauss.i)
  have hx := h x
  have hy := h y
  rw [sesq_diff] at a b
  ext <;> simp [Gauss.conj] at a b hx hy ⊢ <;> grind

private theorem pre_basis {V : Col n → Col n} (hV : Unitary V) :
    ∃ p : Columns n, ∀ i x, inner (p i) x = V x i := by
  refine ⟨fun i => Classical.choose (hV.2 (basis i)), fun i x => ?_⟩
  rw [← hV.1, Classical.choose_spec (hV.2 (basis i)), basis_inner]

private theorem total_basis (m : Columns n) :
    total (List.finRange n) (fun i => sesq m (basis i) (basis i)) = trace m := by
  apply total_congr
  intro i _
  have := total_indicator (List.finRange n) (List.nodup_finRange n) i (fun j => m j i)
  simp only [List.mem_finRange, ite_true] at this
  rw [← this]
  apply total_congr
  intro j _
  rw [basis_inner]
  unfold basis
  split <;> simp only [Gauss.mul_one, Gauss.mul_zero]

private theorem total_pre {V : Col n → Col n} (hV : Unitary V) (m p : Columns n)
    (hp : ∀ i x, inner (p i) x = V x i) :
    total (List.finRange n) (fun i => sesq m (p i) (p i)) = trace m := by
  unfold sesq
  rw [total_comm]
  apply total_congr
  intro j _
  have e : (fun i => inner (p i) (m j) * p i j) =
      fun i => (V (basis j) i).conj * V (m j) i := by
    funext i
    rw [← hp i (basis j), ← hp i (m j), inner_basis]
    ext <;> simp [Gauss.conj] <;> grind
  rw [e, ← inner_eq, hV.1, basis_inner]

private theorem total_mixed {V : Col n → Col n} (m p : Columns n)
    (hp : ∀ i x, inner (p i) x = V x i) :
    total (List.finRange n) (fun i => sesq m (p i) (basis i)) = trace (V ∘ m) := by
  apply total_congr
  intro i _
  have := total_indicator (List.finRange n) (List.nodup_finRange n) i (fun j => inner (p i) (m j))
  simp only [List.mem_finRange, ite_true] at this
  change _ = V (m i) i
  rw [← hp, ← this]
  apply total_congr
  intro j _
  unfold basis
  split <;> simp only [Gauss.mul_one, Gauss.mul_zero]

private theorem total_re_nonneg {α : Type} (s : List α) (f : α → Gauss)
    (h : ∀ i, 0 ≤ (f i).re) : 0 ≤ (total s f).re := by
  induction s with
  | nil => exact Rat.le_refl
  | cons i s ih => exact Rat.add_nonneg (h i) ih

/-- La traccia di `(V − a) N (V − a)*`, con `N = conj c · M`, è non negativa. -/
private theorem slack {m : Columns n} {c : Gauss}
    (h : ∀ w, (c * sesq m w w).im = 0 ∧ 0 ≤ (c * sesq m w w).re)
    {V : Col n → Col n} (hV : Unitary V) (a : Gauss) :
    0 ≤ (c * trace m).re * (1 + normSq a) - 2 * (a * (c * trace (V ∘ m))).re := by
  obtain ⟨p, hp⟩ := pre_basis hV
  have pos := total_re_nonneg (List.finRange n)
    (fun i => c * sesq m (diff (p i) (basis i) a) (diff (p i) (basis i) a)) (fun i => (h _).2)
  have e : (fun i => c * sesq m (diff (p i) (basis i) a) (diff (p i) (basis i) a)) =
      fun i => c * sesq m (p i) (p i) - a * (c * sesq m (p i) (basis i))
        - a.conj * (c * sesq m (basis i) (p i))
        + (a.conj * a) * (c * sesq m (basis i) (basis i)) := by
    funext i
    rw [sesq_diff]
    ext <;> simp <;> grind
  have conj_total (f : Fin n → Gauss) :
      total (List.finRange n) (fun i => (f i).conj) = (total (List.finRange n) f).conj := by
    induction List.finRange n with
    | nil => exact (show (0 : Gauss) = Gauss.conj 0 by decide +kernel)
    | cons i s ih =>
      change (f i).conj + total s _ = (f i + total s f).conj
      rw [ih]
      ext <;> simp [Gauss.conj] <;> grind
  have s : (fun i => c * sesq m (basis i) (p i)) =
      fun i => (c * sesq m (p i) (basis i)).conj :=
    funext fun i => hermitian (fun w => (h w).1) _ _
  rw [e, total_lin, s, conj_total] at pos
  simp only [total_mul, total_pre hV m p hp, total_basis, total_mixed m p hp] at pos
  simp only [normSq]
  simp [Gauss.conj] at pos ⊢
  grind

/-- Se `conj (tr M) · M` è positiva e la traccia non è nulla, nessuna porta migliora. -/
theorem optimal_of_positive {m : Columns n} (h0 : trace m ≠ 0)
    (h : ∀ w, ((trace m).conj * sesq m w w).im = 0 ∧
      0 ≤ ((trace m).conj * sesq m w w).re) : Optimal m := by
  intro V hV
  let c := trace m
  let z := trace (V ∘ m)
  let t := normSq c
  have ht : t ≠ 0 := fun e => h0 (normSq_eq_zero e)
  have tpos : 0 < t := by have := normSq_nonneg c; grind
  have hi := Rat.mul_inv_cancel _ ht
  have hc : (c.conj * c).re = t := by simp [t, normSq, Gauss.conj]; grind
  let y := c.conj * z
  have hy : normSq y = t * normSq z := by
    simp [y, t, normSq, Gauss.conj]; grind
  have s := slack h hV ((⟨t⁻¹, 0⟩ : Gauss) * y.conj)
  change 0 ≤ (c.conj * c).re * (1 + normSq _) - 2 * (_ * y).re at s
  rw [hc] at s
  have e1 : normSq ((⟨t⁻¹, 0⟩ : Gauss) * y.conj) = t⁻¹ * t⁻¹ * normSq y := by
    simp [normSq, Gauss.conj]; grind
  have e2 : ((⟨t⁻¹, 0⟩ : Gauss) * y.conj * y).re = t⁻¹ * normSq y := by
    simp [normSq, Gauss.conj]; grind
  rw [e1, e2, hy] at s
  change normSq z ≤ t
  have : t * (1 + t⁻¹ * t⁻¹ * (t * normSq z)) - 2 * (t⁻¹ * (t * normSq z)) = t - normSq z := by
    calc _ = t + (t * t⁻¹) * (t * t⁻¹) * normSq z - 2 * (t * t⁻¹) * normSq z := by grind
      _ = _ := by rw [hi]; grind
  rw [this] at s
  grind

private theorem sesq_basis (m : Columns n) (i j : Fin n) :
    sesq m (basis i) (basis j) = m j i := by
  have := total_indicator (List.finRange n) (List.nodup_finRange n) j (fun k => m k i)
  simp only [List.mem_finRange, ite_true] at this
  rw [← this]
  apply total_congr
  intro k _
  rw [basis_inner]
  unfold basis
  split <;> simp only [Gauss.mul_one, Gauss.mul_zero]

/-- Una forma quadratica nulla viene dalla matrice nulla. -/
theorem eq_zero_of_quadratic {m : Columns n} (h : ∀ w, sesq m w w = 0) (j i : Fin n) :
    m j i = 0 := by
  have a := h (diff (basis i) (basis j) 1)
  have b := h (diff (basis i) (basis j) Gauss.i)
  rw [sesq_diff, h, h, sesq_basis, sesq_basis] at a b
  have a1 := congrArg Gauss.re a
  have a2 := congrArg Gauss.im a
  have b1 := congrArg Gauss.re b
  have b2 := congrArg Gauss.im b
  ext <;> simp [Gauss.conj] at a1 a2 b1 b2 ⊢ <;> grind

/-- **Ottimalità razionale.** `M` è ottima fra le porte su ℚ(i) se e solo se è allineata. -/
theorem aligned_iff (m : Columns n) : Optimal m ↔ Aligned m := by
  refine ⟨aligned_of_optimal, fun h => ?_⟩
  by_cases h0 : trace m = 0
  · have z (w : Col n) : sesq m w w = 0 := by
      have q := (h w).2
      rw [h0] at q
      have e : ((0 : Gauss).conj * sesq m w w).re = 0 := by simp [Gauss.conj]; grind
      rw [e, Rat.zero_mul] at q
      exact normSq_eq_zero (Rat.le_antisymm q (normSq_nonneg _))
    have mz : m = fun _ => fun _ => 0 :=
      funext fun j => funext fun i => eq_zero_of_quadratic z j i
    intro V hV
    have v0 : V (fun _ => 0) = fun _ => 0 := by
      funext i
      obtain ⟨p, hp⟩ := pre_basis hV
      rw [← hp, inner_eq]
      exact total_zero _ _ fun _ _ => Gauss.mul_zero _
    have : trace (V ∘ m) = trace m := by
      apply total_congr
      intro i _
      change V (m i) i = m i i
      rw [mz, v0]
    rw [this]
    exact Rat.le_refl
  · refine optimal_of_positive h0 fun w => ⟨(h w).1, ?_⟩
    have q := (h w).2
    by_cases hl : (inner w w).re = 0
    · rw [hl, Rat.mul_zero] at q
      have := normSq_eq_zero (Rat.le_antisymm q (normSq_nonneg _))
      rw [this, Gauss.mul_zero]
      exact Rat.le_refl
    · have hp := inner_nonneg w
      have q' := Rat.le_trans (normSq_nonneg _) q
      have lp : 0 < (inner w w).re := by grind
      exact Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul]; exact q') lp

/-! Esistenza del massimo. -/

theorem unitary_comp {U V : Col n → Col n} (hU : Unitary U) (hV : Unitary V) :
    Unitary (U ∘ V) :=
  ⟨fun x y => (hU.1 _ _).trans (hV.1 x y), hU.2.comp hV.2⟩

theorem matrix_of_unitary {U : Col n → Col n} (hU : Unitary U) :
    ∃ W : Matrix n, act W = U := by
  obtain ⟨p, hp⟩ := pre_basis hU
  refine ⟨fun i j => (p i j).conj, ?_⟩
  funext x i
  exact hp i x

theorem pair_trace (W G : Matrix n) : pair W G = trace (act W ∘ G) := rfl

/-- `W` è massima fra tutte le porte razionali. -/
def Maximum (W G : Matrix n) : Prop :=
  Unitary (act W) ∧ ∀ V, Unitary (act V) → normSq (pair V G) ≤ normSq (pair W G)

theorem maximum_optimal {W G : Matrix n} (hW : Unitary (act W)) :
    Maximum W G ↔ Optimal (act W ∘ G) := by
  constructor
  · rintro ⟨_, h⟩ V hV
    obtain ⟨X, hX⟩ := matrix_of_unitary (unitary_comp hV hW)
    have := h X (by rw [hX]; exact unitary_comp hV hW)
    rw [pair_trace, hX] at this
    exact this
  · intro h
    refine ⟨hW, fun V hV => ?_⟩
    obtain ⟨p, hp⟩ := pre_basis hW
    obtain ⟨U, hU, hits⟩ := (full_iff (act W ∘ G) (act V ∘ G)).mpr (by
      funext i j
      exact (hW.1 _ _).trans (hV.1 _ _).symm)
    have := h U hU
    rw [show U ∘ (act W ∘ G) = act V ∘ G from funext hits] at this
    exact this

/-- **Esistenza.** Un massimo razionale esiste se e solo se una matrice allineata
ha la stessa matrice di Gram; allora il valore massimo è `|tr M|²`. -/
theorem maximum_iff (G : Matrix n) :
    (∃ W, Maximum W G) ↔ ∃ m : Columns n, Aligned m ∧ reduced G = reduced m := by
  constructor
  · rintro ⟨W, h⟩
    refine ⟨act W ∘ G, (aligned_iff _).mp ((maximum_optimal h.1).mp h), ?_⟩
    funext i j
    exact (h.1.1 _ _).symm
  · rintro ⟨m, hm, gram⟩
    obtain ⟨U, hU, hits⟩ := (full_iff G m).mpr gram
    obtain ⟨W, rfl⟩ := matrix_of_unitary hU
    refine ⟨W, (maximum_optimal hU).mpr ?_⟩
    rw [show act W ∘ G = m from funext hits]
    exact (aligned_iff m).mpr hm

/-! Forma polare: `M = c R`. -/

def scale (c : Gauss) (r : Columns n) : Columns n := fun j i => c * r j i

theorem trace_scale (c : Gauss) (r : Columns n) : trace (scale c r) = c * trace r :=
  total_mul _ c _

theorem sesq_scale (c : Gauss) (r : Columns n) (x y : Col n) :
    sesq (scale c r) x y = c * sesq r x y := by
  unfold sesq
  rw [← total_mul]
  apply total_congr
  intro j _
  have : inner x (scale c r j) = c * inner x (r j) := by
    rw [inner_eq, inner_eq, ← total_mul]
    apply total_congr
    intro i _
    simp only [scale]
    ext <;> simp <;> grind
  rw [this, Gauss.mul_assoc]

/-- **Radice polare razionale.** Un massimo non nullo esiste se e solo se
`C = U (c R)` con `R` razionale, positiva e di traccia uno. Il valore è `|c|²`:
la razionalità di `R` è una conseguenza, non un'ipotesi. -/
theorem polar_iff (G : Matrix n) :
    (∃ W, Maximum W G ∧ pair W G ≠ 0) ↔
      ∃ (c : Gauss) (r : Columns n), c ≠ 0 ∧ Positive r ∧ trace r = 1 ∧
        reduced G = reduced (scale c r) := by
  constructor
  · rintro ⟨W, h, h0⟩
    let c := pair W G
    have hn : normSq c ≠ 0 := fun e => h0 (normSq_eq_zero e)
    have hcc : c * inv c = 1 := by
      have he := Rat.mul_inv_cancel _ hn
      simp only [normSq] at he
      ext <;> simp [inv, normSq, Rat.div_def] <;> grind
    have back : scale c (scale (inv c) (act W ∘ G)) = act W ∘ G := by
      funext j i
      change c * (inv c * _) = _
      rw [← Gauss.mul_assoc, hcc, Gauss.one_mul]
    have al := (aligned_iff _).mp ((maximum_optimal h.1).mp h)
    refine ⟨c, scale (inv c) (act W ∘ G), h0, ?_, ?_, ?_⟩
    · intro w
      have q := al w
      rw [sesq_scale]
      let s := sesq (act W ∘ G) w w
      have hp : 0 ≤ (c.conj * s).re := by
        by_cases hl : (inner w w).re = 0
        · have q2 := q.2
          rw [hl, Rat.mul_zero] at q2
          have : s = 0 := normSq_eq_zero (Rat.le_antisymm q2 (normSq_nonneg _))
          rw [this, Gauss.mul_zero]
          exact Rat.le_refl
        · have hq := inner_nonneg w
          have lp : 0 < (inner w w).re := by grind
          exact Rat.le_of_mul_le_mul_right
            (by rw [Rat.zero_mul]; exact Rat.le_trans (normSq_nonneg _) q.2) lp
      have hz : (c.conj * s).im = 0 := q.1
      have pos : 0 ≤ (normSq c)⁻¹ := by
        have := normSq_nonneg c
        exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
      have e : inv c * s = (⟨(normSq c)⁻¹, 0⟩ : Gauss) * (c.conj * s) := by
        ext <;> simp [inv, Gauss.conj, Rat.div_def] <;> grind
      change (inv c * s).im = 0 ∧ 0 ≤ (inv c * s).re
      rw [e]
      have m := Rat.mul_nonneg pos hp
      refine ⟨?_, ?_⟩
      · rw [Gauss.im_mul, hz]; simp; grind
      · rw [Gauss.re_mul, hz]; simp only; grind
    · rw [trace_scale, ← pair_trace, Gauss.mul_comm]
      exact hcc
    · rw [back]
      funext i j
      exact (h.1.1 _ _).symm
  · rintro ⟨c, r, h0, hr, ht, gram⟩
    obtain ⟨U, hU, hits⟩ := (full_iff G (scale c r)).mpr gram
    obtain ⟨W, rfl⟩ := matrix_of_unitary hU
    have e : act W ∘ G = scale c r := funext hits
    have tr : trace (scale c r) = c := by rw [trace_scale, ht, Gauss.mul_one]
    refine ⟨W, (maximum_optimal hU).mpr ?_, by rw [pair_trace, e, tr]; exact h0⟩
    rw [e]
    refine optimal_of_positive (by rw [tr]; exact h0) fun w => ?_
    rw [tr, sesq_scale]
    have eq : c.conj * (c * sesq r w w) = (⟨normSq c, 0⟩ : Gauss) * sesq r w w := by
      ext <;> simp [normSq, Gauss.conj] <;> grind
    rw [eq]
    have m := Rat.mul_nonneg (normSq_nonneg c) (hr w).2
    refine ⟨?_, ?_⟩
    · rw [Gauss.im_mul, (hr w).1]; simp; grind
    · rw [Gauss.re_mul, (hr w).1]; simp only; grind

/-- **Criterio aritmetico, data la radice.** Se `C*C = t R²` con `R` razionale,
positiva e di traccia uno e `t ≠ 0`, il valore `t` è raggiunto se e solo se è
somma di due quadrati razionali, e allora è il massimo. -/
theorem criterion (G : Matrix n) (r : Columns n) (t : Rat) (ht : t ≠ 0)
    (hr : Positive r) (tr : trace r = 1)
    (gram : ∀ i j, reduced G i j = (⟨t, 0⟩ : Gauss) * reduced r i j) :
    (∃ W, Maximum W G ∧ normSq (pair W G) = t) ↔ ∃ x y : Rat, x * x + y * y = t := by
  constructor
  · rintro ⟨W, _, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x, y, h⟩
    let c : Gauss := ⟨x, y⟩
    have hc : normSq c = t := h
    have g : reduced G = reduced (scale c r) := by
      funext i j
      rw [gram]
      unfold reduced
      rw [inner_eq, inner_eq, ← total_mul]
      apply total_congr
      intro k _
      rw [← hc]
      simp only [scale]
      ext <;> simp [normSq, Gauss.conj] <;> grind
    obtain ⟨U, hU, hits⟩ := (full_iff G (scale c r)).mpr g
    obtain ⟨W, rfl⟩ := matrix_of_unitary hU
    have e : act W ∘ G = scale c r := funext hits
    have tc : trace (scale c r) = c := by rw [trace_scale, tr, Gauss.mul_one]
    have c0 : c ≠ 0 := fun e => ht (by rw [← hc, e]; decide +kernel)
    refine ⟨W, (maximum_optimal hU).mpr ?_, by rw [pair_trace, e, tc]; exact hc⟩
    rw [e]
    refine optimal_of_positive (by rw [tc]; exact c0) fun w => ?_
    rw [tc, sesq_scale]
    have eq : c.conj * (c * sesq r w w) = (⟨normSq c, 0⟩ : Gauss) * sesq r w w := by
      ext <;> simp [normSq, Gauss.conj] <;> grind
    rw [eq]
    have m := Rat.mul_nonneg (normSq_nonneg c) (hr w).2
    refine ⟨?_, ?_⟩
    · rw [Gauss.im_mul, (hr w).1]; simp; grind
    · rw [Gauss.re_mul, (hr w).1]; simp only; grind

end Universe.VisibilityMaximum
