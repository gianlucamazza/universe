/-
I livelli del recupero locale in un'unica rappresentazione.

I rami sono colonne `u b`, `v b` sui siti accessibili, una per parola
nascosta `b`, come in `RationalRecovery` e `VisibilityBounds`. La forma
`form u v p q = Σ_b ⟨u_b, p⟩⟨q, v_b⟩` è l'operatore `Σ_b |v_b⟩⟨u_b|` letto
fra due vettori; le sue entrate di base sono la matrice incrociata
`cross (branches u v)`, cioè la matrice di Gram del resto.

`signal_iff` è il criterio del primo segnale per unitari arbitrari: senza
stringhe di Pauli e senza matrici. La necessità usa una base, la
sufficienza i passi `step` di `RationalRecovery` e la polarizzazione.
`levels` mette accanto il criterio del recupero integrale.
-/
import Universe.VisibilityBounds

namespace Universe.Recoverability

open Universe.Ring Universe.RationalRecovery Universe.VisibilityBounds

variable {n m : Nat}

/-! Somme finite. -/

def total {α : Type} (s : List α) (f : α → Gauss) : Gauss :=
  s.foldr (fun i a => f i + a) 0

theorem total_congr {α : Type} (s : List α) (f g : α → Gauss) (h : ∀ i ∈ s, f i = g i) :
    total s f = total s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change f i + total s f = g i + total s g
    rw [h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem total_zeros {α : Type} (s : List α) : total s (fun _ => (0 : Gauss)) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change 0 + total s (fun _ => 0) = 0
    rw [ih]
    ext <;> simp <;> grind

theorem total_zero {α : Type} (s : List α) (f : α → Gauss) (h : ∀ i ∈ s, f i = 0) :
    total s f = 0 := by
  rw [total_congr s f (fun _ => 0) h, total_zeros]

theorem total_add {α : Type} (s : List α) (f g : α → Gauss) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => ext <;> simp [total] <;> grind
  | cons i s ih =>
    change f i + g i + total s _ = (f i + total s f) + (g i + total s g)
    rw [ih]
    ext <;> simp <;> grind

/-- Quattro termini con coefficienti: basta per la polarizzazione e i passi. -/
theorem total_lin {α : Type} (s : List α) (A B C D : α → Gauss) (b c d : Gauss) :
    total s (fun i => A i - b * B i - c * C i + d * D i) =
      total s A - b * total s B - c * total s C + d * total s D := by
  induction s with
  | nil => ext <;> simp [total] <;> grind
  | cons i s ih =>
    change _ + total s _ = (A i + total s A) - b * (B i + total s B)
      - c * (C i + total s C) + d * (D i + total s D)
    rw [ih]
    ext <;> simp <;> grind

theorem total_mul {α : Type} (s : List α) (c : Gauss) (f : α → Gauss) :
    total s (fun i => c * f i) = c * total s f := by
  have h := total_lin s (fun _ => 0) f (fun _ => 0) (fun _ => 0) (-c) 0 0
  have z : total s (fun _ => (0 : Gauss)) = 0 := total_zeros s
  rw [z] at h
  have e : (fun i => (0 : Gauss) - -c * f i - 0 * (0 : Gauss) + 0 * 0) = fun i => c * f i := by
    funext i; ext <;> simp <;> grind
  rw [e] at h
  rw [h]
  ext <;> simp <;> grind

theorem total_comm {α β : Type} (s : List α) (t : List β) (f : α → β → Gauss) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil => exact (total_zeros t).symm
  | cons i s ih =>
    change total t (f i) + total s _ = total t (fun j => f i j + total s (fun k => f k j))
    rw [ih, total_add]

theorem total_indicator (s : List (Fin n)) (hs : s.Nodup) (k : Fin n) (f : Fin n → Gauss) :
    total s (fun i => if i = k then f i else 0) = if k ∈ s then f k else 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    change (if i = k then f i else 0) + total s _ = _
    rw [ih hs]
    by_cases e : i = k
    · subst e
      simp [hi]
      ext <;> simp <;> grind
    · have : k ≠ i := fun h => e h.symm
      simp [e, this]
      ext <;> simp <;> grind

/-! Vettori di base e risoluzione dell'identità. -/

def basis (k : Fin n) : Col n := fun i => if i = k then 1 else 0

theorem inner_eq (x y : Col n) :
    inner x y = total (List.finRange n) (fun i => (x i).conj * y i) := rfl

theorem signal_eq (u v : Fin m → Col n) :
    signal u v = total (List.finRange m) (fun b => inner (u b) (v b)) := rfl

theorem inner_basis (x : Col n) (k : Fin n) : inner x (basis k) = (x k).conj := by
  rw [inner_eq]
  have := total_indicator (List.finRange n) (List.nodup_finRange n) k (fun i => (x i).conj)
  simp only [List.mem_finRange, ite_true] at this
  rw [← this]
  apply total_congr
  intro i _
  unfold basis
  split <;> ext <;> simp <;> grind

theorem basis_inner (k : Fin n) (y : Col n) : inner (basis k) y = y k := by
  rw [inner_eq]
  have := total_indicator (List.finRange n) (List.nodup_finRange n) k y
  simp only [List.mem_finRange, ite_true] at this
  rw [← this]
  apply total_congr
  intro i _
  unfold basis
  split <;> ext <;> simp [Gauss.conj] <;> grind

theorem resolve (x y : Col n) :
    inner x y = total (List.finRange n) (fun k => inner x (basis k) * inner (basis k) y) := by
  rw [inner_eq]
  apply total_congr
  intro k _
  rw [inner_basis, basis_inner]

/-! La forma del resto. -/

def form (u v : Fin m → Col n) (p q : Col n) : Gauss :=
  total (List.finRange m) (fun b => inner (u b) p * inner q (v b))

/-- Il resto è un registro perfetto: `Σ_b |v_b⟩⟨u_b| = 0`. -/
def Blind (u v : Fin m → Col n) : Prop := ∀ p q, form u v p q = 0

private theorem cross_map (s : List (Fin m)) (u v : Fin m → Col n) (i j : Fin n) :
    cross (s.map fun b => (⟨u b, v b, 1, by decide⟩ : Term n)) i j =
      total s (fun b => (u b i).conj * v b j) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.map_cons, cross]
    rw [ih]
    change _ = (u b i).conj * v b j + total s _
    ext <;> simp <;> grind

/-- Le entrate di base della forma sono la matrice incrociata. -/
theorem form_basis (u v : Fin m → Col n) (i j : Fin n) :
    form u v (basis i) (basis j) = cross (branches u v) i j := by
  unfold branches
  rw [cross_map]
  apply total_congr
  intro b _
  rw [inner_basis, basis_inner]

theorem form_right (u v : Fin m → Col n) (p q : Col n) :
    form u v p q = total (List.finRange n) (fun j => (q j).conj * form u v p (basis j)) := by
  unfold form
  have e : ∀ b ∈ List.finRange m, inner (u b) p * inner q (v b) =
      total (List.finRange n) (fun j => (q j).conj * (inner (u b) p * inner (basis j) (v b))) := by
    intro b _
    rw [inner_eq q, ← total_mul]
    apply total_congr
    intro j _
    rw [basis_inner]
    ext <;> simp <;> grind
  rw [total_congr _ _ _ e, total_comm]
  apply total_congr
  intro j _
  exact total_mul _ _ _

theorem form_left (u v : Fin m → Col n) (p q : Col n) :
    form u v p q = total (List.finRange n) (fun i => p i * form u v (basis i) q) := by
  unfold form
  have e : ∀ b ∈ List.finRange m, inner (u b) p * inner q (v b) =
      total (List.finRange n) (fun i => p i * (inner (u b) (basis i) * inner q (v b))) := by
    intro b _
    rw [inner_eq (u b) p]
    rw [show (fun i => p i * (inner (u b) (basis i) * inner q (v b))) =
      fun i => inner q (v b) * ((u b i).conj * p i) by
        funext i; rw [inner_basis]; ext <;> simp <;> grind]
    rw [total_mul]
    ext <;> simp <;> grind
  rw [total_congr _ _ _ e, total_comm]
  apply total_congr
  intro i _
  exact total_mul _ _ _

/-- Il resto è perfetto se e solo se la matrice incrociata è nulla. -/
theorem blind_iff (u v : Fin m → Col n) :
    Blind u v ↔ cross (branches u v) = fun _ _ => 0 := by
  constructor
  · intro h
    funext i j
    rw [← form_basis]
    exact h _ _
  · intro h p q
    rw [form_left]
    apply total_zero
    intro i _
    rw [form_right]
    have z : total (List.finRange n) (fun j => (q j).conj * form u v (basis i) (basis j)) = 0 := by
      apply total_zero
      intro j _
      rw [form_basis, h]
      ext <;> simp <;> grind
    rw [z]
    ext <;> simp <;> grind

/-! Necessità: un registro perfetto spegne ogni unitario. -/

theorem silent {u v : Fin m → Col n} (h : Blind u v) (U : Col n → Col n) (hU : Unitary U) :
    signal u (U ∘ v) = 0 := by
  have pre : ∀ k : Fin n, ∃ a, U a = basis k := fun k => hU.2 (basis k)
  let a := fun k => Classical.choose (pre k)
  have ha : ∀ k, U (a k) = basis k := fun k => Classical.choose_spec (pre k)
  rw [signal_eq]
  have e : ∀ b ∈ List.finRange m, inner (u b) ((U ∘ v) b) =
      total (List.finRange n) (fun k => inner (u b) (basis k) * inner (a k) (v b)) := by
    intro b _
    rw [resolve]
    apply total_congr
    intro k _
    rw [← ha k, Function.comp_apply, hU.1, ha k]
  rw [total_congr _ _ _ e, total_comm]
  exact total_zero _ _ fun k _ => h (basis k) (a k)

/-! Sufficienza: passi razionali e polarizzazione. -/

private theorem inner_self_im (w : Col n) : (inner w w).im = 0 := by
  have h := congrArg Gauss.im (symm w w)
  simp [Gauss.conj] at h
  grind

/-- Il passo con parte immaginaria `s` di `d` è unitario. -/
def probe (w : Col n) (s : Rat) : Gauss := ⟨(inner w w).re / 2, s⟩

theorem probe_unitary (w : Col n) (s : Rat) (hs : s ≠ 0) : Unitary (step w (probe w s)) := by
  apply step_unitary
  · intro h
    exact hs (congrArg Gauss.im h)
  · ext
    · simp [probe, Gauss.conj]; grind
    · simp [probe, Gauss.conj, inner_self_im]; grind

theorem step_signal (u v : Fin m → Col n) (w : Col n) (d : Gauss) :
    signal u (step w d ∘ v) = signal u v - inv d * form u v w w := by
  rw [signal_eq, signal_eq]
  have e : ∀ b ∈ List.finRange m, inner (u b) ((step w d ∘ v) b) =
      inner (u b) (v b) - inv d * (inner (u b) w * inner w (v b)) - 0 * 0 + 0 * 0 := by
    intro b _
    change inner (u b) (diff (v b) w (inv d * inner w (v b))) = _
    rw [right]
    ext <;> simp <;> grind
  rw [total_congr _ _ _ e, total_lin]
  unfold form
  have z : total (List.finRange m) (fun _ => (0 : Gauss)) = 0 := total_zeros _
  rw [z]
  ext <;> simp <;> grind

theorem diagonal {u v : Fin m → Col n}
    (h : ∀ U, Unitary U → signal u (U ∘ v) = 0) (w : Col n) : form u v w w = 0 := by
  have h1 := h _ (probe_unitary w 1 (by decide))
  have h2 := h _ (probe_unitary w (-1) (by decide))
  rw [step_signal] at h1 h2
  let F := form u v w w
  let r := (inner w w).re / 2
  have hn : 0 < r * r + 1 := by
    have : 0 ≤ r * r := by
      rcases (Rat.le_total : (0 : Rat) ≤ r ∨ r ≤ 0) with k | k
      · exact Rat.mul_nonneg k k
      · have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -r) (by grind : (0 : Rat) ≤ -r); grind
    grind
  have d : (inv (probe w 1) - inv (probe w (-1))) * F = 0 := by
    have := congrArg Gauss.re h1; have := congrArg Gauss.im h1
    have := congrArg Gauss.re h2; have := congrArg Gauss.im h2
    ext <;> simp at * <;> grind
  have ne : inv (probe w 1) - inv (probe w (-1)) ≠ 0 := by
    intro z
    have k := congrArg Gauss.im z
    simp only [Gauss.im_sub, Gauss.im_zero, inv, probe, Gauss.normSq, Rat.div_def] at k
    generalize (inner w w).re * 2⁻¹ = x at k
    have e : x * x + -1 * -1 = x * x + 1 * 1 := by grind
    rw [e] at k
    have sq : 0 ≤ x * x := by
      rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with c | c
      · exact Rat.mul_nonneg c c
      · have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -x) (by grind : (0 : Rat) ≤ -x); grind
    have := Rat.inv_pos.mpr (show 0 < x * x + 1 * 1 by grind)
    grind
  have d' : (inv (probe w 1) - inv (probe w (-1))) * F =
      (inv (probe w 1) - inv (probe w (-1))) * 0 := by
    rw [d]; ext <;> simp <;> grind
  exact LocalRecovery.injective_of_ne ne d'

theorem polarize {u v : Fin m → Col n} (h : ∀ w, form u v w w = 0) : Blind u v := by
  intro p q
  have expand (a : Gauss) : form u v (diff p q a) (diff p q a) =
      form u v p p - a.conj * form u v p q - a * form u v q p + (a * a.conj) * form u v q q := by
    unfold form
    rw [← total_lin]
    apply total_congr
    intro b _
    rw [right, left]
    ext <;> simp [Gauss.conj] <;> grind
  have e1 := expand 1
  have ei := expand Gauss.i
  rw [h, h p, h q] at e1 ei
  have := congrArg Gauss.re e1; have := congrArg Gauss.im e1
  have := congrArg Gauss.re ei; have := congrArg Gauss.im ei
  ext <;> simp [Gauss.conj] at * <;> grind

/-- Criterio del primo segnale per unitari arbitrari sui siti accessibili. -/
theorem signal_iff (u v : Fin m → Col n) :
    (∃ U, Unitary U ∧ signal u (U ∘ v) ≠ 0) ↔ ¬ Blind u v := by
  constructor
  · rintro ⟨U, hU, ne⟩ b
    exact ne (silent b U hU)
  · intro nb
    apply Classical.byContradiction
    intro none
    apply nb
    apply polarize
    apply diagonal
    intro U hU
    exact Classical.byContradiction fun ne => none ⟨U, hU, ne⟩

/-- I due livelli esatti sugli stessi rami: primo segnale e recupero integrale. -/
theorem levels (u v : Fin m → Col n) :
    ((∃ U, Unitary U ∧ signal u (U ∘ v) ≠ 0) ↔ cross (branches u v) ≠ fun _ _ => 0) ∧
    ((∃ U, Unitary U ∧ ∀ b, U (v b) = u b) ↔ reduced v = reduced u) :=
  ⟨(signal_iff u v).trans (not_congr (blind_iff u v)), full_iff v u⟩

end Universe.Recoverability
