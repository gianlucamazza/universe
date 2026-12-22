/-
State calibration in arbitrary finite dimension over Gaussian rationals.
Trace normalization determines an omitted diagonal calibration. The PSD
trace inequality is proved by rational Schur elimination, including zero
pivots, without a spectral theorem, square roots, or Mathlib.
-/
import Universe.EffectsDimension
namespace Universe.EffectsState
open Universe.EffectsDimension
open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.VisibilityBounds (Matrix act)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_nonneg)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)
variable {n : Nat}

/-- If two additive responses have the same normalization, one diagonal
calibration is determined by the others. -/
theorem diagonal_from_normalization {f g : Matrix n → Rat}
    (hf : Additive f) (hg : Additive g) (a : Fin n)
    (hn : f one = g one) (h : ∀ k, k ≠ a → f (P k) = g (P k)) :
    f (P a) = g (P a) := by
  let d : Fin n → Rat := fun k => f (P k) - g (P k)
  have he : sum (List.finRange n) (fun k => d k + g (P k)) =
      sum (List.finRange n) (fun k => f (P k)) := by
    apply sum_congr
    intro k _
    simp [d] <;> grind
  rw [sum_add, ← born_one hf, ← born_one hg] at he
  have hz : sum (List.finRange n) d = 0 := by grind
  have hi := total_indicator (List.finRange n) (List.nodup_finRange n)
    a (fun k => real (d k))
  simp only [List.mem_finRange, ite_true] at hi
  have hr := congrArg Gauss.re hi
  rw [re_total, re_real] at hr
  have e : sum (List.finRange n) d =
      sum (List.finRange n) (fun k => (if k = a then real (d k) else 0).re) := by
    apply sum_congr
    intro k _
    by_cases hk : k = a
    · simp [hk]
    · simp [hk, d, h k hk] <;> grind
  rw [e, hr] at hz
  change f (P a) - g (P a) = 0 at hz
  grind

/-- With normalization supplied, the n²-1 remaining entries of the grid
determine the additive response on every rational effect. -/
theorem normalized_unique_cal {f g : Matrix n → Rat}
    (hf : Additive f) (hg : Additive g) (a : Fin n)
    (hn : f one = g one)
    (hc : ∀ k l, k ≠ a ∨ l ≠ a → f (cal k l) = g (cal k l))
    (E : Matrix n) (hE : Valid E) : f E = g E := by
  apply unique_cal hf hg _ E hE
  intro k l
  by_cases hk : k = a
  · by_cases hl : l = a
    · subst k
      subst l
      simp only [cal, ite_true]
      exact diagonal_from_normalization hf hg a hn (fun i hi => by
        simpa [cal] using hc i i (.inl hi))
    · exact hc k l (.inr hl)
  · exact hc k l (.inl hk)

/-- Rational quadratic-form positivity, including Hermiticity. -/
def PSD (A : Matrix n) : Prop := Herm A ∧ ∀ v, 0 ≤ quad A v

private def column (A : Matrix n) (k : Fin n) : Col n := fun i => A i k

private def form (A : Matrix n) (x y : Col n) : Gauss :=
  total (List.finRange n) fun j => inner x (column A j) * y j

private theorem form_eq (A : Matrix n) (x y : Col n) :
    form A x y = inner x (act A y) := by
  unfold form
  rw [inner_eq]
  have e : (total (List.finRange n) fun j =>
      inner x (column A j) * y j) =
      total (List.finRange n) (fun j => total (List.finRange n) fun i =>
        (x i).conj * (A i j * y j)) := by
    apply total_congr
    intro j _
    rw [inner_eq]
    rw [Gauss.mul_comm _ (y j), ← total_mul]
    apply total_congr
    intro i _
    unfold column
    ext <;> simp <;> grind
  rw [e, total_comm]
  apply total_congr
  intro i _
  rw [act_eq, ← total_mul]

private theorem form_right_basis (A : Matrix n) (v : Col n) (k : Fin n) :
    form A v (basis k) = inner v (column A k) := by
  rw [form_eq, show act A (basis k) = column A k by
    funext i; exact act_basis A k i]

private theorem form_left_basis {A : Matrix n} (h : Herm A) (v : Col n) (k : Fin n) :
    form A (basis k) v = inner (column A k) v := by
  unfold form
  rw [inner_eq]
  apply total_congr
  intro j _
  rw [basis_inner]
  rw [show (column A j) k = ((column A k) j).conj from h j k]

private theorem form_diff (A : Matrix n) (x y : Col n) (a : Gauss) :
    form A (diff x y a) (diff x y a) =
      form A x x - a * form A x y - a.conj * form A y x + (a.conj * a) * form A y y := by
  unfold form
  rw [← total_lin]
  apply total_congr
  intro j _
  rw [left]
  simp only [diff]
  ext <;> simp <;> grind

private theorem diag_real {A : Matrix n} (h : Herm A) (k : Fin n) :
    A k k = real (A k k).re := by
  have e := congrArg Gauss.im (h k k)
  simp [Gauss.conj] at e
  ext <;> simp <;> grind

private theorem quad_basis_eq (A : Matrix n) (k : Fin n) :
    quad A (basis k) = (A k k).re := by
  unfold quad
  rw [basis_inner, act_basis]

private theorem quad_shift {A : Matrix n} (h : Herm A) (k : Fin n)
    (v : Col n) (c : Gauss) :
    quad A (diff v (basis k) c) =
      quad A v - 2 * (c.conj * inner (column A k) v).re +
        normSq c * (A k k).re := by
  unfold quad
  rw [← form_eq, form_diff, form_eq A v v,
    form_right_basis, form_left_basis h, form_right_basis, basis_inner]
  rw [symm v (column A k), diag_real h k]
  simp [normSq, Gauss.conj, column]
  grind

/-- A zero diagonal of a positive matrix forces the corresponding column to
vanish. Uses a rational test vector, not a square root or spectral theorem. -/
private theorem zero_column {A : Matrix n} (h : PSD A) (k : Fin n)
    (hz : (A k k).re = 0) : ∀ i, A i k = 0 := by
  intro i
  let z := inner (column A k) (basis i)
  apply Classical.byContradiction
  intro hn
  have hzn : z ≠ 0 := by
    intro e
    unfold z at e
    rw [inner_basis] at e
    have e' := congrArg Gauss.conj e
    apply hn
    simp [column, Gauss.conj] at e'
    ext <;> simp [e']
  have hp : 0 < normSq z := by
    have h0 := Universe.LocalRecovery.normSq_nonneg z
    apply Classical.byContradiction
    intro hn'
    have hz' : normSq z = 0 := by grind
    exact hzn (Universe.LocalRecovery.normSq_eq_zero hz')
  let t := (quad A (basis i) + 1) / normSq z
  have ht : t * normSq z = quad A (basis i) + 1 := by
    unfold t
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have q := h.2 (diff (basis i) (basis k) (real t * z))
  rw [quad_shift h.1, hz] at q
  have e : ((real t * z).conj * z).re = t * normSq z := by
    simp [normSq, Gauss.conj]; grind
  change 0 ≤ quad A (basis i) - 2 * ((real t * z).conj * z).re + _ * 0 at q
  rw [e, ht] at q
  have := h.2 (basis i)
  grind

/-- Removing the rank-one term of a strictly positive pivot preserves PSD. -/
private theorem schur_psd {A : Matrix n} (h : PSD A) (k : Fin n)
    (hp : 0 < (A k k).re) :
    PSD (add A (smul (-(A k k).re⁻¹) (proj (column A k)))) := by
  refine ⟨herm_add h.1 (herm_smul _ (herm_proj _)), ?_⟩
  intro v
  let d := (A k k).re
  let z := inner (column A k) v
  have hd : d * d⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have q := h.2 (diff v (basis k) (real d⁻¹ * z))
  rw [quad_shift h.1] at q
  change 0 ≤ quad A v - 2 * ((real d⁻¹ * z).conj * z).re +
    normSq (real d⁻¹ * z) * d at q
  have e : ((real d⁻¹ * z).conj * z).re = d⁻¹ * normSq z := by
    simp [normSq, Gauss.conj]; grind
  have e' : normSq (real d⁻¹ * z) = d⁻¹ * d⁻¹ * normSq z := by
    simp [normSq]; grind
  rw [e, e'] at q
  rw [quad_add, quad_smul, quad_proj]
  change 0 ≤ quad A v + (-d⁻¹) * normSq z
  have cancel : d⁻¹ * d⁻¹ * normSq z * d = d⁻¹ * normSq z := by
    calc _ = (d * d⁻¹) * (d⁻¹ * normSq z) := by grind
      _ = _ := by rw [hd]; grind
  rw [cancel] at q
  grind


private theorem schur_zero_col {A : Matrix n} (h : Herm A) (k : Fin n)
    (hp : 0 < (A k k).re) (i : Fin n) :
    add A (smul (-(A k k).re⁻¹) (proj (column A k))) i k = 0 := by
  have hd := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  show A i k + real (-(A k k).re⁻¹) * (A i k * (A k k).conj) = 0
  have dreal := diag_real h k
  have him : (A k k).im = 0 := by
    have := congrArg Gauss.im dreal
    simpa using this
  ext <;> simp [Gauss.conj, him] <;> grind

private theorem sum_zero_fun {α : Type} (s : List α) : sum s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [sum_cons, ih]; grind

private theorem tr_zero_right (rho : Matrix n) : tr rho zero = 0 := by
  unfold tr
  rw [← sum_zero_fun (List.finRange n)]
  apply sum_congr
  intro k _
  rw [← sum_zero_fun (List.finRange n)]
  apply sum_congr
  intro l _
  simp [zero] <;> grind

/-- Trace positivity by elimination on active columns. The Schur residual
has one fewer active column and remains positive. All arithmetic is rational. -/
private theorem tr_nonneg_support {rho : Matrix n} (hr : PSD rho)
    (s : List (Fin n)) (A : Matrix n) (ha : PSD A)
    (hs : ∀ j, j ∉ s → ∀ i, A i j = 0) : 0 ≤ tr rho A := by
  induction s generalizing A with
  | nil =>
    have e : A = zero := by
      funext i j
      exact hs j (by simp) i
    rw [e, tr_zero_right]
    decide
  | cons k s ih =>
    have d0 : 0 ≤ (A k k).re := by
      have e := ha.2 (basis k)
      rw [quad_basis_eq] at e
      exact e
    by_cases hz : (A k k).re = 0
    · apply ih A ha
      intro j hj i
      by_cases e : j = k
      · subst j
        exact zero_column ha k hz i
      · apply hs j _ i
        simp [e, hj]
    · have hp : 0 < (A k k).re := by grind
      let d := (A k k).re
      let B := add A (smul (-d⁻¹) (proj (column A k)))
      have hb : PSD B := schur_psd ha k hp
      have hB := ih B hb (by
        intro j hj i
        by_cases e : j = k
        · subst j
          exact schur_zero_col ha.1 k hp i
        · have hz' : ∀ i', A i' j = 0 :=
            hs j (by simp [e, hj])
          have hc : A j k = 0 := by
            rw [ha.1 k j, hz' k]
            decide
          show A i j + real (-d⁻¹) * (A i k * (A j k).conj) = 0
          rw [hz' i, hc]
          ext <;> simp [Gauss.conj] <;> grind)
      unfold B at hB
      rw [tr_add, tr_smul, tr_proj] at hB
      have hpos := hr.2 (column A k)
      have hd : 0 ≤ d⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hp)
      have hm := Rat.mul_nonneg hd hpos
      grind

/-- The trace of the product of two rational PSD matrices is nonnegative. -/
theorem psd_trace_nonneg {rho A : Matrix n} (hr : PSD rho) (ha : PSD A) :
    0 ≤ tr rho A :=
  tr_nonneg_support hr (List.finRange n) A ha (by simp)

/-- The general-dimensional converse: a Hermitian rational matrix gives a
nonnegative response on all effects iff its quadratic form is positive. -/
theorem psd_response_iff {rho : Matrix n} (h : Herm rho) :
    (∀ E, Valid E → 0 ≤ tr rho E) ↔ PSD rho := by
  constructor
  · intro hn
    exact ⟨h, psd_of_nonneg hn⟩
  · intro hr E hE
    exact psd_trace_nonneg hr ⟨hE.1, fun v => (hE.2 v).1⟩

/-- State criterion for an additive response: positive quadratic form and
trace one are necessary and sufficient for nonnegative normalized values. -/
theorem normalized_state_iff {f : Matrix n → Rat} (hf : Additive f) :
    ((∀ E, Valid E → 0 ≤ f E) ∧ f one = 1) ↔
      (PSD (density f) ∧ tr (density f) one = 1) := by
  constructor
  · intro ⟨pos, norm⟩
    exact ⟨⟨herm_density f, density_psd hf pos⟩,
      (born hf one one_valid).symm.trans norm⟩
  · intro ⟨pos, norm⟩
    refine ⟨?_, (born hf one one_valid).trans norm⟩
    intro E hE
    rw [born hf E hE]
    exact psd_trace_nonneg pos ⟨hE.1, fun v => (hE.2 v).1⟩


/-- The state criterion yields genuine probability values, not just
nonnegative unbounded functionals. -/
theorem state_probability_bounds {rho E : Matrix n} (hr : PSD rho)
    (ht : tr rho one = 1) (hE : Valid E) :
    0 ≤ tr rho E ∧ tr rho E ≤ 1 := by
  refine ⟨psd_trace_nonneg hr ⟨hE.1, fun v => (hE.2 v).1⟩, ?_⟩
  let B : Matrix n := add one (smul (-1) E)
  have hb : PSD B := by
    refine ⟨herm_add herm_one (herm_smul _ hE.1), ?_⟩
    intro v
    unfold B
    rw [quad_add, quad_smul]
    have q : quad (one : Matrix n) v = norm v := by
      unfold quad norm
      rw [act_one]
    rw [q]
    have := (hE.2 v).2
    grind
  have p := psd_trace_nonneg hr hb
  unfold B at p
  rw [tr_add, tr_smul, ht] at p
  grind

end Universe.EffectsState
