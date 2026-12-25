/-
Executable decision of rational positive semidefiniteness.
`psd` is a computable Boolean function on `Matrix n`: a Hermiticity check
followed by Schur elimination on a list of active indices. A negative
pivot rejects, a zero pivot requires a zero column, a positive pivot
passes to the Schur residual. `psd_iff` proves that it decides
`Universe.EffectsState.PSD`, singular matrices and zero pivots included.
The principal-minor criterion is written out here for `n = 2` and `n = 3`;
every dimension is in `Universe.PrincipalMinors`.
-/
import Universe.EffectsState
namespace Universe.PsdDecision
open Universe.EffectsDimension Universe.EffectsState
open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.VisibilityBounds (Matrix act)
open Universe.LocalRecovery (normSq normSq_nonneg)
variable {n : Nat}

/-- The Schur residual on pivot `k`: `A - |A e_k><A e_k| / A k k`. -/
def schur (A : Matrix n) (k : Fin n) : Matrix n :=
  add A (smul (-(A k k).re⁻¹) (proj (column A k)))

/-- Boolean Hermiticity check. -/
def hermB (A : Matrix n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (A j i = (A i j).conj)

theorem hermB_iff (A : Matrix n) : hermB A = true ↔ Herm A := by
  simp [hermB, Herm]

/-- Boolean check that column `k` vanishes. -/
def zeroCol (A : Matrix n) (k : Fin n) : Bool :=
  (List.finRange n).all fun i => decide (A i k = 0)

theorem zeroCol_iff (A : Matrix n) (k : Fin n) :
    zeroCol A k = true ↔ ∀ i, A i k = 0 := by
  simp [zeroCol]

/-- Schur elimination on the active indices `s`. -/
def elim : List (Fin n) → Matrix n → Bool
  | [], _ => true
  | k :: s, A =>
    if (A k k).re < 0 then false
    else if (A k k).re = 0 then zeroCol A k && elim s A
    else elim s (schur A k)

theorem herm_schur {A : Matrix n} (h : Herm A) (k : Fin n) : Herm (schur A k) :=
  herm_add h (herm_smul _ (herm_proj _))

/-- Correctness of the elimination for a Hermitian matrix whose columns
outside the active list vanish. -/
theorem elim_iff (s : List (Fin n)) : ∀ A : Matrix n, Herm A →
    (∀ j, j ∉ s → ∀ i, A i j = 0) → (elim s A = true ↔ ∀ v, 0 ≤ quad A v) := by
  induction s with
  | nil =>
    intro A _ hs
    have e : A = zero := by
      funext i j
      exact hs j (by simp) i
    simp only [elim, true_iff]
    intro v
    rw [e, quad_zero]
    exact Rat.le_refl
  | cons k s ih =>
    intro A h hs
    have support : (∀ i, A i k = 0) → ∀ j, j ∉ s → ∀ i, A i j = 0 := by
      intro hc j hj i
      by_cases e : j = k
      · subst e
        exact hc i
      · exact hs j (by simp [e, hj]) i
    unfold elim
    by_cases hneg : (A k k).re < 0
    · simp only [hneg, ↓reduceIte]
      constructor
      · intro c
        cases c
      · intro p
        have q := p (basis k)
        rw [quad_basis_eq] at q
        grind
    · simp only [hneg, ↓reduceIte]
      by_cases hz : (A k k).re = 0
      · simp only [hz, ↓reduceIte]
        rw [Bool.and_eq_true, zeroCol_iff]
        constructor
        · intro ⟨hc, he⟩
          exact (ih A h (support hc)).mp he
        · intro p
          have hc := zero_column ⟨h, p⟩ k hz
          exact ⟨hc, (ih A h (support hc)).mpr p⟩
      · simp only [hz, ↓reduceIte]
        have hp : 0 < (A k k).re := by grind
        have sup : ∀ j, j ∉ s → ∀ i, schur A k i j = 0 := by
          intro j hj i
          by_cases e : j = k
          · subst e
            exact schur_zero_col h j hp i
          · have hz' : ∀ i', A i' j = 0 := hs j (by simp [e, hj])
            have hc : A j k = 0 := by
              rw [h k j, hz' k]
              decide
            show A i j + real (-(A k k).re⁻¹) * (A i k * (A j k).conj) = 0
            rw [hz' i, hc]
            ext <;> simp [Gauss.conj] <;> grind
        rw [ih (schur A k) (herm_schur h k) sup]
        constructor
        · intro q v
          have q' := q v
          unfold schur at q'
          rw [quad_add, quad_smul, quad_proj] at q'
          have nn := normSq_nonneg (inner (column A k) v)
          have hd := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp)) nn
          grind
        · intro p
          exact (schur_psd ⟨h, p⟩ k hp).2

/-- The executable decision: Hermitian, then elimination on every index. -/
def psd (A : Matrix n) : Bool := hermB A && elim (List.finRange n) A

/-- The executable elimination decides rational positive semidefiniteness. -/
theorem psd_iff (A : Matrix n) : psd A = true ↔ PSD A := by
  unfold psd PSD
  rw [Bool.and_eq_true, hermB_iff]
  constructor
  · intro ⟨h, e⟩
    exact ⟨h, (elim_iff _ A h (by simp)).mp e⟩
  · intro ⟨h, p⟩
    exact ⟨h, (elim_iff _ A h (by simp)).mpr p⟩

instance (A : Matrix n) : Decidable (PSD A) := decidable_of_iff _ (psd_iff A)

/-- `I - A`. -/
def compl (A : Matrix n) : Matrix n := add one (smul (-1) A)

theorem quad_one (v : Col n) : quad (one : Matrix n) v = norm v := by
  unfold quad norm
  rw [act_one]

/-- The executable effect test: `A` and `I - A` both pass the elimination. -/
def effect (A : Matrix n) : Bool := psd A && psd (compl A)

/-- The executable effect test decides `Universe.EffectsDimension.Valid`. -/
theorem effect_iff (A : Matrix n) : effect A = true ↔ Valid A := by
  unfold effect
  rw [Bool.and_eq_true, psd_iff, psd_iff]
  constructor
  · intro ⟨⟨h, p⟩, ⟨_, q⟩⟩
    refine ⟨h, fun v => ⟨p v, ?_⟩⟩
    have q' := q v
    unfold compl at q'
    rw [quad_add, quad_smul, quad_one] at q'
    grind
  · intro ⟨h, b⟩
    refine ⟨⟨h, fun v => (b v).1⟩, herm_add herm_one (herm_smul _ h), fun v => ?_⟩
    unfold compl
    rw [quad_add, quad_smul, quad_one]
    have := (b v).2
    grind

instance (A : Matrix n) : Decidable (Valid A) := decidable_of_iff _ (effect_iff A)

/-- The executable state test: elimination and trace one. -/
def state (rho : Matrix n) : Bool := psd rho && decide (tr rho one = 1)

theorem state_iff (rho : Matrix n) :
    state rho = true ↔ PSD rho ∧ tr rho one = 1 := by
  unfold state
  rw [Bool.and_eq_true, psd_iff, decide_eq_true_eq]

/-- An additive response is nonnegative and normalized exactly when the
executable state test accepts its reconstructed matrix. -/
theorem response_state_iff {f : Matrix n → Rat} (hf : Additive f) :
    ((∀ E, Valid E → 0 ≤ f E) ∧ f one = 1) ↔ state (density f) = true := by
  rw [state_iff]
  exact normalized_state_iff hf

/-! Principal minors for `n = 2` and `n = 3`. -/

theorem total2 (f : Fin 2 → Gauss) :
    total (List.finRange 2) f = f 0 + (f 1 + 0) := rfl

/-- Two entries as a column on `Fin 2`. -/
def vec2 (a b : Gauss) : Col 2 := fun i => if i = 0 then a else b

theorem quad_two {A : Matrix 2} (h : Herm A) (v : Col 2) :
    quad A v = EffectsQutrit.form (A 0 0).re (A 1 1).re (A 0 1).re (A 0 1).im
      (v 0).re (v 0).im (v 1).re (v 1).im := by
  have e := h 0 1
  unfold quad
  rw [inner_eq, total2]
  simp only [act_eq, total2]
  simp [EffectsQutrit.form, Gauss.conj, e]
  grind

/-- For `n = 2` positivity is the three principal minors. -/
theorem minors_two (A : Matrix 2) :
    PSD A ↔ Herm A ∧ 0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧
      normSq (A 0 1) ≤ (A 0 0).re * (A 1 1).re := by
  constructor
  · intro ⟨h, p⟩
    refine ⟨h, EffectsQutrit.form_minors fun x1 y1 x2 y2 => ?_⟩
    have q := p (vec2 ⟨x1, y1⟩ ⟨x2, y2⟩)
    rw [quad_two h] at q
    exact q
  · intro ⟨h, p0, q0, d⟩
    refine ⟨h, fun v => ?_⟩
    rw [quad_two h]
    exact EffectsQutrit.form_nonneg p0 q0 d _ _ _ _

/-- For `n = 2` the executable elimination accepts exactly the Hermitian
matrices with three nonnegative principal minors. -/
theorem psd_two (A : Matrix 2) :
    psd A = true ↔ Herm A ∧ 0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧
      normSq (A 0 1) ≤ (A 0 0).re * (A 1 1).re :=
  (psd_iff A).trans (minors_two A)

/-- For `n = 3` positivity is the seven principal minors of the qutrit. -/
theorem minors_three (a : EffectsQutrit.Herm) :
    PSD (embed a) ↔ EffectsQutrit.Pos a := by
  rw [← EffectsQutrit.psd_iff]
  constructor
  · intro h v
    have q := h.2 (lift v)
    rwa [quad_embed] at q
  · intro h
    refine ⟨herm_embed a, fun v => ?_⟩
    rw [lift_onto v, quad_embed]
    exact h _

/-- The same criterion for an arbitrary 3×3 matrix. -/
theorem minors_three_matrix (A : Matrix 3) :
    PSD A ↔ Herm A ∧ EffectsQutrit.Pos (coords A) := by
  constructor
  · intro p
    refine ⟨p.1, (minors_three _).mp ?_⟩
    rw [embed_coords p.1]
    exact p
  · intro ⟨h, p⟩
    rw [← embed_coords h]
    exact (minors_three _).mpr p

/-- For `n = 3` the executable elimination accepts exactly the seven
nonnegative principal minors. -/
theorem psd_three (a : EffectsQutrit.Herm) :
    psd (embed a) = true ↔ EffectsQutrit.Pos a :=
  (psd_iff _).trans (minors_three a)

/-- Agreement with `Universe.EffectsQutrit.state_iff`: the elimination
accepts `rho` exactly when its qutrit response is nonnegative on effects. -/
theorem psd_three_state (rho : EffectsQutrit.Herm) :
    psd (embed rho) = true ↔
      ∀ a, EffectsQutrit.Valid a → 0 ≤ EffectsQutrit.tr rho a :=
  (psd_three rho).trans (EffectsQutrit.state_iff rho).symm

/-! Evaluated cases: zero pivot, singular, indefinite, not Hermitian. -/

/-- `diag(0, 1)`: a zero pivot with a zero column is accepted. -/
example : psd (fun i j : Fin 2 => if i = 1 ∧ j = 1 then (1 : Gauss) else 0) = true := by
  decide +kernel

/-- `[[0, 1], [1, 0]]`: a zero pivot with a nonzero column is rejected. -/
example : psd (fun i j : Fin 2 => if i = j then (0 : Gauss) else 1) = false := by
  decide +kernel

/-- The all-ones 3×3 matrix is singular and accepted. -/
example : psd (fun _ _ : Fin 3 => (1 : Gauss)) = true := by
  decide +kernel

/-- `[[1, 2], [2, 1]]` has negative determinant and is rejected. -/
example : psd (fun i j : Fin 2 => if i = j then (1 : Gauss) else ⟨2, 0⟩) = false := by
  decide +kernel

/-- `[[1, i], [i, 1]]` is not Hermitian and is rejected. -/
example : psd (fun i j : Fin 2 => if i = j then (1 : Gauss) else Gauss.i) = false := by
  decide +kernel

end Universe.PsdDecision
