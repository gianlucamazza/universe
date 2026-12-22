/-
Minimal calibration of normalized rational states. With the trace known,
`n² - 1` grid calibrations determine an additive response
(`Universe.EffectsState.normalized_unique_cal`). Here the lower bounds:
each of those `n² - 1` grid entries is needed even among genuine states
(`grid_lower_bound`), and no family of fewer than `n² - 1` rational
matrices separates all normalized states (`family_lower_bound`). The second
bound is a dimension count, proved by elimination on a finite list of
unknowns, without Mathlib.
-/
import Universe.PsdDecision
import Universe.ShapleyReaders
import Universe.BlockEffects
namespace Universe.StateMinimality
open Universe.EffectsDimension Universe.EffectsState
open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.VisibilityBounds (Matrix act)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_nonneg sum_le)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)
open Universe.FiniteIdentifiability (sum_const)
open Universe.ShapleyReaders (sum_swap sum_zero)
open Universe.BlockEffects (sum_map)
open Universe.PsdDecision (quad_one)
variable {n : Nat}

/-! The trace form is symmetric, so it is linear in the state as well. -/

theorem tr_comm (A B : Matrix n) : tr A B = tr B A := by
  unfold tr
  rw [sum_swap]
  apply sum_congr
  intro k _
  apply sum_congr
  intro l _
  rw [Gauss.mul_comm]

/-- `c I + e D`: a perturbation of a multiple of the identity. -/
def mix (c e : Rat) (D : Matrix n) : Matrix n := add (smul c one) (smul e D)

theorem herm_mix (c e : Rat) {D : Matrix n} (h : Herm D) : Herm (mix c e D) :=
  herm_add (herm_smul _ herm_one) (herm_smul _ h)

theorem quad_mix (c e : Rat) (D : Matrix n) (v : Col n) :
    quad (mix c e D) v = c * norm v + e * quad D v := by
  unfold mix
  rw [quad_add, quad_smul, quad_smul, quad_one]

theorem tr_mix (c e : Rat) (D E : Matrix n) :
    tr (mix c e D) E = c * tr one E + e * tr D E := by
  unfold mix
  rw [tr_comm, tr_add, tr_smul, tr_smul, tr_comm E one, tr_comm E D]

theorem tr_one_one : tr (one : Matrix n) one = n := by
  rw [tr_one]
  have e : sum (List.finRange n) (fun k => ((one : Matrix n) k k).re) =
      sum (List.finRange n) (fun _ => (1 : Rat)) := by
    apply sum_congr
    intro k _
    simp [one]
  rw [e, sum_const, List.length_finRange, Rat.mul_one]

/-- A Hermitian direction whose form is bounded below can be added to a
multiple of the identity with a small rational coefficient. -/
theorem mix_psd {D : Matrix n} (h : Herm D) {c e W : Rat}
    (hW : ∀ v, -(W * norm v) ≤ quad D v) (he : 0 ≤ e) (hc : e * W ≤ c) :
    PSD (mix c e D) := by
  refine ⟨herm_mix c e h, fun v => ?_⟩
  rw [quad_mix]
  have a := Rat.mul_nonneg he (show 0 ≤ quad D v + W * norm v by
    have := hW v
    grind)
  have b := Rat.mul_nonneg (show 0 ≤ c - e * W by grind) (norm_nonneg v)
  grind

/-! A lower bound on the form from a bound on the entries. -/

theorem norm_eq (v : Col n) :
    norm v = sum (List.finRange n) fun i => normSq (v i) := by
  unfold norm
  rw [inner_eq, re_total]
  apply sum_congr
  intro i _
  simp [normSq, Gauss.conj]
  grind

theorem quad_eq (D : Matrix n) (v : Col n) :
    quad D v = sum (List.finRange n) fun i => sum (List.finRange n) fun j =>
      ((v i).conj * (D i j * v j)).re := by
  unfold quad
  rw [inner_eq, re_total]
  apply sum_congr
  intro i _
  rw [act_eq, ← total_mul, re_total]

private theorem cross (a w : Gauss) :
    -(1 / 2) * normSq a + -(1 / 2) * normSq w ≤ (a.conj * w).re := by
  have h := normSq_nonneg (a + w)
  simp [normSq, Gauss.conj] at h ⊢
  grind

private theorem double_sum {α : Type} (s : List α) (N : α → Rat) (c d : Rat) :
    sum s (fun i => sum s fun j => c * N i + d * N j) =
      (c + d) * (s.length * sum s N) := by
  have inner : ∀ i, sum s (fun j => c * N i + d * N j) =
      s.length * (c * N i) + d * sum s N := by
    intro i
    rw [sum_add, sum_const, sum_mul]
  rw [sum_congr _ _ _ fun i _ => inner i, sum_add, sum_const, sum_mul, sum_mul]
  grind

/-- If every entry has squared modulus at most `B`, the form is at least
`-(1 + B) n / 2` times the squared norm. -/
theorem entry_bound {D : Matrix n} {B : Rat} (hB : ∀ i j, normSq (D i j) ≤ B)
    (v : Col n) : -((1 + B) / 2 * n * norm v) ≤ quad D v := by
  rw [quad_eq, norm_eq]
  have step : sum (List.finRange n) (fun i => sum (List.finRange n) fun j =>
      -(1 / 2) * normSq (v i) + -(B / 2) * normSq (v j)) ≤
      sum (List.finRange n) fun i => sum (List.finRange n) fun j =>
        ((v i).conj * (D i j * v j)).re := by
    apply sum_le
    intro i _
    apply sum_le
    intro j _
    have c := cross (v i) (D i j * v j)
    rw [normSq_mul] at c
    have m := Rat.mul_nonneg (show 0 ≤ B - normSq (D i j) by
      have := hB i j
      grind) (normSq_nonneg (v j))
    grind
  rw [double_sum, List.length_finRange] at step
  grind

/-! States from calibration grids near the uniform one. -/

/-- The Hermitian matrix whose grid calibrations are `c`. -/
def grid (c : Fin n → Fin n → Rat) : Matrix n :=
  EffectsDimension.build (fun k => c k k) c fun k l => c l k

theorem herm_grid (c : Fin n → Fin n → Rat) : Herm (grid c) := herm_build _ _ _

theorem tr_grid (c : Fin n → Fin n → Rat) (k l : Fin n) :
    tr (grid c) (cal k l) = c k l := by
  obtain ⟨hp, hx, hy⟩ := tr_build (fun k => c k k) c (fun k l => c l k)
  unfold cal
  by_cases h : k = l
  · subst h
    simp only [ite_true]
    exact hp k
  · by_cases lt : k < l
    · simp only [h, lt, ite_false, ite_true]
      exact hx k l lt
    · simp only [h, lt, ite_false]
      exact hy l k (by omega)

/-- Every grid calibration has value one on the identity. -/
theorem tr_one_cal (k l : Fin n) : tr (one : Matrix n) (cal k l) = 1 := by
  unfold cal
  by_cases h : k = l
  · subst h
    simp only [ite_true]
    rw [tr_P]
    simp [one]
  · have h' : ¬l = k := fun e => h e.symm
    by_cases lt : k < l
    · simp only [h, lt, ite_false, ite_true]
      rw [tr_X]
      simp [one, h, h']
      grind
    · simp only [h, lt, ite_false]
      rw [tr_Y]
      simp [one, h, h']
      grind

private theorem sq_le {t b : Rat} (h1 : -b ≤ t) (h2 : t ≤ b) : t * t ≤ b * b := by
  have := Rat.mul_nonneg (show 0 ≤ b - t by grind) (show 0 ≤ b + t by grind)
  grind

theorem grid_bound {d : Fin n → Fin n → Rat} (hd : ∀ i j, -1 ≤ d i j ∧ d i j ≤ 1)
    (i j : Fin n) : normSq (grid d i j) ≤ 8 := by
  have h1 := hd i j
  have h2 := hd j i
  have h3 := hd i i
  have h4 := hd j j
  unfold grid EffectsDimension.build
  by_cases h : i = j
  · subst h
    have := sq_le h3.1 h3.2
    simp [normSq]
    grind
  · by_cases lt : i < j
    · simp only [h, lt, ite_false, ite_true, normSq]
      have a := sq_le (t := d i j - (d i i + d j j) / 2) (b := 2) (by grind) (by grind)
      have b := sq_le (t := (d i i + d j j) / 2 - d j i) (b := 2) (by grind) (by grind)
      grind
    · simp only [h, lt, ite_false, normSq]
      have a := sq_le (t := d j i - (d i i + d j j) / 2) (b := 2) (by grind) (by grind)
      have b := sq_le (t := d i j - (d i i + d j j) / 2) (b := 2) (by grind) (by grind)
      grind

/-- The state at the uniform grid moved by `d / (5 n²)`. -/
def box (d : Fin n → Fin n → Rat) : Matrix n :=
  mix (n : Rat)⁻¹ ((n : Rat)⁻¹ * (n : Rat)⁻¹ / 5) (grid d)

/-- A box of states around `I / n`: every grid displacement with entries
in `[-1, 1]` and traceless diagonal, scaled by `1 / (5 n²)`, is a positive
matrix of trace one with exactly the displaced calibrations. -/
theorem box_state (hn : 0 < n) {d : Fin n → Fin n → Rat}
    (hd : ∀ i j, -1 ≤ d i j ∧ d i j ≤ 1)
    (ht : sum (List.finRange n) (fun k => d k k) = 0) :
    PSD (box d) ∧ tr (box d) one = 1 ∧
      ∀ k l, tr (box d) (cal k l) =
        (n : Rat)⁻¹ + (n : Rat)⁻¹ * (n : Rat)⁻¹ / 5 * d k l := by
  have n0 : (0 : Rat) < n := Rat.natCast_pos.mpr hn
  have t0 : 0 < (n : Rat)⁻¹ := Rat.inv_pos.mpr n0
  have tn : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt n0)
  have tt := Rat.mul_pos t0 t0
  have e : (n : Rat)⁻¹ * (n : Rat)⁻¹ * n = (n : Rat)⁻¹ := by
    rw [Rat.mul_assoc, Rat.mul_comm _ (n : Rat), tn, Rat.mul_one]
  refine ⟨?_, ?_, fun k l => ?_⟩
  · exact mix_psd (herm_grid d) (W := (1 + 8) / 2 * n)
      (fun v => entry_bound (grid_bound hd) v) (by grind) (by grind)
  · unfold box
    rw [tr_mix, tr_one_one, tr_one]
    have z : sum (List.finRange n) (fun k => (grid d k k).re) = 0 := by
      rw [← ht]
      apply sum_congr
      intro k _
      simp [grid, EffectsDimension.build]
    rw [z]
    grind
  · unfold box
    rw [tr_mix, tr_one_cal, tr_grid]
    grind

/-- The executable state test accepts every matrix in the box. -/
theorem box_state_decided (hn : 0 < n) {d : Fin n → Fin n → Rat}
    (hd : ∀ i j, -1 ≤ d i j ∧ d i j ≤ 1)
    (ht : sum (List.finRange n) (fun k => d k k) = 0) :
    PsdDecision.state (box d) = true := by
  obtain ⟨p, t, _⟩ := box_state hn hd ht
  exact (PsdDecision.state_iff _).mpr ⟨p, t⟩

/-! Necessity of each retained grid calibration. -/

/-- Grid displacement that raises position `(k, l)` and, for a diagonal
position, lowers the omitted diagonal `(a, a)` to keep the trace. -/
def bump (a k l : Fin n) : Fin n → Fin n → Rat := fun i j =>
  (if i = k ∧ j = l then 1 else 0) - (if k = l ∧ i = a ∧ j = a then 1 else 0)

private theorem sum_pick (k : Fin n) :
    sum (List.finRange n) (fun i => if i = k then (1 : Rat) else 0) = 1 := by
  have h := total_indicator (List.finRange n) (List.nodup_finRange n) k
    (fun _ => (1 : Gauss))
  simp only [List.mem_finRange, ite_true] at h
  have r := congrArg Gauss.re h
  rw [re_total] at r
  have e : sum (List.finRange n) (fun i => if i = k then (1 : Rat) else 0) =
      sum (List.finRange n) (fun i => (if i = k then (1 : Gauss) else 0).re) :=
    sum_congr _ _ _ fun i _ => by split <;> rfl
  rw [e, r]
  rfl

theorem bump_bound (a k l i j : Fin n) :
    -1 ≤ bump a k l i j ∧ bump a k l i j ≤ 1 := by
  unfold bump
  split <;> split <;> constructor <;> decide +kernel

theorem bump_trace (a k l : Fin n) :
    sum (List.finRange n) (fun i => bump a k l i i) = 0 := by
  by_cases h : k = l
  · subst h
    have e : sum (List.finRange n) (fun i => bump a k k i i) =
        sum (List.finRange n) (fun i =>
          (if i = k then (1 : Rat) else 0) + -1 * (if i = a then 1 else 0)) := by
      apply sum_congr
      intro i _
      simp [bump]
      grind
    rw [e, sum_add, sum_mul, sum_pick, sum_pick]
    decide +kernel
  · rw [← sum_zero (List.finRange n)]
    apply sum_congr
    intro i _
    have : ¬(i = k ∧ i = l) := fun ⟨e1, e2⟩ => h (e1.symm.trans e2)
    simp [bump, this, h]
    grind

/-- Lower bound in the grid, for genuine states. Omit the diagonal `(a, a)`.
For every other position `(k, l)` there are two positive matrices of trace
one whose calibrations agree at all remaining positions and differ at
`(k, l)`. -/
theorem grid_lower_bound (a k l : Fin n) (h : k ≠ a ∨ l ≠ a) :
    ∃ rho sigma : Matrix n, PSD rho ∧ tr rho one = 1 ∧ PSD sigma ∧ tr sigma one = 1 ∧
      (∀ i j, i ≠ a ∨ j ≠ a → i ≠ k ∨ j ≠ l →
        tr rho (cal i j) = tr sigma (cal i j)) ∧
      tr rho (cal k l) ≠ tr sigma (cal k l) := by
  have hn : 0 < n := Fin.pos a
  have n0 : (0 : Rat) < n := Rat.natCast_pos.mpr hn
  have t0 : 0 < (n : Rat)⁻¹ := Rat.inv_pos.mpr n0
  have tt := Rat.mul_pos t0 t0
  obtain ⟨p0, n0', c0⟩ := box_state hn (d := fun _ _ => 0)
    (fun _ _ => by constructor <;> decide +kernel) (sum_zero _)
  obtain ⟨p1, n1, c1⟩ := box_state hn (bump_bound a k l) (bump_trace a k l)
  refine ⟨_, _, p0, n0', p1, n1, fun i j ha hk => ?_, ?_⟩
  · rw [c0, c1]
    have z : bump a k l i j = 0 := by
      have h1 : ¬(i = k ∧ j = l) := by grind
      have h2 : ¬(k = l ∧ i = a ∧ j = a) := by grind
      simp [bump, h1, h2]
      grind
    rw [z]
  · rw [c0, c1]
    have z : bump a k l k l = 1 := by
      have h2 : ¬(k = l ∧ k = a ∧ l = a) := by grind
      simp [bump, h2]
      grind
    rw [z]
    grind

/-- In dimension one the grid has the single entry that normalization
already fixes: there is no other position, so the bound is vacuous. -/
theorem dimension_one (a k l : Fin 1) : ¬(k ≠ a ∨ l ≠ a) := by
  omega

/-- In dimension one normalization alone fixes an additive response. -/
theorem dimension_one_unique {f g : Matrix 1 → Rat} (hf : Additive f)
    (hg : Additive g) (hn : f one = g one) (E : Matrix 1) (hE : Valid E) :
    f E = g E :=
  normalized_unique_cal hf hg 0 hn (fun k l h => absurd h (dimension_one 0 k l)) E hE

/-- Exactly `n² - 1` in the grid: with the trace known the positions other
than `(a, a)` determine every additive response, and none of them can be
dropped, even when the responses are restricted to states. -/
theorem grid_exact (a : Fin n) :
    (∀ f g : Matrix n → Rat, Additive f → Additive g → f one = g one →
      (∀ k l, k ≠ a ∨ l ≠ a → f (cal k l) = g (cal k l)) →
      ∀ E, Valid E → f E = g E) ∧
    (∀ k l, k ≠ a ∨ l ≠ a →
      ∃ rho sigma : Matrix n, PSD rho ∧ tr rho one = 1 ∧ PSD sigma ∧
        tr sigma one = 1 ∧
        (∀ i j, i ≠ a ∨ j ≠ a → i ≠ k ∨ j ≠ l →
          tr rho (cal i j) = tr sigma (cal i j)) ∧
        tr rho (cal k l) ≠ tr sigma (cal k l)) :=
  ⟨fun _ _ hf hg hn hc E hE => normalized_unique_cal hf hg a hn hc E hE,
    fun k l h => grid_lower_bound a k l h⟩

/-! Dimension count: fewer equations than unknowns leave a nonzero solution. -/

private theorem sum_lin {α : Type} (s : List α) (L M y : α → Rat) (c : Rat) :
    sum s (fun j => (L j - c * M j) * y j) =
      sum s (fun j => L j * y j) - c * sum s (fun j => M j * y j) := by
  have e : sum s (fun j => (L j - c * M j) * y j) =
      sum s (fun j => L j * y j + -c * (M j * y j)) := by
    apply sum_congr
    intro j _
    grind
  rw [e, sum_add, sum_mul]
  grind

/-- A homogeneous rational system with fewer equations than unknowns has a
nonzero solution. The unknowns are indexed by a list without repetitions,
the equations are coefficient functions. Proof by elimination of the first
unknown, no determinants. -/
theorem kernel {ι : Type} [DecidableEq ι] : ∀ idx : List ι, idx.Nodup →
    ∀ Ls : List (ι → Rat), Ls.length < idx.length →
    ∃ x : ι → Rat, (∃ j, j ∈ idx ∧ x j ≠ 0) ∧
      ∀ L, L ∈ Ls → sum idx (fun j => L j * x j) = 0 := by
  intro idx
  induction idx with
  | nil =>
    intro _ Ls h
    simp at h
  | cons j0 rest ih =>
    intro nd Ls hlen
    have hj0 : j0 ∉ rest := (List.nodup_cons.mp nd).1
    have ndr : rest.Nodup := (List.nodup_cons.mp nd).2
    have ne : ∀ j, j ∈ rest → j ≠ j0 := fun j hj e => hj0 (e ▸ hj)
    by_cases all : ∀ L, L ∈ Ls → L j0 = 0
    · refine ⟨fun j => if j = j0 then 1 else 0, ⟨j0, List.mem_cons_self .., by simp⟩,
        fun L hL => ?_⟩
      have e : sum rest (fun j => L j * (if j = j0 then 1 else 0)) =
          sum rest (fun _ => (0 : Rat)) := by
        apply sum_congr
        intro j hj
        simp [ne j hj]
      show L j0 * (if j0 = j0 then 1 else 0) +
        sum rest (fun j => L j * (if j = j0 then 1 else 0)) = 0
      rw [e, sum_zero, all L hL]
      grind
    · have ex : ∃ M, M ∈ Ls ∧ M j0 ≠ 0 := by
        apply Classical.byContradiction
        intro no
        apply all
        intro L hL
        apply Classical.byContradiction
        intro hne
        exact no ⟨L, hL, hne⟩
      obtain ⟨M, hM, hM0⟩ := ex
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hM
      have hinv : M j0 * (M j0)⁻¹ = 1 := Rat.mul_inv_cancel _ hM0
      let red : (ι → Rat) → ι → Rat := fun L j => L j - L j0 * (M j0)⁻¹ * M j
      have hl : ((s ++ t).map red).length < rest.length := by
        simp only [List.length_map, List.length_append, List.length_cons] at hlen ⊢
        omega
      obtain ⟨y, ⟨j1, hj1, hy1⟩, hy⟩ := ih ndr ((s ++ t).map red) hl
      let z : Rat := -(sum rest fun j => M j * y j) * (M j0)⁻¹
      have split : ∀ L : ι → Rat,
          sum (j0 :: rest) (fun j => L j * (if j = j0 then z else y j)) =
            L j0 * z + sum rest (fun j => L j * y j) := by
        intro L
        rw [sum_cons]
        have e : sum rest (fun j => L j * (if j = j0 then z else y j)) =
            sum rest (fun j => L j * y j) := by
          apply sum_congr
          intro j hj
          simp [ne j hj]
        rw [e]
        simp
      have hMz : M j0 * z + sum rest (fun j => M j * y j) = 0 := by
        show M j0 * (-(sum rest fun j => M j * y j) * (M j0)⁻¹) + _ = 0
        grind
      have other : ∀ L, L ∈ s ++ t →
          L j0 * z + sum rest (fun j => L j * y j) = 0 := by
        intro L hL
        have r := hy (red L) (List.mem_map.mpr ⟨L, hL, rfl⟩)
        show L j0 * (-(sum rest fun j => M j * y j) * (M j0)⁻¹) + _ = 0
        rw [sum_lin] at r
        grind
      refine ⟨fun j => if j = j0 then z else y j,
        ⟨j1, List.mem_cons_of_mem _ hj1, by simp [ne j1 hj1, hy1]⟩, fun L hL => ?_⟩
      rw [split]
      rcases List.mem_append.mp hL with h | h
      · exact other L (List.mem_append.mpr (.inl h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact hMz
        · exact other L (List.mem_append.mpr (.inr h))

/-! The grid as a list of `n²` positions. -/

/-- All positions of the `n × n` grid. -/
def cells (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun k => (List.finRange n).map fun l => (k, l)

theorem mem_cells (p : Fin n × Fin n) : p ∈ cells n := by
  unfold cells
  rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private theorem length_rows (s : List (Fin n)) :
    (s.flatMap fun k => (List.finRange n).map fun l => (k, l)).length =
      s.length * n := by
  induction s with
  | nil => simp
  | cons k s ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map,
      List.length_finRange, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem length_cells : (cells n).length = n * n := by
  unfold cells
  rw [length_rows, List.length_finRange]

private theorem nodup_rows (s : List (Fin n)) (h : s.Nodup) :
    (s.flatMap fun k => (List.finRange n).map fun l => (k, l)).Nodup := by
  induction s with
  | nil => simp
  | cons k s ih =>
    have hk := (List.nodup_cons.mp h).1
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih (List.nodup_cons.mp h).2, ?_⟩
    · exact List.Pairwise.map _ (fun _ _ hab e => hab (Prod.mk.inj e).2)
        (List.nodup_finRange n)
    · intro p hp q hq e
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k', hk', hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨l', _, rfl⟩ := List.mem_map.mp hq
      exact hk ((Prod.mk.inj e).1 ▸ hk')

theorem nodup_cells : (cells n).Nodup := nodup_rows _ (List.nodup_finRange n)

/-! Signed combinations of effects. -/

theorem tr_comb (rho : Matrix n) :
    ∀ l : List (Rat × Matrix n), tr rho (comb l) = value (tr rho) l
  | [] => tr_zero_right rho
  | q :: l => by
    show tr rho (add (smul q.1 q.2) (comb l)) = q.1 * tr rho q.2 + value (tr rho) l
    rw [tr_add, tr_smul, tr_comb rho l]

theorem herm_comb : ∀ l : List (Rat × Matrix n), (∀ q, q ∈ l → Herm q.2) →
    Herm (comb l)
  | [], _ => herm_zero
  | q :: l, h =>
    herm_add (herm_smul _ (h q (List.mem_cons_self ..)))
      (herm_comb l fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- A signed combination of effects has a form bounded below by a multiple
of the squared norm. -/
theorem comb_lower : ∀ l : List (Rat × Matrix n), (∀ q, q ∈ l → Valid q.2) →
    ∃ W : Rat, 0 ≤ W ∧ ∀ v, -(W * norm v) ≤ quad (comb l) v
  | [], _ => ⟨0, Rat.le_refl, fun v => by
      show -(0 * norm v) ≤ quad zero v
      rw [quad_zero]
      grind⟩
  | q :: l, h => by
    obtain ⟨W, w0, hW⟩ := comb_lower l fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hv := h q (List.mem_cons_self ..)
    by_cases s : 0 ≤ q.1
    · refine ⟨W, w0, fun v => ?_⟩
      show -(W * norm v) ≤ quad (add (smul q.1 q.2) (comb l)) v
      rw [quad_add, quad_smul]
      have := Rat.mul_nonneg s (hv.2 v).1
      have := hW v
      grind
    · refine ⟨W + -q.1, by grind, fun v => ?_⟩
      show -((W + -q.1) * norm v) ≤ quad (add (smul q.1 q.2) (comb l)) v
      rw [quad_add, quad_smul]
      have := Rat.mul_nonneg (show 0 ≤ -q.1 by grind)
        (show 0 ≤ norm v - quad q.2 v by
          have := (hv.2 v).2
          grind)
      have := hW v
      grind

private theorem sum_pos {α : Type} (s : List α) (f : α → Rat) (h : ∀ i, i ∈ s → 0 ≤ f i)
    (j : α) (hj : j ∈ s) (hp : 0 < f j) : 0 < sum s f := by
  induction s with
  | nil => simp at hj
  | cons i s ih =>
    rw [sum_cons]
    have hi := h i (List.mem_cons_self ..)
    have hs := sum_nonneg s f fun i hi => h i (List.mem_cons_of_mem _ hi)
    rcases List.mem_cons.mp hj with rfl | hj'
    · grind
    · have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) hj'
      grind

private theorem sq_pos {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with p | p
  · have q : 0 < x := by grind
    exact Rat.mul_pos q q
  · have q : 0 < -x := by grind
    have := Rat.mul_pos q q
    grind

/-! Minimality over arbitrary families. -/

/-- No family of fewer than `n² - 1` rational matrices separates the
normalized states: two positive matrices of trace one agree on every member
of the family and differ on some effect. The members need not be effects. -/
theorem family_lower_bound (Es : List (Matrix n)) (hlen : Es.length + 1 < n * n) :
    ∃ rho sigma : Matrix n, PSD rho ∧ tr rho one = 1 ∧ PSD sigma ∧ tr sigma one = 1 ∧
      (∀ E, E ∈ Es → tr rho E = tr sigma E) ∧
      ∃ F, Valid F ∧ tr rho F ≠ tr sigma F := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at hlen
    | succ m => omega
  let coef : Matrix n → Fin n × Fin n → Rat := fun E p => tr E (cal p.1 p.2)
  obtain ⟨x, ⟨p0, _, hx⟩, hk⟩ := kernel (cells n) nodup_cells
    (coef one :: Es.map coef) (by
      rw [List.length_cons, List.length_map, length_cells]
      exact hlen)
  let lst : List (Rat × Matrix n) := (cells n).map fun p => (x p, cal p.1 p.2)
  have lv : ∀ q, q ∈ lst → Valid q.2 := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact cal_valid _ _
  have trD : ∀ E, tr E (comb lst) = sum (cells n) (fun p => coef E p * x p) := by
    intro E
    rw [tr_comb]
    unfold value
    rw [sum_map]
    apply sum_congr
    intro p _
    exact Rat.mul_comm _ _
  have hD1 : tr one (comb lst) = 0 := by
    rw [trD]
    exact hk _ (List.mem_cons_self ..)
  have hDE : ∀ E, E ∈ Es → tr E (comb lst) = 0 := by
    intro E hE
    rw [trD]
    exact hk _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨E, hE, rfl⟩))
  have hH : Herm (comb lst) := herm_comb lst fun q hq => (lv q hq).1
  obtain ⟨W, w0, hW⟩ := comb_lower lst lv
  have hR : 0 < tr (grid fun k l => x (k, l)) (comb lst) := by
    rw [tr_comb]
    unfold value
    rw [sum_map]
    have e : sum (cells n) (fun p => x p * tr (grid fun k l => x (k, l)) (cal p.1 p.2)) =
        sum (cells n) (fun p => x p * x p) :=
      sum_congr _ _ _ fun p _ => by rw [tr_grid]
    rw [e]
    exact sum_pos _ _ (fun p _ => Universe.JointReaders.sq_nonneg _) p0 (mem_cells p0)
      (sq_pos hx)
  have hF : ∃ F, Valid F ∧ tr (comb lst) F ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have z : tr (comb lst) (comb (parts (grid fun k l => x (k, l)))) = 0 := by
      rw [tr_comb]
      unfold value
      rw [← sum_zero (parts (grid fun k l => x (k, l)))]
      apply sum_congr
      intro q hq
      have : tr (comb lst) q.2 = 0 := Classical.byContradiction fun ne =>
        no ⟨q.2, parts_valid _ q hq, ne⟩
      rw [this]
      grind
    rw [comb_parts (herm_grid _), tr_comm] at z
    grind
  obtain ⟨F, hFv, hFne⟩ := hF
  have n0 : (0 : Rat) < n := Rat.natCast_pos.mpr hn
  have t0 : 0 < (n : Rat)⁻¹ := Rat.inv_pos.mpr n0
  have tn : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt n0)
  have w1 : (0 : Rat) < W + 1 := by grind
  have u0 : 0 < (W + 1)⁻¹ := Rat.inv_pos.mpr w1
  have wu : (W + 1) * (W + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt w1)
  have tu := Rat.mul_pos t0 u0
  have hc : (n : Rat)⁻¹ * (W + 1)⁻¹ * W ≤ (n : Rat)⁻¹ := by
    have e : (n : Rat)⁻¹ * (W + 1)⁻¹ * W = (n : Rat)⁻¹ - (n : Rat)⁻¹ * (W + 1)⁻¹ := by
      grind
    grind
  refine ⟨mix (n : Rat)⁻¹ 0 (comb lst), mix (n : Rat)⁻¹ ((n : Rat)⁻¹ * (W + 1)⁻¹) (comb lst),
    mix_psd hH hW Rat.le_refl (by grind), ?_,
    mix_psd hH hW (Rat.le_of_lt tu) hc, ?_, fun E hE => ?_, F, hFv, ?_⟩
  · rw [tr_mix, tr_one_one]
    grind
  · rw [tr_mix, tr_one_one, tr_comm, hD1]
    grind
  · rw [tr_mix, tr_mix, tr_comm (comb lst) E, hDE E hE]
    grind
  · rw [tr_mix, tr_mix]
    intro e
    have z : (n : Rat)⁻¹ * (W + 1)⁻¹ * tr (comb lst) F = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with h | h
    · grind
    · exact hFne h

/-- Exactly `n² - 1` over arbitrary families. The grid without `(a, a)` is a
family of `n² - 1` effects that determines every matrix of trace one, and
no family of fewer matrices determines even the positive ones. -/
theorem minimal_count (a : Fin n) :
    (∃ Es : List (Matrix n), Es.length + 1 = n * n ∧ (∀ E, E ∈ Es → Valid E) ∧
      ∀ rho sigma : Matrix n, tr rho one = 1 → tr sigma one = 1 →
        (∀ E, E ∈ Es → tr rho E = tr sigma E) →
        ∀ F, Valid F → tr rho F = tr sigma F) ∧
    (∀ Es : List (Matrix n), Es.length + 1 < n * n →
      ∃ rho sigma : Matrix n, PSD rho ∧ tr rho one = 1 ∧ PSD sigma ∧
        tr sigma one = 1 ∧ (∀ E, E ∈ Es → tr rho E = tr sigma E) ∧
        ∃ F, Valid F ∧ tr rho F ≠ tr sigma F) := by
  refine ⟨⟨((cells n).erase (a, a)).map fun p => cal p.1 p.2, ?_, ?_, ?_⟩,
    family_lower_bound⟩
  · have hn : 0 < n * n := Nat.mul_pos (Fin.pos a) (Fin.pos a)
    rw [List.length_map, List.length_erase_of_mem (mem_cells _), length_cells]
    omega
  · intro E hE
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hE
    exact cal_valid _ _
  · intro rho sigma h1 h2 hc F hF
    refine normalized_unique_cal (tr_additive rho) (tr_additive sigma) a
      (h1.trans h2.symm) (fun k l h => hc _ (List.mem_map.mpr ⟨(k, l), ?_, rfl⟩)) F hF
    refine (List.mem_erase_of_ne ?_).mpr (mem_cells _)
    intro e
    have e' := Prod.mk.inj e
    rcases h with h | h
    · exact h e'.1
    · exact h e'.2

end Universe.StateMinimality
