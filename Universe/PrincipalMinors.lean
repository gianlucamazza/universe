/-
The principal-minor criterion in every dimension.
`det` is the determinant by Laplace expansion along the first row, on a
list of row indices and a list of columns. It is linear in each column
(`det_lin`) and vanishes on two equal adjacent columns (`det_rep`), hence
on any two equal columns (`rep_far`), so it is unchanged when a multiple
of the first column is added to the others (`shear_all`). This gives the
Schur identity `minor_schur`: with a nonzero pivot, the principal minor
on `k :: s` is the pivot times the minor on `s` of the Schur residual.
`psd_iff_minors` follows by elimination: a rational Hermitian matrix is
positive semidefinite exactly when every principal minor is nonnegative.
The leading minors alone do not suffice (`leading_not_enough`).
-/
import Universe.PsdDecision
namespace Universe.PrincipalMinors
open Universe.EffectsDimension Universe.EffectsState Universe.PsdDecision
open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.VisibilityBounds (Matrix act)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_eq_zero)
variable {n : Nat} {ι : Type}

/-! The determinant by Laplace expansion. -/

/-- The alternating Laplace sum along row `r`: the entry of each column
at `r` times `D` on the remaining columns, with signs `+ - + ...`. -/
def lap (r : ι) : (List (ι → Gauss) → Gauss) → List (ι → Gauss) → Gauss
  | _, [] => 0
  | D, x :: post => x r * D post - lap r (fun l => D (x :: l)) post

/-- The determinant of the matrix with rows indexed by the first list and
with the second list as columns, expanded along the first row. It is zero
when the two lists have different lengths. -/
def det : List ι → List (ι → Gauss) → Gauss
  | [], [] => 1
  | [], _ :: _ => 0
  | r :: rs, cs => lap r (det rs) cs

theorem det_cons (r : ι) (rs : List ι) (cs : List (ι → Gauss)) :
    det (r :: rs) cs = lap r (det rs) cs := by
  simp only [det]

theorem lap_zero (r : ι) (cs : List (ι → Gauss)) : lap r (fun _ => 0) cs = 0 := by
  induction cs with
  | nil => rfl
  | cons x post ih =>
    simp only [lap, ih]
    ext <;> simp <;> grind

/-- The Laplace sum is linear in the function of the remaining columns. -/
theorem lap_lin (r : ι) (a : Gauss) (cs : List (ι → Gauss)) :
    ∀ D E : List (ι → Gauss) → Gauss,
      lap r (fun l => a * D l + E l) cs = a * lap r D cs + lap r E cs := by
  induction cs with
  | nil =>
    intro D E
    simp only [lap]
    ext <;> simp <;> grind
  | cons x post ih =>
    intro D E
    simp only [lap]
    rw [ih (fun l => D (x :: l)) (fun l => E (x :: l))]
    ext <;> simp <;> grind

/-- Linear in every column. -/
def Lin (D : List (ι → Gauss) → Gauss) : Prop :=
  ∀ pre x y a post, D (pre ++ (fun i => a * x i + y i) :: post) =
    a * D (pre ++ x :: post) + D (pre ++ y :: post)

/-- Zero on two equal adjacent columns. -/
def Rep (D : List (ι → Gauss) → Gauss) : Prop :=
  ∀ pre x post, D (pre ++ x :: x :: post) = 0

theorem lin_cons {D : List (ι → Gauss) → Gauss} (h : Lin D) (p : ι → Gauss) :
    Lin fun l => D (p :: l) :=
  fun pre x y a post => h (p :: pre) x y a post

theorem rep_cons {D : List (ι → Gauss) → Gauss} (h : Rep D) (p : ι → Gauss) :
    Rep fun l => D (p :: l) :=
  fun pre x post => h (p :: pre) x post

theorem lap_lin_col (r : ι) {D : List (ι → Gauss) → Gauss} (h : Lin D) :
    Lin (lap r D) := by
  intro pre
  induction pre generalizing D with
  | nil =>
    intro x y a post
    have e : (fun l => D ((fun i => a * x i + y i) :: l)) =
        fun l => a * D (x :: l) + D (y :: l) := funext fun l => h [] x y a l
    simp only [List.nil_append, lap]
    rw [e, lap_lin]
    ext <;> simp <;> grind
  | cons p pre ih =>
    intro x y a post
    simp only [List.cons_append, lap]
    rw [h pre x y a post, ih (lin_cons h p) x y a post]
    ext <;> simp <;> grind

theorem lap_rep (r : ι) {D : List (ι → Gauss) → Gauss} (h : Rep D) :
    Rep (lap r D) := by
  intro pre
  induction pre generalizing D with
  | nil =>
    intro x post
    have e : (fun l => D (x :: x :: l)) = fun _ => 0 := funext fun l => h [] x l
    simp only [List.nil_append, lap]
    rw [e, lap_zero]
    ext <;> simp <;> grind
  | cons p pre ih =>
    intro x post
    simp only [List.cons_append, lap]
    rw [h pre x post, ih (rep_cons h p) x post]
    ext <;> simp <;> grind

/-- The determinant is linear in every column. -/
theorem det_lin : ∀ rs : List ι, Lin (det rs)
  | [] => by
    intro pre x y a post
    cases pre <;> simp only [List.nil_append, List.cons_append, det] <;> ext <;> simp <;> grind
  | r :: rs => by
    intro pre x y a post
    rw [det_cons, det_cons, det_cons]
    exact lap_lin_col r (det_lin rs) pre x y a post

/-- The determinant vanishes on two equal adjacent columns. -/
theorem det_rep : ∀ rs : List ι, Rep (det rs)
  | [] => by
    intro pre x post
    cases pre <;> simp only [List.nil_append, List.cons_append, det]
  | r :: rs => by
    intro pre x post
    rw [det_cons]
    exact lap_rep r (det_rep rs) pre x post

/-- Exchanging two adjacent columns changes the sign. -/
theorem swap {D : List (ι → Gauss) → Gauss} (hl : Lin D) (hr : Rep D)
    (pre : List (ι → Gauss)) (x y : ι → Gauss) (post : List (ι → Gauss)) :
    D (pre ++ x :: y :: post) = -D (pre ++ y :: x :: post) := by
  have h0 := hr pre (fun i => 1 * x i + y i) post
  have h1 := hl pre x y 1 ((fun i => 1 * x i + y i) :: post)
  have h2 := hl (pre ++ [x]) x y 1 post
  have h3 := hl (pre ++ [y]) x y 1 post
  simp only [List.append_assoc, List.singleton_append] at h2 h3
  rw [h1, h2, h3, hr pre x post, hr pre y post] at h0
  have re := congrArg Gauss.re h0
  have im := congrArg Gauss.im h0
  simp at re im
  ext <;> simp <;> grind

/-- Two equal columns, adjacent or not, give zero. -/
theorem rep_far {D : List (ι → Gauss) → Gauss} (hl : Lin D) (hr : Rep D)
    (x : ι → Gauss) (post : List (ι → Gauss)) :
    ∀ mid pre : List (ι → Gauss), D (pre ++ x :: (mid ++ x :: post)) = 0
  | [], pre => hr pre x post
  | m :: mid, pre => by
    have e := rep_far hl hr x post mid (pre ++ [m])
    simp only [List.append_assoc, List.singleton_append] at e
    show D (pre ++ x :: m :: (mid ++ x :: post)) = 0
    rw [swap hl hr pre x m, e]
    rfl

/-- A zero column gives zero. -/
theorem lin_zero {D : List (ι → Gauss) → Gauss} (hl : Lin D)
    (pre post : List (ι → Gauss)) : D (pre ++ (fun _ => 0) :: post) = 0 := by
  have h := hl pre (fun _ => 0) (fun _ => 0) (-1) post
  have e : (fun _ : ι => (-1 : Gauss) * 0 + 0) = fun _ => 0 := funext fun _ => by ext <;> simp <;> grind
  rw [e] at h
  have re := congrArg Gauss.re h
  have im := congrArg Gauss.im h
  simp at re im
  ext <;> simp <;> grind

/-- Adding a multiple of the first column to another column changes nothing. -/
theorem shear {D : List (ι → Gauss) → Gauss} (hl : Lin D) (hr : Rep D)
    (x : ι → Gauss) (mid : List (ι → Gauss)) (y : ι → Gauss) (t : Gauss)
    (post : List (ι → Gauss)) :
    D (x :: (mid ++ (fun i => t * x i + y i) :: post)) = D (x :: (mid ++ y :: post)) := by
  have h := hl (x :: mid) x y t post
  have z := rep_far hl hr x post mid []
  simp only [List.nil_append] at z
  simp only [List.cons_append] at h
  rw [h, z]
  ext <;> simp <;> grind

/-- The same for every column after the first, each with its own multiple. -/
theorem shear_all {D : List (ι → Gauss) → Gauss} (hl : Lin D) (hr : Rep D)
    (x : ι → Gauss) (t : (ι → Gauss) → Gauss) :
    ∀ rest done : List (ι → Gauss),
      D (x :: (done ++ rest.map fun y i => t y * x i + y i)) = D (x :: (done ++ rest))
  | [], _ => rfl
  | y :: rest, done => by
    have e := shear_all hl hr x t rest (done ++ [y])
    simp only [List.append_assoc, List.singleton_append] at e
    simp only [List.map_cons]
    rw [shear hl hr x done y (t y), e]

theorem lap_first (r : ι) : ∀ (cols : List (ι → Gauss)) (D : List (ι → Gauss) → Gauss),
    (∀ y ∈ cols, y r = 0) → lap r D cols = 0
  | [], _, _ => rfl
  | y :: post, D, h => by
    simp only [lap]
    rw [h y (List.mem_cons_self ..),
      lap_first r post _ fun z hz => h z (List.mem_cons_of_mem _ hz)]
    ext <;> simp <;> grind

/-- Expansion along a first row whose only nonzero entry is the first. -/
theorem det_pivot (k : ι) (s : List ι) (x : ι → Gauss) (cols : List (ι → Gauss))
    (h : ∀ y ∈ cols, y k = 0) : det (k :: s) (x :: cols) = x k * det s cols := by
  rw [det_cons]
  simp only [lap]
  rw [lap_first k cols _ h]
  ext <;> simp <;> grind

/-! Principal minors. -/

/-- The principal minor of `A` on the indices `s`, in the order of `s`. -/
def minor (A : Matrix n) (s : List (Fin n)) : Gauss := det s (s.map (column A))

theorem minor_nil (A : Matrix n) : minor A [] = 1 := rfl

theorem minor_one (A : Matrix n) (k : Fin n) : minor A [k] = A k k := by
  simp only [minor, List.map_cons, List.map_nil, det, lap, column]
  ext <;> simp <;> grind

theorem minor_pair (A : Matrix n) (k i : Fin n) :
    minor A [k, i] = A k k * A i i - A k i * A i k := by
  simp only [minor, List.map_cons, List.map_nil, det, lap, column]
  ext <;> simp <;> grind

/-- The Schur identity: with a nonzero pivot, the principal minor on
`k :: s` is the pivot times the minor on `s` of the Schur residual. -/
theorem minor_schur {A : Matrix n} (h : Herm A) (k : Fin n)
    (hk : (A k k).re ≠ 0) (s : List (Fin n)) :
    minor A (k :: s) = A k k * minor (schur A k) s := by
  have hd := Rat.mul_inv_cancel _ hk
  have dreal := diag_real h k
  let t : (Fin n → Gauss) → Gauss := fun y => real (-(A k k).re⁻¹) * y k
  have e : s.map (column (schur A k)) =
      (s.map (column A)).map fun y i => t y * column A k i + y i := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    funext i
    show A i j + real (-(A k k).re⁻¹) * (A i k * (A j k).conj) =
      real (-(A k k).re⁻¹) * A k j * A i k + A i j
    rw [h j k]
    ext <;> simp <;> grind
  have z : ∀ y ∈ (s.map (column A)).map fun y i => t y * column A k i + y i,
      y k = 0 := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
    show real (-(A k k).re⁻¹) * w k * A k k + w k = 0
    rw [dreal]
    ext <;> simp [real] <;> grind
  have sh := shear_all (det_lin (k :: s)) (det_rep (k :: s)) (column A k) t
    (s.map (column A)) []
  simp only [List.nil_append] at sh
  unfold minor
  rw [List.map_cons, ← sh, det_pivot k s _ _ z, e]
  rfl

/-- The Schur residual keeps the columns outside the active list at zero. -/
theorem schur_support {A : Matrix n} (h : Herm A) (k : Fin n) (s : List (Fin n))
    (hp : 0 < (A k k).re) (hs : ∀ j, j ∉ k :: s → ∀ i, A i j = 0) :
    ∀ j, j ∉ s → ∀ i, schur A k i j = 0 := by
  intro j hj i
  by_cases e : j = k
  · subst e
    exact schur_zero_col h j hp i
  · have hz : ∀ i', A i' j = 0 := hs j (by simp [e, hj])
    have hc : A j k = 0 := by
      rw [h k j, hz k]
      decide
    show A i j + real (-(A k k).re⁻¹) * (A i k * (A j k).conj) = 0
    rw [hz i, hc]
    ext <;> simp [Gauss.conj] <;> grind

/-- Every principal minor of a positive semidefinite matrix is real and
nonnegative, on any list of indices, in any order, with repetitions. -/
theorem psd_minor : ∀ (s : List (Fin n)) (A : Matrix n), PSD A →
    (minor A s).im = 0 ∧ 0 ≤ (minor A s).re
  | [], A, _ => ⟨rfl, by rw [minor_nil]; decide⟩
  | k :: s, A, hA => by
    by_cases hz : (A k k).re = 0
    · have c : column A k = fun _ => 0 := funext (zero_column hA k hz)
      have e : minor A (k :: s) = 0 := by
        unfold minor
        rw [List.map_cons, c]
        exact lin_zero (det_lin (k :: s)) [] _
      rw [e]
      exact ⟨rfl, Rat.le_refl⟩
    · have d0 : 0 ≤ (A k k).re := by
        have q := hA.2 (basis k)
        rwa [quad_basis_eq] at q
      obtain ⟨i0, r0⟩ := psd_minor s (schur A k) (schur_psd hA k (by grind))
      rw [minor_schur hA.1 k hz, diag_real hA.1 k]
      have m := Rat.mul_nonneg d0 r0
      constructor
      · simp [real, i0]
        grind
      · simp [real]
        grind

/-- Elimination accepts a Hermitian matrix whose principal minors on the
sublists of the active list are nonnegative. -/
theorem minors_elim : ∀ (s : List (Fin n)) (A : Matrix n), Herm A →
    (∀ j, j ∉ s → ∀ i, A i j = 0) →
    (∀ t : List (Fin n), t.Sublist s → 0 ≤ (minor A t).re) → elim s A = true
  | [], _, _, _, _ => rfl
  | k :: s, A, h, hs, hm => by
    have d0 : 0 ≤ (A k k).re := by
      have m := hm [k] (List.singleton_sublist.mpr (List.mem_cons_self ..))
      rwa [minor_one] at m
    have hneg : ¬(A k k).re < 0 := by grind
    unfold elim
    by_cases hz : (A k k).re = 0
    · simp only [hz, Rat.lt_irrefl, ↓reduceIte]
      have hc : ∀ i, A i k = 0 := by
        intro i
        by_cases hi : i ∈ s
        · have m := hm [k, i]
            (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hi))
          rw [minor_pair, diag_real h k, hz, h i k] at m
          simp [real, Gauss.conj] at m
          have nn := normSq_nonneg (A i k)
          apply normSq_eq_zero
          unfold normSq at nn ⊢
          grind
        · by_cases e : i = k
          · subst e
            rw [diag_real h i, hz]
            rfl
          · rw [h k i, hs i (by simp [e, hi]) k]
            decide
      rw [Bool.and_eq_true, zeroCol_iff]
      refine ⟨hc, minors_elim s A h ?_ fun t ht => hm t (ht.cons k)⟩
      intro j hj i
      by_cases e : j = k
      · subst e
        exact hc i
      · exact hs j (by simp [e, hj]) i
    · simp only [hneg, hz, ↓reduceIte]
      have hp : 0 < (A k k).re := by grind
      refine minors_elim s (schur A k) (herm_schur h k)
        (schur_support h k s hp hs) fun t ht => ?_
      have m := hm (k :: t) (List.cons_sublist_cons.mpr ht)
      rw [minor_schur h k hz, diag_real h k] at m
      simp [real] at m
      have hd := Rat.mul_inv_cancel _ hz
      have q := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp)) m
      have c : (A k k).re⁻¹ * ((A k k).re * (minor (schur A k) t).re) =
          (minor (schur A k) t).re := by
        calc _ = ((A k k).re * (A k k).re⁻¹) * (minor (schur A k) t).re := by grind
          _ = _ := by rw [hd]; grind
      grind

/-- The principal-minor criterion in every dimension: a rational matrix is
positive semidefinite exactly when it is Hermitian and each principal
minor, one for each increasing list of indices, is nonnegative. -/
theorem psd_iff_minors (A : Matrix n) :
    PSD A ↔ Herm A ∧
      ∀ t : List (Fin n), t.Sublist (List.finRange n) → 0 ≤ (minor A t).re := by
  constructor
  · intro hA
    exact ⟨hA.1, fun t _ => (psd_minor t A hA).2⟩
  · intro ⟨h, m⟩
    exact ⟨h, (elim_iff _ A h (by simp)).mp (minors_elim _ A h (by simp) m)⟩

/-- A Hermitian matrix with nonnegative principal minors has real minors
on every list of indices. -/
theorem minors_real {A : Matrix n} (h : Herm A)
    (m : ∀ t : List (Fin n), t.Sublist (List.finRange n) → 0 ≤ (minor A t).re)
    (s : List (Fin n)) : (minor A s).im = 0 ∧ 0 ≤ (minor A s).re :=
  psd_minor s A ((psd_iff_minors A).mpr ⟨h, m⟩)

/-! The executable form. -/

/-- All sublists of a list. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem mem_subs {α : Type} {t l : List α} (h : t.Sublist l) : t ∈ subs l := by
  induction h with
  | slnil => simp [subs]
  | cons a _ ih => simp [subs, ih]
  | cons_cons a _ ih => simp [subs, ih]

/-- Boolean test: Hermitian, and the `2 ^ n` principal minors nonnegative. -/
def minorsB (A : Matrix n) : Bool :=
  hermB A && (subs (List.finRange n)).all fun t => decide (0 ≤ (minor A t).re)

/-- The Boolean minor test decides positive semidefiniteness. -/
theorem minorsB_iff (A : Matrix n) : minorsB A = true ↔ PSD A := by
  unfold minorsB
  rw [Bool.and_eq_true, hermB_iff, psd_iff_minors, List.all_eq_true]
  constructor
  · intro ⟨h, m⟩
    exact ⟨h, fun t ht => of_decide_eq_true (m t (mem_subs ht))⟩
  · intro ⟨h, m⟩
    exact ⟨h, fun t _ => decide_eq_true ((psd_minor t A ((psd_iff_minors A).mpr ⟨h, m⟩)).2)⟩

/-- The elimination and the minor test are the same Boolean function. -/
theorem psd_eq_minorsB (A : Matrix n) : psd A = minorsB A := by
  rw [Bool.eq_iff_iff, psd_iff, minorsB_iff]

/-! Agreement with the written minors of the qutrit, and a counterexample. -/

/-- The determinant of order three is `Universe.EffectsQutrit.det`. -/
theorem minor_three (a : EffectsQutrit.Herm) :
    minor (embed a) [0, 1, 2] = real (EffectsQutrit.det a) := by
  simp only [minor, List.map_cons, List.map_nil, det, lap, column]
  ext <;> simp [embed, vec3, real, EffectsQutrit.det] <;> grind

/-- `diag(0, -1)`: the leading minors `1, 0, 0` are nonnegative and the
matrix is not positive semidefinite. Leading minors are not enough. -/
def lead : Matrix 2 := fun i j => if i = 1 ∧ j = 1 then -1 else 0

theorem leading_not_enough :
    Herm lead ∧ minor lead [] = 1 ∧ minor lead [0] = 0 ∧ minor lead [0, 1] = 0 ∧
      minor lead [1] = -1 ∧ ¬PSD lead := by
  refine ⟨(hermB_iff _).mp (by decide +kernel), rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  rw [← psd_iff]
  decide +kernel

end Universe.PrincipalMinors
