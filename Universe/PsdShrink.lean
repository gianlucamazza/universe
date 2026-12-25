/-
The shrinking elimination, the form in which Python decides positivity.
`Universe.PsdDecision.psd` keeps the dimension and a list of active
indices. The Python function `is_psd` of `universe/effects_dimension.py`
instead checks Hermiticity, looks at the entry `(0, 0)` and calls itself
on a matrix of one dimension less: the lower block when the pivot and its
row vanish, the Schur complement when the pivot is positive. `shrink` is
that recursion written in Lean, step by step. `shrink_eq_psd` proves that
it is the same Boolean function as `psd`, and `shrink_iff` that it decides
`Universe.EffectsState.PSD`.

These are theorems about the Lean function `shrink`. That the Python
source computes `shrink` is read off the two texts and checked on the
cases of `psd-cases.txt`; it is not a theorem.
-/
import Universe.PsdDecision
namespace Universe.PsdShrink
open Universe.EffectsDimension Universe.EffectsState Universe.PsdDecision
open Universe.Ring Universe.RationalRecovery Universe.Recoverability
open Universe.VisibilityBounds (Matrix act)
variable {n : Nat}

/-- Rows and columns after the first: `a[1:][1:]`. -/
def tail (A : Matrix (n + 1)) : Matrix n := fun i j => A i.succ j.succ

/-- The Schur complement of the entry `(0, 0)`, as Python writes it:
`a[i][j] - inverse * a[i][0] * a[0][j]` with `inverse = 1 / a[0][0].re`. -/
def reduce (A : Matrix (n + 1)) : Matrix n := fun i j =>
  A i.succ j.succ - real (A 0 0).re⁻¹ * A i.succ 0 * A 0 j.succ

/-- Boolean check that the first row vanishes. -/
def zeroRow (A : Matrix (n + 1)) : Bool :=
  (List.finRange (n + 1)).all fun j => decide (A 0 j = 0)

theorem zeroRow_iff (A : Matrix (n + 1)) : zeroRow A = true ↔ ∀ j, A 0 j = 0 := by
  simp [zeroRow]

/-- The recursion of `is_psd`: Hermitian; empty accepts; a negative pivot
rejects; a zero pivot requires a zero first row and passes to the lower
block; a positive pivot passes to the Schur complement. -/
def shrink : (n : Nat) → Matrix n → Bool
  | 0, _ => true
  | n + 1, A =>
    hermB A &&
      if (A 0 0).re < 0 then false
      else if (A 0 0).re = 0 then zeroRow A && shrink n (tail A)
      else shrink n (reduce A)

theorem herm_tail {A : Matrix (n + 1)} (h : Herm A) : Herm (tail A) :=
  fun i j => h i.succ j.succ

/-- For a Hermitian matrix the first row vanishes with the first column. -/
theorem zeroRow_eq {A : Matrix (n + 1)} (h : Herm A) : zeroRow A = zeroCol A 0 := by
  rw [Bool.eq_iff_iff, zeroRow_iff, zeroCol_iff]
  constructor
  · intro z i
    rw [h 0 i, z i]
    decide
  · intro z j
    rw [h j 0, z j]
    decide

/-- For a Hermitian matrix the Python Schur complement is the lower block
of the Schur residual on pivot `0`. -/
theorem tail_schur {A : Matrix (n + 1)} (h : Herm A) : tail (schur A 0) = reduce A := by
  funext i j
  show A i.succ j.succ + real (-(A 0 0).re⁻¹) * (A i.succ 0 * (A j.succ 0).conj) =
    A i.succ j.succ - real (A 0 0).re⁻¹ * A i.succ 0 * A 0 j.succ
  rw [h j.succ 0]
  ext <;> simp [real] <;> grind

/-- The Schur residual on a positive pivot `0` has a zero first row. -/
theorem schur_row {A : Matrix (n + 1)} (h : Herm A) (hp : 0 < (A 0 0).re)
    (j : Fin (n + 1)) : schur A 0 0 j = 0 := by
  rw [herm_schur h 0 j 0, show schur A 0 j 0 = 0 from schur_zero_col h 0 hp j]
  decide

/-- On a matrix with a zero first row, elimination on the indices after
the first is elimination on the lower block. -/
theorem tail_elim : ∀ (l : List (Fin n)) (B : Matrix (n + 1)), (∀ j, B 0 j = 0) →
    elim (l.map Fin.succ) B = elim l (tail B)
  | [], _, _ => rfl
  | k :: l, B, h0 => by
    have hz : zeroCol B k.succ = zeroCol (tail B) k := by
      rw [Bool.eq_iff_iff, zeroCol_iff, zeroCol_iff]
      exact ⟨fun z i => z i.succ, fun z i => Fin.cases (h0 k.succ) z i⟩
    have hs : elim (l.map Fin.succ) (schur B k.succ) = elim l (schur (tail B) k) := by
      refine tail_elim l (schur B k.succ) fun j => ?_
      show B 0 j + real (-(B k.succ k.succ).re⁻¹) * (B 0 k.succ * (B j k.succ).conj) = 0
      rw [h0 j, h0 k.succ]
      ext <;> simp <;> grind
    show (if (B k.succ k.succ).re < 0 then false
      else if (B k.succ k.succ).re = 0 then
        zeroCol B k.succ && elim (l.map Fin.succ) B
      else elim (l.map Fin.succ) (schur B k.succ)) =
      (if (B k.succ k.succ).re < 0 then false
      else if (B k.succ k.succ).re = 0 then zeroCol (tail B) k && elim l (tail B)
      else elim l (schur (tail B) k))
    rw [hz, hs, tail_elim l B h0]

/-- On a Hermitian matrix the shrinking recursion is elimination on every
index. -/
theorem shrink_elim : ∀ (n : Nat) (A : Matrix n), Herm A →
    shrink n A = elim (List.finRange n) A
  | 0, _, _ => rfl
  | n + 1, A, h => by
    rw [List.finRange_succ]
    show (hermB A &&
      if (A 0 0).re < 0 then false
      else if (A 0 0).re = 0 then zeroRow A && shrink n (tail A)
      else shrink n (reduce A)) =
      (if (A 0 0).re < 0 then false
      else if (A 0 0).re = 0 then
        zeroCol A 0 && elim ((List.finRange n).map Fin.succ) A
      else elim ((List.finRange n).map Fin.succ) (schur A 0))
    rw [(hermB_iff A).mpr h, Bool.true_and]
    by_cases hneg : (A 0 0).re < 0
    · simp only [hneg, ↓reduceIte]
    · simp only [hneg, ↓reduceIte]
      by_cases hz : (A 0 0).re = 0
      · simp only [hz, ↓reduceIte]
        rw [zeroRow_eq h]
        cases hc : zeroCol A 0
        · rfl
        · have z : ∀ j, A 0 j = 0 := (zeroRow_iff A).mp ((zeroRow_eq h).trans hc)
          rw [tail_elim _ A z, shrink_elim n (tail A) (herm_tail h)]
      · simp only [hz, ↓reduceIte]
        have hp : 0 < (A 0 0).re := by grind
        rw [tail_elim _ (schur A 0) (schur_row h hp), tail_schur h]
        exact shrink_elim n (reduce A) (tail_schur h ▸ herm_tail (herm_schur h 0))

/-- The shrinking recursion and the elimination on active indices are the
same Boolean function, on every matrix, Hermitian or not. -/
theorem shrink_eq_psd : ∀ {n : Nat} (A : Matrix n), shrink n A = psd A
  | 0, A => by
    have h : Herm A := fun i => i.elim0
    unfold psd
    rw [← shrink_elim 0 A h, (hermB_iff A).mpr h]
    rfl
  | n + 1, A => by
    by_cases h : Herm A
    · unfold psd
      rw [← shrink_elim (n + 1) A h, (hermB_iff A).mpr h, Bool.true_and]
    · have f : hermB A = false := by
        cases e : hermB A
        · rfl
        · exact absurd ((hermB_iff A).mp e) h
      unfold psd shrink
      rw [f]
      rfl

/-- The shrinking recursion decides rational positive semidefiniteness. -/
theorem shrink_iff (A : Matrix n) : shrink n A = true ↔ PSD A := by
  rw [shrink_eq_psd, psd_iff]

end Universe.PsdShrink
