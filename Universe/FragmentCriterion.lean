/-
Criterio esatto per ampiezze reali non negative e flip controllati.
La rappresentazione sparsa omette gli zeri. Il criterio riguarda il primo
segnale non nullo, anche molto piccolo, non il recupero a visibilità uno.
-/
import Universe.Identifiability

namespace Universe.FragmentCriterion

open Universe.Ring

variable {n : Nat}

structure Term (n : Nat) where
  word : BitVec n
  amp : Rat
  positive : 0 < amp

abbrev Sites (n : Nat) := Fin n → Prop

def sameOn (f : Sites n) (x y : BitVec n) :=
  ∀ i, f i → x.getLsb i = y.getLsb i

/-- Le proiezioni dei due supporti sul frammento sono disgiunte. -/
def perfect (u v : List (Term n)) (f : Sites n) :=
  ∀ x ∈ u, ∀ y ∈ v, ¬ sameOn f x.word y.word

theorem decoder_iff (u v : List (Term n)) (f : Sites n) :
    perfect u v f ↔ ∃ read : BitVec n → Bool,
      (∀ a b, sameOn f a b → read a = read b) ∧
      (∀ x ∈ u, read x.word = false) ∧ (∀ y ∈ v, read y.word = true) := by
  classical
  constructor
  · intro h
    let inSecond := fun w => ∃ y ∈ v, sameOn f w y.word
    refine ⟨fun w => decide (inSecond w), ?_, ?_, ?_⟩
    · intro a b eq
      have e : inSecond a ↔ inSecond b := by
        constructor
        · rintro ⟨y, hy, t⟩
          exact ⟨y, hy, fun i hi => (eq i hi).symm.trans (t i hi)⟩
        · rintro ⟨y, hy, t⟩
          exact ⟨y, hy, fun i hi => (eq i hi).trans (t i hi)⟩
      simp only [e]
    · intro x hx
      exact decide_eq_false fun ⟨y, hy, t⟩ => h x hx y hy t
    · intro y hy
      exact decide_eq_true ⟨y, hy, fun _ _ => rfl⟩
  · rintro ⟨read, localRead, hu, hv⟩ x hx y hy eq
    have e := localRead _ _ eq
    rw [hu x hx, hv y hy] at e
    contradiction

def hits (u v : List (Term n)) (access : Sites n) :=
  ∀ f, perfect u v f → ∃ i, f i ∧ access i

def allowed (access : Sites n) (flip : BitVec n) :=
  ∀ i, ¬ access i → flip.getLsb i = false

/-- Somma dei prodotti per le coppie che coincidono dopo il flip sul ramo 1. -/
def gain (u v : List (Term n)) (flip : BitVec n) : Rat :=
  ((u.flatMap fun x => v.map fun y =>
    if x.word ^^^ y.word = flip then x.amp * y.amp else 0)).sum

private theorem sum_test (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ l.sum ∧ (0 < l.sum ↔ ∃ x ∈ l, 0 < x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn, hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    rw [List.sum_cons]
    refine ⟨Rat.add_nonneg ha hn, ?_⟩
    constructor
    · intro pos
      by_cases k : 0 < a
      · exact ⟨a, List.mem_cons_self .., k⟩
      obtain ⟨x, hx, ex⟩ := hp.mp (by grind)
      exact ⟨x, List.mem_cons_of_mem _ hx, ex⟩
    · rintro ⟨x, hx, ex⟩
      rcases List.mem_cons.mp hx with rfl | mem
      · grind
      · have := hp.mpr ⟨x, mem, ex⟩
        grind

theorem gain_test (u v : List (Term n)) (flip : BitVec n) :
    0 ≤ gain u v flip ∧ (0 < gain u v flip ↔
      ∃ x ∈ u, ∃ y ∈ v, x.word ^^^ y.word = flip) := by
  unfold gain
  have test := sum_test (u.flatMap fun x => v.map fun y =>
    if x.word ^^^ y.word = flip then x.amp * y.amp else 0) (by
      intro r hr
      obtain ⟨x, _, t⟩ := List.mem_flatMap.mp hr
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp t
      split
      · exact Rat.le_of_lt (Rat.mul_pos x.positive y.positive)
      · exact Rat.le_refl)
  refine ⟨test.1, test.2.trans ?_⟩
  constructor
  · rintro ⟨r, hr, pos⟩
    obtain ⟨x, hx, t⟩ := List.mem_flatMap.mp hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp t
    refine ⟨x, hx, y, hy, ?_⟩
    split at pos
    · assumption
    · grind
  · rintro ⟨x, hx, y, hy, eq⟩
    exact ⟨x.amp * y.amp, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr
      ⟨y, hy, by simp [eq]⟩⟩, Rat.mul_pos x.positive y.positive⟩

private theorem xor_zero (x y : BitVec n) (i : Fin n) :
    (x ^^^ y).getLsb i = false ↔ x.getLsb i = y.getLsb i := by
  change (x ^^^ y).getLsbD i.val = false ↔ x.getLsbD i.val = y.getLsbD i.val
  rw [BitVec.getLsbD_xor]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> decide

theorem recovery_iff (u v : List (Term n)) (a : Sites n) :
    (∃ d, allowed a d ∧ 0 < gain u v d) ↔ hits u v a := by
  classical
  constructor
  · rintro ⟨d, ok, pos⟩ f good
    obtain ⟨x, hx, y, hy, rfl⟩ := (gain_test u v d).2.mp pos
    apply Classical.byContradiction
    intro miss
    exact good x hx y hy fun i hi =>
      (xor_zero _ _ _).mp (ok i fun h => miss ⟨i, hi, h⟩)
  · intro hit
    have pair : ∃ x ∈ u, ∃ y ∈ v, sameOn (fun i => ¬ a i) x.word y.word := by
      apply Classical.byContradiction
      intro no
      obtain ⟨i, hi, hai⟩ := hit (fun i => ¬ a i)
        (fun x hx y hy eq => no ⟨x,hx,y,hy,eq⟩)
      exact hi hai
    obtain ⟨x, hx, y, hy, eq⟩ := pair
    exact ⟨x.word ^^^ y.word, fun i hi => (xor_zero _ _ _).mpr (eq i hi),
      (gain_test u v _).2.mpr ⟨x,hx,y,hy,rfl⟩⟩

def signal (k : Rat) (z : Gauss) : Gauss := ⟨k * z.re, k * z.im⟩

private theorem cancel {k x y : Rat} (hp : 0 < k) (eq : k*x = k*y) : x = y := by
  have h : k*(x-y) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h with h | h <;> grind

theorem identification_iff (u v : List (Term n)) (a : Sites n) :
    (∃ d, allowed a d ∧ Function.Injective (signal (gain u v d))) ↔ hits u v a := by
  rw [← recovery_iff]
  constructor
  · rintro ⟨d, ok, inj⟩
    refine ⟨d, ok, ?_⟩
    have hn := (gain_test u v d).1
    by_cases hz : gain u v d = 0
    · have h : (0 : Gauss) = 1 := inj (by simp [signal, hz])
      exact absurd h (by decide +kernel)
    · grind
  · rintro ⟨d, ok, pos⟩
    refine ⟨d, ok, ?_⟩
    intro x y he
    exact Gauss.ext (cancel pos (congrArg Gauss.re he)) (cancel pos (congrArg Gauss.im he))

end Universe.FragmentCriterion
