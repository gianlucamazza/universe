/-
Recupero esatto tramite un unico unitario sul sottosistema accessibile.
Una colonna per parola nascosta, un'ampiezza per parola accessibile.
-/
import Universe.LocalRecovery

namespace Universe.RationalRecovery

open Universe.Ring Universe.LocalRecovery

abbrev Col (n : Nat) := Fin n → Gauss
variable {n m : Nat}

private def product (s : List (Fin n)) (x y : Col n) : Gauss :=
  s.foldr (fun i a => (x i).conj * y i + a) 0

def inner (x y : Col n) := product (List.finRange n) x y
def diff (x y : Col n) (a : Gauss) : Col n := fun i => x i - y i * a

theorem right (x y z : Col n) (a : Gauss) :
    inner x (diff y z a) = inner x y - inner x z * a := by
  unfold inner
  induction List.finRange n with
  | nil => simp [product, Gauss.zero_mul, zero_sub_zero]
  | cons i l ih =>
    change (x i).conj * (y i - z i * a) + product l x (diff y z a) =
      (x i).conj * y i + product l x y - ((x i).conj * z i + product l x z) * a
    rw [ih]
    ext <;> simp <;> grind

theorem symm (x y : Col n) : inner x y = (inner y x).conj := by
  unfold inner
  induction List.finRange n with
  | nil => exact (show (0 : Gauss) = Gauss.conj 0 by decide +kernel)
  | cons i l ih =>
    change (x i).conj * y i + product l x y = ((y i).conj * x i + product l y x).conj
    rw [ih]
    ext <;> simp [Gauss.conj] <;> grind

theorem left (x y z : Col n) (a : Gauss) :
    inner (diff x y a) z = inner x z - a.conj * inner y z := by
  rw [symm _ z, right, symm z x, symm z y]
  ext <;> simp [Gauss.conj] <;> grind

private theorem positive (x : Col n) (s : List (Fin n)) :
    0 ≤ (product s x x).re ∧ ((product s x x).re = 0 → ∀ i ∈ s, x i = 0) := by
  induction s with
  | nil => simp [product]
  | cons i s ih =>
    have e : (product (i :: s) x x).re = normSq (x i) + (product s x x).re := by
      change ((x i).conj * x i + product s x x).re = _
      simp [Gauss.conj, normSq]
      grind
    rw [e]
    have hn := normSq_nonneg (x i)
    refine ⟨Rat.add_nonneg hn ih.1, ?_⟩
    intro h j hj
    rcases List.mem_cons.mp hj with rfl | t
    · exact normSq_eq_zero (by grind)
    · exact ih.2 (by grind) j t

theorem inner_nonneg (x : Col n) : 0 ≤ (inner x x).re :=
  (positive x (List.finRange n)).1

private theorem definite {x : Col n} (h : inner x x = 0) (i : Fin n) : x i = 0 :=
  (positive x (List.finRange n)).2 (congrArg Gauss.re h) i (List.mem_finRange i)

private def inv (d : Gauss) : Gauss := ⟨d.re / normSq d, -d.im / normSq d⟩

private theorem cancel {d : Gauss} (hd : d ≠ 0) (t : Gauss) : d * (inv d * t) = t := by
  have hn : normSq d ≠ 0 := fun h => hd (normSq_eq_zero h)
  have he := Rat.mul_inv_cancel _ hn
  have h : d * inv d = 1 := by
    unfold normSq at he
    ext <;> simp [inv, normSq, Rat.div_def] <;> grind
  rw [← Gauss.mul_assoc, h, Gauss.one_mul]

/-- Trasforma x in y quando le norme coincidono. In generale il passo
complesso non è una riflessione involutiva. -/
def step (w : Col n) (d : Gauss) (z : Col n) := diff z w (inv d * inner w z)

def Unitary (U : Col n → Col n) :=
  (∀ x y, inner (U x) (U y) = inner x y) ∧ Function.Surjective U

private theorem step_inner (w : Col n) (d : Gauss) (hd : d ≠ 0)
    (hw : inner w w = d + d.conj) (x y : Col n) :
    inner (step w d x) (step w d y) = inner x y := by
  let a := inv d * inner w x
  let b := inv d * inner w y
  have ha : d * a = inner w x := cancel hd _
  have hb : d * b = inner w y := cancel hd _
  change inner (diff x w a) (diff y w b) = _
  rw [left, right, right, hw, symm x w, ← ha, ← hb]
  ext <;> simp [Gauss.conj] <;> grind

theorem step_unitary (w : Col n) (d : Gauss) (hd : d ≠ 0)
    (hw : inner w w = d + d.conj) : Unitary (step w d) := by
  refine ⟨step_inner w d hd hw, ?_⟩
  intro z
  have hc : d.conj ≠ 0 := by
    intro e
    apply hd
    have := congrArg Gauss.re e
    have := congrArg Gauss.im e
    ext <;> simp [Gauss.conj] at * <;> grind
  let a := inv d.conj * inner w z
  have ha : d.conj * a = inner w z := cancel hc _
  refine ⟨diff z w a, ?_⟩
  unfold step
  rw [right, hw, ← ha]
  have e : d.conj * a - (d + d.conj) * a = d * (-a) := by
    ext <;> simp [Gauss.conj] <;> grind
  rw [e, ← Gauss.mul_assoc, Gauss.mul_comm (inv d), Gauss.mul_assoc, cancel hd]
  funext i
  ext <;> simp [diff] <;> grind

/-- La suriettività e il prodotto hermitiano implicano la linearità. -/
theorem linear {U : Col n → Col n} (h : Unitary U) (x y : Col n) (a : Gauss) :
    U (diff x y a) = diff (U x) (U y) a := by
  let r := U (diff x y a)
  let s := diff (U x) (U y) a
  obtain ⟨t, ht⟩ := h.2 (diff r s 1)
  have e : inner (diff r s 1) (diff r s 1) = 0 := by
    rw [← ht]
    have k : inner (U t) (diff r s 1) = 0 := by
      unfold r s
      rw [right, right, h.1, h.1, h.1, right, Gauss.mul_one]
      ext <;> simp <;> grind
    exact (congrArg (inner (U t)) ht).trans k
  change r = s
  funext i
  have hi := definite e i
  simp only [diff, Gauss.mul_one] at hi
  have hr := congrArg Gauss.re hi
  have hm := congrArg Gauss.im hi
  ext <;> simp at hr hm <;> grind

def align (x y : Col n) : Col n → Col n :=
  let w := diff x y 1
  let d := inner w x
  if d = 0 then id else step w d

theorem align_spec (x y : Col n) (h : inner x x = inner y y) :
    Unitary (align x y) ∧ align x y x = y ∧
    ∀ z, inner x z = inner y z → align x y z = z := by
  let w := diff x y 1
  let d := inner w x
  have hw : inner w w = d + d.conj := by
    have c := symm y x
    have r := symm x x
    change inner w w = inner w x + (inner w x).conj
    unfold w
    rw [left, right, right, left, ← h]
    ext <;> simp [Gauss.conj] <;> simp [Gauss.conj, Gauss.ext_iff] at c r <;> grind
  change Unitary (if d = 0 then id else step w d) ∧ _
  by_cases hz : d = 0
  · have e : x = y := by
      have hh : inner w w = 0 := by rw [hw, hz]; decide +kernel
      funext i
      have hi := definite hh i
      simp only [w, diff, Gauss.mul_one] at hi
      have hr := congrArg Gauss.re hi
      have hm := congrArg Gauss.im hi
      ext <;> simp at hr hm <;> grind
    have f : align x y = id := by unfold align; exact ite_eq_left hz
    rw [f, ite_eq_left hz]
    exact ⟨⟨fun _ _ => rfl, fun z => ⟨z,rfl⟩⟩, e, fun _ _ => rfl⟩
  · have f : align x y = step w d := by unfold align; exact ite_eq_right hz
    rw [f, ite_eq_right hz]
    refine ⟨step_unitary w d hz hw, ?_, ?_⟩
    · have h1 : inv d * inner w x = 1 := by
        change inv d * d = 1
        rw [Gauss.mul_comm]
        simpa only [Gauss.mul_one] using cancel hz 1
      unfold step
      rw [h1]
      funext i
      ext <;> simp [diff, w] <;> grind
    · intro z he
      have h0 : inner w z = 0 := by
        unfold w
        rw [left, he]
        ext <;> simp [Gauss.conj] <;> grind
      unfold step
      rw [h0, Gauss.mul_zero]
      funext i
      ext <;> simp [diff] <;> grind

/-- Entrata (i,j) della traccia parziale sui siti accessibili. -/
def reduced (v : Fin m → Col n) (i j : Fin m) := inner (v j) (v i)

def build (v u : Fin m → Col n) : List (Fin m) → Col n → Col n
  | [] => id
  | i :: rest =>
    let U := build v u rest
    align (U (v i)) (u i) ∘ U

private theorem build_spec (v u : Fin m → Col n) (h : reduced v = reduced u)
    (indices : List (Fin m)) : Unitary (build v u indices) ∧
    ∀ i ∈ indices, build v u indices (v i) = u i := by
  induction indices with
  | nil => exact ⟨⟨fun _ _ => rfl, fun z => ⟨z,rfl⟩⟩, by simp⟩
  | cons i rest ih =>
    let U := build v u rest
    have e (j : Fin m) : inner (U (v i)) (U (v j)) = inner (u i) (u j) :=
      (ih.1.1 _ _).trans (congrFun (congrFun h j) i)
    obtain ⟨un, hit, fix⟩ := align_spec (U (v i)) (u i) (e i)
    refine ⟨⟨fun x y => (un.1 (U x) (U y)).trans (ih.1.1 x y), ?_⟩, ?_⟩
    · intro z
      obtain ⟨a, ha⟩ := un.2 z
      obtain ⟨b, hb⟩ := ih.1.2 a
      exact ⟨b, (congrArg (align (U (v i)) (u i)) hb).trans ha⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact hit
      · have hj : U (v j) = u j := ih.2 j mem
        exact (fix (U (v j)) ((e j).trans (congrArg (inner (u i)) hj.symm))).trans hj

theorem construct (v u : Fin m → Col n) (h : reduced v = reduced u) :
    let U := build v u (List.finRange m)
    Unitary U ∧ ∀ i, U (v i) = u i := by
  have t := build_spec v u h (List.finRange m)
  exact ⟨t.1, fun i => t.2 i (List.mem_finRange i)⟩

theorem full_iff (v u : Fin m → Col n) :
    (∃ U, Unitary U ∧ ∀ i, U (v i) = u i) ↔ reduced v = reduced u := by
  constructor
  · rintro ⟨U, un, h⟩
    funext i j
    unfold reduced
    rw [← h i, ← h j, un.1]
  · intro h
    exact ⟨_, construct v u h⟩

private def sumInner (s : List (Fin m)) (u v : Fin m → Col n) :=
  s.foldr (fun i a => inner (u i) (v i) + a) (0 : Gauss)

def signal (u v : Fin m → Col n) := sumInner (List.finRange m) u v

private theorem residual (s : List (Fin m)) (u v : Fin m → Col n) :
    let r := (sumInner s u u).re + (sumInner s v v).re - 2 * (sumInner s u v).re
    0 ≤ r ∧ (r = 0 → ∀ i ∈ s, v i = u i) := by
  induction s with
  | nil => simp [sumInner]; decide +kernel
  | cons i s ih =>
    let w := diff (v i) (u i) 1
    have e : (inner w w).re = (inner (u i) (u i)).re + (inner (v i) (v i)).re
        - 2 * (inner (u i) (v i)).re := by
      unfold w
      rw [left, right, right, symm (v i) (u i)]
      simp [Gauss.conj]
      grind
    have hw : 0 ≤ (inner w w).re := (positive w (List.finRange n)).1
    have recSum (x y : Fin m → Col n) :
        sumInner (i :: s) x y = inner (x i) (y i) + sumInner s x y := rfl
    simp only [recSum, Gauss.re_add]
    refine ⟨by grind, ?_⟩
    intro h j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · have h0 := (positive w (List.finRange n)).2 (by change (inner w w).re = 0; grind)
      funext k
      have hh := h0 k (List.mem_finRange k)
      simp only [w, diff, Gauss.mul_one] at hh
      have hr := congrArg Gauss.re hh
      have hm := congrArg Gauss.im hh
      ext <;> simp at hr hm <;> grind
    · exact ih.2 (by grind) j hj

/-- Guadagno esattamente 1, con fase già compensata. -/
theorem gain_one_iff (v u : Fin m → Col n) (hv : signal v v = 1) (hu : signal u u = 1) :
    (∃ U, Unitary U ∧ signal u (U ∘ v) = 1) ↔ reduced v = reduced u := by
  rw [← full_iff]
  constructor
  · rintro ⟨U, un, h⟩
    have hn : signal (U ∘ v) (U ∘ v) = 1 := by
      rw [← hv]
      simp only [signal, sumInner, Function.comp_apply, un.1]
    refine ⟨U, un, fun i => (residual (List.finRange m) u (U ∘ v)).2 ?_ i
      (List.mem_finRange i)⟩
    change (signal u u).re + (signal (U ∘ v) (U ∘ v)).re - 2 * (signal u (U ∘ v)).re = 0
    rw [hu, hn, h]
    decide +kernel
  · rintro ⟨U, un, h⟩
    have eq : U ∘ v = u := funext h
    exact ⟨U, un, by rw [eq, hu]⟩

def origin : Col 8 := fun i => if i.val = 0 then 1 else 0
def triangle : Col 8 := fun i =>
  match i.val with
  | 3 => ⟨1/3, 0⟩
  | 5 | 6 => ⟨2/3, 0⟩
  | _ => 0

def householder := step (diff triangle origin 1) 1

/-- La stessa riflessione scambia i due rami e conserva il prodotto
hermitiano per ingressi arbitrari, anche complessi. -/
theorem triangle_exchange :
    Unitary householder ∧ householder triangle = origin ∧ householder origin = triangle := by
  refine ⟨step_unitary _ _ (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · funext i
    have e : inner (diff triangle origin 1) triangle = 1 := by decide +kernel
    simp only [householder, step, e, show inv 1 = 1 by decide +kernel,
      diff, Gauss.mul_one]
    ext <;> simp <;> grind
  · funext i
    have e : inner (diff triangle origin 1) origin = -1 := by decide +kernel
    simp only [householder, step, e, show inv 1 = 1 by decide +kernel, Gauss.one_mul,
      diff, Gauss.mul_one]
    ext <;> simp <;> grind

end Universe.RationalRecovery
