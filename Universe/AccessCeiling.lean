/-
Il primo ramo è un prodotto t ⊗ |b⟩. Solo la colonna x del secondo ramo
con indice nascosto b contribuisce al guadagno, per ogni unitaria locale.
-/
import Universe.RationalRecovery

namespace Universe.AccessCeiling

open Universe.Ring Universe.LocalRecovery Universe.RationalRecovery

variable {n : Nat}

def energy (x : Col n) := (inner x x).re

theorem ceiling (t x : Col n) (ht : inner t t = 1)
    (U : Col n → Col n) (hu : Unitary U) :
    normSq (inner t (U x)) ≤ energy x := by
  let z := inner t (U x)
  have he : inner (diff (U x) t z) (diff (U x) t z) = inner x x - z.conj * z := by
    rw [left, right, right, ht, hu.1, symm (U x) t]
    change inner x x - z.conj * z - z.conj * (z - 1 * z) = _
    ext <;> simp <;> grind
  have hn := inner_nonneg (diff (U x) t z)
  rw [he] at hn
  change normSq z ≤ energy x
  simp [Gauss.conj] at hn
  unfold energy normSq
  grind

/-- Ogni ampiezza razionale complessa sulla frontiera è realizzabile. -/
theorem realize (t x : Col n) (ht : inner t t = 1) (z : Gauss)
    (h : normSq z = energy x) :
    ∃ U, Unitary U ∧ inner t (U x) = z := by
  let y := diff t t (1 - z)
  have hy : inner t y = z := by
    unfold y
    rw [right, ht]
    ext <;> simp <;> grind
  have he : inner x x = inner y y := by
    have e : inner y y = inner t y - (1-z).conj * inner t y := left _ _ _ _
    rw [e, hy]
    have r := congrArg Gauss.im (symm x x)
    simp [Gauss.conj] at r
    unfold normSq energy at h
    ext <;> simp [Gauss.conj] <;> grind
  obtain ⟨un, hit, _⟩ := align_spec x y he
  exact ⟨align x y, un, by rw [hit, hy]⟩

theorem attainable_iff (t x : Col n) (ht : inner t t = 1) :
    (∃ U, Unitary U ∧ normSq (inner t (U x)) = energy x) ↔
      ∃ a b : Rat, a*a + b*b = energy x := by
  constructor
  · rintro ⟨U, _, h⟩
    exact ⟨(inner t (U x)).re, (inner t (U x)).im, h⟩
  · rintro ⟨a, b, h⟩
    obtain ⟨U, un, e⟩ := realize t x ht ⟨a,b⟩ h
    exact ⟨U, un, by rw [e]; exact h⟩

private theorem mod_three (a b : Int) (h : (a*a + b*b) % 3 = 0) : a % 3 = 0 := by
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod b] at h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with e|e|e <;> rcases hb with f|f|f <;> rw [e,f] at h <;> omega

private theorem descent (a b c : Int) (hc : 0 < c) (h : a*a + b*b = 3*c*c) : False := by
  have hm : (a*a + b*b) % 3 = 0 := by rw [h, Int.mul_assoc]; omega
  have ha : a = 3 * (a / 3) := by have := mod_three a b hm; omega
  have hb : b = 3 * (b / 3) := by
    have := mod_three b a (by rw [Int.add_comm]; exact hm)
    omega
  have k : c*c = 3*((a/3)*(a/3) + (b/3)*(b/3)) := by
    rw [ha,hb] at h
    grind
  have h3 := mod_three c 0 (by rw [k]; omega)
  have he : c = 3 * (c/3) := by omega
  exact descent (a/3) (b/3) (c/3) (by omega) (by rw [he] at k; grind)
termination_by c.toNat
decreasing_by omega

private theorem clear_den (x : Rat) : x * (↑(x.den : Int) : Rat) = ↑x.num := by
  have hn : (↑(x.den : Int) : Rat) ≠ 0 := by
    intro e
    have := Rat.intCast_inj.mp (show (↑(x.den : Int) : Rat) = ↑(0:Int) from e)
    have := x.den_pos
    omega
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at e
  exact (congrArg (fun r : Rat => r * (↑(x.den : Int) : Rat)) e.symm).trans
    (Rat.div_mul_cancel hn)

theorem no_three_quarters (a b : Rat) : a*a + b*b ≠ 3/4 := by
  intro h
  have hp := Int.natCast_pos.mpr a.den_pos
  have hq := Int.natCast_pos.mpr b.den_pos
  apply descent (2*a.num*b.den) (2*b.num*a.den) ((a.den : Int)*b.den) (Int.mul_pos hp hq)
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, ← clear_den a, ← clear_den b]
  have k : 4*(a*a + b*b) = 3 := by rw [h]; decide +kernel
  grind

/-- Colonna di peso 3/4, completata da (1/2,0) nel settore nascosto restante. -/
def exampleCol : Col 2 := fun i => if i.val = 0 then ⟨1/2,0⟩ else ⟨1/2,1/2⟩

theorem strict_example (t : Col 2) (ht : inner t t = 1)
    (U : Col 2 → Col 2) (hu : Unitary U) :
    normSq (inner t (U exampleCol)) < 3/4 := by
  have h := ceiling t exampleCol ht U hu
  rw [show energy exampleCol = 3/4 by decide +kernel] at h
  have ne : normSq (inner t (U exampleCol)) ≠ 3/4 := no_three_quarters _ _
  grind

/-- Si aumenta il peso p della prima coordinata preservando p + q. -/
private theorem improve (p q : Rat) (hp : 0 < p) (hq : 0 < q) (hl : p < 1) :
    ∃ a b : Rat, a*a*p + b*b*q = p + q ∧ p < a*a*p ∧
      (1/4 ≤ p → p+q = 3/4 → b*b*q ≤ q/4) := by
  let k := 2*(1-p)/(1+p*q)
  have hd : 0 < 1+p*q := by have := Rat.mul_pos hp hq; grind
  have hk : 0 < k := by unfold k; rw [Rat.lt_div_iff hd]; grind
  have he : k*(1+p*q) = 2*(1-p) := Rat.div_mul_cancel (by grind)
  have hi : 1 < 1 + q*k := by have := Rat.mul_pos hq hk; grind
  refine ⟨1 + q*k, 1-k, ?_, ?_, ?_⟩
  · have := congrArg (fun r : Rat => r*q*k) he
    grind
  · have := Rat.mul_lt_mul_of_pos_left hi (show 0 < 1+q*k by grind)
    have h : 1 < (1+q*k)*(1+q*k) := by grind
    simpa only [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right h hp

  · intro hm hs
    have le : k ≤ 3/2 := by
      unfold k
      have hh := Rat.lt_div_iff (a := 3/2) (b := 2*(1-p)) hd
      have := Rat.mul_pos hp hq
      grind
    have ge : 1/2 ≤ k := by
      unfold k
      have hh := Rat.div_lt_iff (a := 2*(1-p)) (c := 1/2) hd
      have := Rat.mul_pos (show 0 < 4-p by grind) hq
      grind
    have h := Rat.mul_nonneg (show 0 ≤ k-1/2 by grind) (show 0 ≤ 3/2-k by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show (1-k)*(1-k) ≤ 1/4 by grind)
      (Rat.le_of_lt hq)
    grind

def target : Col 2 := fun i => if i.val = 0 then 1 else 0

private theorem two (x : Col 2) :
    inner x x = ⟨normSq (x 0) + normSq (x 1),0⟩ := by
  change (x 0).conj * x 0 + ((x 1).conj * x 1 + 0) = _
  ext <;> simp [normSq, Gauss.conj] <;> grind

private theorem read (x : Col 2) : inner target x = x 0 := by
  change (1 : Gauss).conj * x 0 + ((0 : Gauss).conj * x 1 + 0) = _
  ext <;> simp [Gauss.conj] <;> grind

/-- Ogni porta razionale sul qubit accessibile è migliorabile. -/
private theorem better (U : Col 2 → Col 2) (hu : Unitary U) :
    ∃ V, Unitary V ∧ normSq (inner target (U exampleCol)) <
      normSq (inner target (V exampleCol)) ∧
      (1/4 ≤ normSq (inner target (U exampleCol)) →
        3/4 - normSq (inner target (V exampleCol)) ≤
          (3/4 - normSq (inner target (U exampleCol)))/4) := by
  let x := U exampleCol
  let p := normSq (x 0)
  let q := normSq (x 1)
  have he : inner x x = inner exampleCol exampleCol := hu.1 _ _
  have hs : p + q = 3/4 := by
    rw [two x] at he
    exact (congrArg Gauss.re he).trans (by decide +kernel)
  have hl : p < 3/4 := by
    rw [show p = normSq (inner target (U exampleCol)) by rw [read]]
    exact strict_example target (by decide +kernel) U hu
  simp only [read]
  by_cases hp : 0 < p
  · obtain ⟨a,b,eq,h,rate⟩ := improve p q hp (by grind) (by grind)
    let y : Col 2 := fun i => if i.val = 0 then ⟨a,0⟩ * x 0 else ⟨b,0⟩ * x 1
    have e0 : normSq (y 0) = a*a*p := by
      change normSq ((⟨a,0⟩ : Gauss) * x 0) = _
      rw [normSq_mul, show normSq ⟨a,0⟩ = a*a by simp [normSq, Rat.add_zero]]
    have e1 : normSq (y 1) = b*b*q := by
      change normSq ((⟨b,0⟩ : Gauss) * x 1) = _
      rw [normSq_mul, show normSq ⟨b,0⟩ = b*b by simp [normSq, Rat.add_zero]]
    have hy : inner exampleCol exampleCol = inner y y := by
      rw [← he, two x, two y, e0, e1, eq]
    obtain ⟨un, hit, _⟩ := align_spec exampleCol y hy
    refine ⟨align exampleCol y, un, ?_⟩
    rw [hit, e0]
    refine ⟨h, ?_⟩
    intro hm
    have := rate hm hs
    change 3/4 - a*a*p ≤ (3/4 - p)/4
    grind
  · refine ⟨id, ⟨fun _ _ => rfl, fun z => ⟨z,rfl⟩⟩, ?_⟩
    change p < normSq (exampleCol 0) ∧ (1/4 ≤ p → 3/4 - normSq (exampleCol 0) ≤ (3/4-p)/4)
    rw [show normSq (exampleCol 0) = 1/4 by decide +kernel]
    grind

/-- Due rami normalizzati su due qubit. La colonna è scelta dal bit nascosto. -/
def branchZero (i : Fin 2) : Col 2 := if i.val = 0 then target else fun _ => 0
def branchOne (i : Fin 2) : Col 2 :=
  if i.val = 0 then exampleCol else fun j => if j.val = 0 then ⟨1/2,0⟩ else 0

theorem normalized :
    RationalRecovery.signal branchZero branchZero = 1 ∧
    RationalRecovery.signal branchOne branchOne = 1 := by decide +kernel

theorem example_signal (U : Col 2 → Col 2) :
    RationalRecovery.signal branchZero (U ∘ branchOne) = inner target (U exampleCol) := by
  change inner target (U exampleCol) + (inner (fun _ => 0) (U (branchOne 1)) + 0) = _
  have hz (x : Col 2) : inner (fun _ => 0) x = 0 := by
    change (0 : Gauss).conj * x 0 + ((0 : Gauss).conj * x 1 + 0) = _
    ext <;> simp [Gauss.conj] <;> grind
  rw [hz, Gauss.add_zero, Gauss.add_zero]

theorem normalized_no_maximum (U : Col 2 → Col 2) (hu : Unitary U) :
    ∃ V, Unitary V ∧
      normSq (RationalRecovery.signal branchZero (U ∘ branchOne)) <
      normSq (RationalRecovery.signal branchZero (V ∘ branchOne)) := by
  simp only [example_signal]
  obtain ⟨V, un, lt, _⟩ := better U hu
  exact ⟨V, un, lt⟩

/-- Ogni passo scelto riduce di almeno un fattore quattro lo scarto quadratico. -/
theorem approach (k : Nat) :
    ∃ U, Unitary U ∧ 1/4 ≤ normSq (RationalRecovery.signal branchZero (U ∘ branchOne)) ∧
      3/4 - normSq (RationalRecovery.signal branchZero (U ∘ branchOne)) ≤
        1/2 * (1/4)^k := by
  simp only [example_signal]
  induction k with
  | zero =>
    refine ⟨id, ⟨fun _ _ => rfl, fun z => ⟨z,rfl⟩⟩, ?_⟩
    decide +kernel
  | succ k ih =>
    obtain ⟨U, hu, lo, gap⟩ := ih
    obtain ⟨V, hv, lt, rate⟩ := better U hu
    refine ⟨V, hv, by grind, ?_⟩
    rw [Rat.pow_succ]
    have := rate lo
    grind

end Universe.AccessCeiling
