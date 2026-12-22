/-
Due rami entangled. Il taglio razionale del supremo si descrive senza
numeri reali. Ogni soglia al di sotto del taglio ammette una porta migliore.
-/
import Universe.VisibilityBounds

namespace Universe.VisibilityCut

open Universe.Ring Universe.LocalRecovery Universe.RationalRecovery Universe.VisibilityBounds

def u (i : Fin 2) : Col 2 := fun j => if i = j then ⟨1/2,1/2⟩ else 0
def v (i : Fin 2) : Col 2 := fun j =>
  if i ≠ j then 0 else if i.val = 0 then ⟨1/3,0⟩ else ⟨2/3,2/3⟩

theorem normalized : signal u u = 1 ∧ signal v v = 1 := by decide +kernel

def visibilitySq (W : Matrix 2) := normSq (signal u (act W ∘ v))
def score (q : Rat) := (9/2) * (q - 1/2)
def Below (q : Rat) := score q < 0 ∨ score q * score q < 2

private theorem even_root (a : Int) (h : (a*a) % 2 = 0) : a = 2*(a/2) := by
  rw [Int.mul_emod] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with e|e <;> rw [e] at h <;> omega

private theorem descent (a b : Int) (hb : 0 < b) (h : a*a = 2*b*b) : False := by
  have ha := even_root a (by rw [h, Int.mul_assoc]; omega)
  have he : b*b = 2*((a/2)*(a/2)) := by rw [ha] at h; grind
  have h2 := even_root b (by rw [he]; omega)
  exact descent (a/2) (b/2) (by omega) (by rw [h2] at he; grind)
termination_by b.toNat
decreasing_by omega

/-- Nessun razionale ha quadrato 2. -/
theorem irrational (r : Rat) : r*r ≠ 2 := by
  intro h
  have hp := Int.natCast_pos.mpr r.den_pos
  have hn : (↑(r.den : Int) : Rat) ≠ 0 := by
    intro e
    have := Rat.intCast_inj.mp (show (↑(r.den : Int) : Rat) = ↑(0:Int) from e)
    omega
  have e := r.num_divInt_den
  rw [Rat.divInt_eq_div] at e
  have hh : r * (↑(r.den : Int) : Rat) = ↑r.num := by
    exact (congrArg (fun x : Rat => x * (↑(r.den : Int) : Rat)) e.symm).trans
      (Rat.div_mul_cancel hn)
  apply descent r.num r.den hp
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, ← hh]
  grind

private theorem ip (x y : Col 2) :
    inner x y = (x 0).conj * y 0 + ((x 1).conj * y 1 + 0) := rfl

private theorem col (W : Matrix 2) (h : Unitary (act W)) (j : Fin 2) :
    normSq (W 0 j) + normSq (W 1 j) = 1 := by
  let e : Col 2 := fun i => if i = j then 1 else 0
  have he (i : Fin 2) : act W e i = W i j := by
    change W i 0 * e 0 + (W i 1 * e 1 + 0) = _
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> simp [e, Gauss.mul_zero, Gauss.mul_one,
      Gauss.add_zero, Gauss.zero_add]
  have hi : inner e e = 1 := (show ∀ k : Fin 2,
      inner (fun i => if i = k then 1 else 0) (fun i => if i = k then 1 else 0) = 1
      by decide +kernel) j
  have hx := (h.1 e e).trans hi
  rw [ip, he, he] at hx
  have hr := congrArg Gauss.re hx
  simp [Gauss.conj, normSq] at hr ⊢
  grind

private theorem formula (W : Matrix 2) :
    visibilitySq W = normSq (W 0 0 * ⟨1/6,-1/6⟩ + W 1 1 * ⟨2/3,0⟩) := by
  unfold visibilitySq
  rw [← state_signal]
  let G := cross (branches u v)
  change normSq (W 0 0 * G 0 0 + (W 0 1 * G 0 1 + 0) +
    (W 1 0 * G 1 0 + (W 1 1 * G 1 1 + 0) + 0)) = _
  rw [show G 0 0 = ⟨1/6,-1/6⟩ by decide +kernel, show G 0 1 = 0 by decide +kernel,
    show G 1 0 = 0 by decide +kernel, show G 1 1 = ⟨2/3,0⟩ by decide +kernel]
  simp only [Gauss.mul_zero, Gauss.add_zero, Gauss.zero_add]

private theorem constraint (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) :
    Below (normSq (a * ⟨1/6,-1/6⟩ + b * ⟨2/3,0⟩)) := by
  let z := a * (⟨1,-1⟩ : Gauss) * b.conj
  have h : normSq z ≤ 2 := by
    unfold z
    rw [normSq_mul, normSq_mul, show normSq ⟨1,-1⟩ = 2 by decide +kernel,
      show normSq b.conj = normSq b by simp [normSq, Gauss.conj]; grind]
    have := Rat.mul_le_mul_of_nonneg_right ha (normSq_nonneg b)
    grind
  have him : 0 ≤ z.im*z.im := by
    have := normSq_nonneg ⟨z.im,0⟩
    simp [normSq] at this
    grind
  have hz : z.re*z.re < 2 := by
    have := irrational z.re
    unfold normSq at h
    grind
  let r := score (normSq (a * ⟨1/6,-1/6⟩ + b * ⟨2/3,0⟩))
  have hr : r ≤ z.re := by
    unfold r z score
    simp [normSq, Gauss.conj] at ha hb ⊢
    grind
  change r < 0 ∨ r*r < 2
  by_cases hn : r < 0
  · exact Or.inl hn
  have := Rat.mul_nonneg (show 0 ≤ z.re-r by grind) (show 0 ≤ z.re+r by grind)
  exact Or.inr (by grind)

theorem strict (W : Matrix 2) (h : Unitary (act W)) : Below (visibilitySq W) := by
  rw [formula]
  exact constraint _ _ (by have := col W h 0; have := normSq_nonneg (W 1 0); grind)
    (by have := col W h 1; have := normSq_nonneg (W 0 1); grind)

def phase (t : Rat) : Gauss := ⟨(1-t*t)/(1+t*t), 2*t/(1+t*t)⟩

private theorem denom (t : Rat) : 0 < 1+t*t := by
  have := normSq_nonneg ⟨t,0⟩
  simp [normSq] at this
  grind

private theorem circle (t : Rat) : normSq (phase t) = 1 := by
  have hn := Rat.ne_of_gt (denom t)
  have hx : (phase t).re * (1+t*t) = 1-t*t := Rat.div_mul_cancel hn
  have hy : (phase t).im * (1+t*t) = 2*t := Rat.div_mul_cancel hn
  have he : normSq (phase t) * (1+t*t) * (1+t*t) = 1 * (1+t*t) * (1+t*t) := by
    calc
      _ = ((phase t).re * (1+t*t))*((phase t).re * (1+t*t)) +
          ((phase t).im * (1+t*t))*((phase t).im * (1+t*t)) := by unfold normSq; grind
      _ = _ := by rw [hx, hy]; grind
  have inv := Rat.mul_inv_cancel _ hn
  have cancel (a : Rat) : a * (1+t*t) * (1+t*t) * (1+t*t)⁻¹ * (1+t*t)⁻¹ = a := by
    rw [Rat.mul_assoc (a * _), inv, Rat.mul_one, Rat.mul_assoc, inv, Rat.mul_one]
  exact (cancel _).symm.trans (by rw [he]; exact cancel 1)

def gate (t : Rat) : Matrix 2 := fun i j =>
  if i ≠ j then 0 else if i.val = 0 then phase t else 1

private theorem action (t : Rat) (x : Col 2) :
    act (gate t) x 0 = phase t * x 0 ∧ act (gate t) x 1 = x 1 := by
  change phase t * x 0 + (0 * x 1 + 0) = _ ∧ 0 * x 0 + (1 * x 1 + 0) = _
  simp only [Gauss.one_mul, Gauss.zero_mul, Gauss.add_zero, Gauss.zero_add, and_self]

theorem gate_unitary (t : Rat) : Unitary (act (gate t)) := by
  have h := circle t
  unfold normSq at h
  constructor
  · intro x y
    rw [ip, ip, (action t x).1, (action t x).2, (action t y).1, (action t y).2]
    ext <;> simp [Gauss.conj] <;> grind
  · intro y
    let x : Col 2 := fun i => if i.val = 0 then (phase t).conj * y 0 else y 1
    refine ⟨x, ?_⟩
    funext j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · rw [(action t x).1]
      change phase t * ((phase t).conj * y 0) = _
      have he : phase t * (phase t).conj = 1 := by ext <;> simp [Gauss.conj] <;> grind
      rw [← Gauss.mul_assoc, he, Gauss.one_mul]
    · exact (action t x).2

private theorem value (t : Rat) :
    score (visibilitySq (gate t)) = (phase t).re + (phase t).im := by
  rw [formula]
  change score (normSq (phase t * ⟨1/6,-1/6⟩ + 1 * ⟨2/3,0⟩)) = _
  have h := circle t
  simp [score, normSq] at h ⊢
  grind

def parameter (q : Rat) := if score q ≤ 1 then 1/3 else score q - 1

theorem beat (q : Rat) (h : Below q) : q < visibilitySq (gate (parameter q)) := by
  suffices score q < score (visibilitySq (gate (parameter q))) by unfold score at this; grind
  rw [value]
  unfold parameter
  split
  · rw [show (phase (1/3)).re + (phase (1/3)).im = 7/5 by decide +kernel]
    grind
  · rename_i hn
    let t := score q - 1
    have ht : 0 < t := by unfold t; grind
    have hr : 0 < 2-score q*score q := by unfold Below at h; grind
    have hp := Rat.mul_pos ht hr
    have hd := denom t
    have hx : (phase t).re * (1+t*t) = 1-t*t := Rat.div_mul_cancel (by grind)
    have hy : (phase t).im * (1+t*t) = 2*t := Rat.div_mul_cancel (by grind)
    have he : ((phase t).re + (phase t).im - score q) * (1+t*t) =
        t * (2-score q*score q) := by
      calc
        _ = (phase t).re * (1+t*t) + (phase t).im * (1+t*t) - score q * (1+t*t) := by grind
        _ = _ := by rw [hx, hy]; unfold t; grind
    apply Classical.byContradiction
    intro hb
    have := Rat.mul_nonneg (show 0 ≤ score q - ((phase t).re + (phase t).im) by grind)
      (show 0 ≤ 1+t*t by grind)
    grind

theorem cut (q : Rat) :
    (∃ W, Unitary (act W) ∧ q < visibilitySq W) ↔ Below q := by
  constructor
  · rintro ⟨W, h, hq⟩
    have hr : score q < score (visibilitySq W) := by unfold score; grind
    have hs := strict W h
    unfold Below at hs ⊢
    by_cases hn : score q < 0
    · exact Or.inl hn
    have := Rat.mul_pos (show 0 < score (visibilitySq W) - score q by grind)
      (show 0 < score (visibilitySq W) + score q by grind)
    grind
  · exact fun h => ⟨_, gate_unitary (parameter q), beat q h⟩

theorem no_maximum (W : Matrix 2) (h : Unitary (act W)) :
    ∃ U, Unitary (act U) ∧ visibilitySq W < visibilitySq U :=
  (cut _).mpr (strict W h)

end Universe.VisibilityCut
