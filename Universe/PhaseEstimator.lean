/-
Stimatore a due quadrature. Con guadagno noto e non nullo, la legge
esatta di due liste di prove indipendenti dà il rischio quadratico.
-/
import Universe.FiniteIdentifiability

namespace Universe.PhaseEstimator

open Universe.Ring Universe.JointReaders Universe.ReaderIndependence
open Universe.FiniteIdentifiability (coin coin_nonneg run run_nonneg moments score sum_add sum_const)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)

def axisLaw (a : Rat) (n : Nat) : List Bool → Rat :=
  run (fun _ : Unit => coin a) (List.replicate n ())

def outcomes (n : Nat) := words [false, true] n

def centered (a : Rat) (n : Nat) (o : List Bool) : Rat :=
  score o - n * a

theorem axis_total (a : Rat) (n : Nat) : sum (outcomes n) (axisLaw a n) = 1 := by
  have h := (moments (fun _ : Unit => a) (List.replicate n ())).1
  simpa [List.length_replicate, outcomes, axisLaw] using h

theorem axis_second (a : Rat) (n : Nat) :
    sum (outcomes n) (fun o => axisLaw a n o * (centered a n o * centered a n o)) =
      n * (1 - a*a) := by
  have h := (moments (fun _ : Unit => a) (List.replicate n ())).2.2
  simpa [List.length_replicate, sum_const, centered, outcomes, axisLaw] using h

def joint (a b : Rat) (n : Nat) (o : List Bool × List Bool) : Rat :=
  axisLaw a n o.1 * axisLaw b n o.2

def signalError (a b : Rat) (n : Nat) (o : List Bool × List Bool) : Rat :=
  centered a n o.1 * centered a n o.1 + centered b n o.2 * centered b n o.2

/-- Expected squared error of the unnormalized complex score. -/
theorem joint_second (a b : Rat) (n : Nat) :
    sum (pairs (outcomes n) (outcomes n)) (fun o => joint a b n o * signalError a b n o) =
      n * (2 - (a*a + b*b)) := by
  rw [sum_congr _ _ (fun o =>
      (axisLaw a n o.1 * (centered a n o.1 * centered a n o.1)) * axisLaw b n o.2 +
      axisLaw a n o.1 * (axisLaw b n o.2 * (centered b n o.2 * centered b n o.2)))
    (by intro o _; simp only [joint, signalError]; grind), sum_add, sum_pairs, sum_pairs]
  change (sum (outcomes n) (fun x => sum (outcomes n) (fun y =>
      (axisLaw a n x * (centered a n x * centered a n x)) * axisLaw b n y))) +
    (sum (outcomes n) (fun x => sum (outcomes n) (fun y =>
      axisLaw a n x * (axisLaw b n y * (centered b n y * centered b n y))))) = _
  rw [sum_product, sum_product, axis_second, axis_total, axis_total, axis_second]
  grind

/-- The actual phase estimate, using the calibrated complex gain. -/
def estimate (g : Gauss) (n : Nat) (o : List Bool × List Bool) : Gauss :=
  (⟨score o.1, score o.2⟩ : Gauss) * g.conj *
    ⟨((n : Rat) * normSq g)⁻¹, 0⟩

private theorem scale_error (g z : Gauss) (n : Nat) (o : List Bool × List Bool)
    (hg : normSq g ≠ 0) (hn : (n : Rat) ≠ 0) :
    ((n : Rat) * n * normSq g) * normSq (estimate g n o - z) =
      signalError (g*z).re (g*z).im n o := by
  let v := normSq g
  let t := (n : Rat) * v
  have ht : t ≠ 0 := by
    dsimp [t, v]
    intro h
    exact (Rat.mul_eq_zero.mp h).elim hn hg
  have hi := Rat.mul_inv_cancel _ ht
  have hV : v = g.re*g.re + g.im*g.im := rfl
  change _ * normSq ((⟨score o.1, score o.2⟩ : Gauss) * g.conj * ⟨t⁻¹, 0⟩ - z) = _
  rw [← show v = normSq g from rfl]
  simp only [normSq, Gauss.re_sub, Gauss.im_sub, Gauss.conj, Gauss.re_mul, Gauss.im_mul,
    signalError, centered]
  have hid : (n : Rat) * v * t⁻¹ = 1 := hi
  generalize (score o.1) = X
  generalize (score o.2) = Y
  -- Multiply out after introducing the calibrated scalar.
  generalize t⁻¹ = inv at hid ⊢
  grind

/-- Exact scaled mean square risk. This formulation retains rational arithmetic
and applies to any unit phase with nonzero calibrated gain and n > 0. -/
theorem phase_risk_scaled (g z : Gauss) (n : Nat)
    (hg : normSq g ≠ 0) (hn : (n : Rat) ≠ 0) (hz : normSq z = 1) :
    let a := (g*z).re
    let b := (g*z).im
    ((n : Rat) * n * normSq g) *
        sum (pairs (outcomes n) (outcomes n))
          (fun o => joint a b n o * normSq (estimate g n o - z)) =
      n * (2 - normSq g) := by
  intro a b
  rw [← sum_mul]
  have h := joint_second a b n
  have e : a*a + b*b = normSq g := by
    change normSq (g*z) = normSq g
    rw [normSq_mul, hz, Rat.mul_one]
  rw [e] at h
  rw [← h]
  apply sum_congr
  intro o _
  have s := scale_error g z n o hg hn
  change ((n : Rat) * n * normSq g) * normSq (estimate g n o - z) = signalError a b n o at s
  rw [← s]
  grind

private theorem unscale (N V R : Rat) (hN : N ≠ 0) (hV : V ≠ 0)
    (h : N * N * V * R = N * (2 - V)) : R = (2 - V) / (N * V) := by
  have t0 : N * V ≠ 0 := by
    intro e
    exact (Rat.mul_eq_zero.mp e).elim hN hV
  have hi := Rat.mul_inv_cancel _ t0
  have hn := Rat.mul_inv_cancel _ hN
  rw [Rat.div_def]
  have e : (N * N * V * R) * (N * V)⁻¹ * N⁻¹ = R := by
    calc
      _ = ((N * V) * (N * V)⁻¹) * (N * N⁻¹) * R := by grind
      _ = _ := by rw [hi, hn]; grind
  rw [h] at e
  have ee : N * (2-V) * (N*V)⁻¹ * N⁻¹ = (N*N⁻¹) * ((2-V)*(N*V)⁻¹) := by grind
  rw [ee, hn, Rat.one_mul] at e
  exact e.symm

/-- Mean squared error of the actual calibrated estimator, with n copies of
each quadrature, computed over their product law. -/
theorem phase_risk (g z : Gauss) (n : Nat)
    (hg : normSq g ≠ 0) (hn : (n : Rat) ≠ 0) (hz : normSq z = 1) :
    sum (pairs (outcomes n) (outcomes n)) (fun o =>
      joint (g*z).re (g*z).im n o * normSq (estimate g n o - z)) =
      (2 - normSq g) / ((n : Rat) * normSq g) :=
  unscale n (normSq g) _ hn hg (phase_risk_scaled g z n hg hn hz)

/-- Markov's inequality for the squared estimation error, with no division. -/
theorem phase_tail (g z : Gauss) (n : Nat)
    (hg : normSq g ≠ 0) (hV : normSq g ≤ 1) (hn : (n : Rat) ≠ 0)
    (hz : normSq z = 1) (δ2 : Rat) :
    let a := (g*z).re
    let b := (g*z).im
    ((n : Rat) * n * normSq g) * δ2 *
      sum (pairs (outcomes n) (outcomes n)) (fun o =>
        if δ2 ≤ normSq (estimate g n o - z) then joint a b n o else 0) ≤
      n * (2 - normSq g) := by
  intro a b
  have h := phase_risk_scaled g z n hg hn hz
  change ((n : Rat) * n * normSq g) * sum _ (fun o =>
        joint a b n o * normSq (estimate g n o - z)) = _ at h
  rw [← h]
  have hnn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  have hs : 0 ≤ (n : Rat) * n * normSq g :=
    Rat.mul_nonneg (Rat.mul_nonneg hnn hnn) (normSq_nonneg g)
  have he : a*a + b*b = normSq g := by
    change normSq (g*z) = normSq g
    rw [normSq_mul, hz, Rat.mul_one]
  have ha : a*a ≤ 1 := by have := sq_nonneg b; grind
  have hb : b*b ≤ 1 := by have := sq_nonneg a; grind
  have p0 (o : List Bool × List Bool) : 0 ≤ joint a b n o :=
    Rat.mul_nonneg (run_nonneg _ (fun _ o => coin_nonneg ha o) _ _)
      (run_nonneg _ (fun _ o => coin_nonneg hb o) _ _)
  have bound : δ2 * sum (pairs (outcomes n) (outcomes n)) (fun o =>
        if δ2 ≤ normSq (estimate g n o - z) then joint a b n o else 0) ≤
      sum (pairs (outcomes n) (outcomes n)) (fun o =>
        joint a b n o * normSq (estimate g n o - z)) := by
    rw [← sum_mul]
    apply sum_le
    intro o _
    split
    · rename_i hδ
      have := Rat.mul_le_mul_of_nonneg_right hδ (p0 o)
      grind
    · have := Rat.mul_nonneg (p0 o) (normSq_nonneg (estimate g n o - z))
      grind
  have := Rat.mul_le_mul_of_nonneg_left bound hs
  grind

end Universe.PhaseEstimator
