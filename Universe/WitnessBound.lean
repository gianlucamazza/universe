/-
Grandezza dimostrata dei testimoni, con due parole accessibili.

Per una matrice incrociata 2×2 con entrate in `ℤ[i]/g` e numeratori limitati da
`H`, e per una precisione `N`, si costruiscono un certificato e una porta i cui
numeri sono tutti rapporti di interi limitati da un monomio esplicito in `g`,
`H`, `N`. Il certificato costa al più `F + 2σ + 2/N` con `σ² ≤ D`; la porta
guadagna almeno `r²` con `D < (ρ + 1/N)²` e `F + 2ρ < (r + 1/N)²`. Le radici
sono sostituite da radici intere di `Nat.sqrt`, non dal separatore di quadrati.
-/
import Universe.CertificateCut

namespace Universe.WitnessBound

open Universe.Ring Universe.LocalRecovery Universe.RationalRecovery Universe.VisibilityBounds
open Universe.VisibilityOptimum Universe.RationalCut Universe.CertificateCut

/-- `x = p/q` con `p`, `q` interi, `|p| ≤ B` e `0 < q ≤ B`. -/
def Height (B : Int) (x : Rat) : Prop :=
  ∃ p q : Int, 0 < q ∧ x * q = p ∧ -B ≤ p ∧ p ≤ B ∧ q ≤ B

/-- `z ∈ ℤ[i]/κ` con le due coordinate del numeratore limitate da `B`. -/
def Lattice (κ B : Int) (z : Gauss) : Prop :=
  ∃ p q : Int, z.re * κ = p ∧ z.im * κ = q ∧ -B ≤ p ∧ p ≤ B ∧ -B ≤ q ∧ q ≤ B

/-- La frazione ridotta non è più grande di una qualunque rappresentazione. -/
theorem height_reduced {B : Int} {x : Rat} (h : Height B x) :
    (x.num.natAbs : Int) ≤ B ∧ (x.den : Int) ≤ B := by
  obtain ⟨p, q, hq, e, lo, hi, qb⟩ := h
  have k : x.num * q = p * (x.den : Int) := by
    have a : x * (x.den : Rat) = x.num := by
      have d0 : ((x.den : Int) : Rat) ≠ 0 := by
        have := x.den_nz
        exact_mod_cast this
      have r := Rat.div_mul_cancel (a := (x.num : Rat)) d0
      rw [← Rat.divInt_eq_div, Rat.num_divInt_den] at r
      exact_mod_cast r
    have b : (x.num : Rat) * q = (p : Rat) * (x.den : Rat) := by
      rw [← a, ← e]
      grind
    exact_mod_cast b
  have red : x.den.Coprime x.num.natAbs := x.reduced.symm
  have dq : x.den ∣ q.natAbs := by
    apply Nat.Coprime.dvd_of_dvd_mul_left red
    refine ⟨p.natAbs, ?_⟩
    have := congrArg Int.natAbs k
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [this, Nat.mul_comm]
  have np : x.num.natAbs ∣ p.natAbs := by
    apply Nat.Coprime.dvd_of_dvd_mul_right x.reduced
    refine ⟨q.natAbs, ?_⟩
    have := congrArg Int.natAbs k
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this.symm
  constructor
  · by_cases p0 : p = 0
    · rw [p0] at np
      have z : x.num = 0 := by
        rw [p0, Int.zero_mul] at k
        rcases Int.mul_eq_zero.mp k with h | h
        · exact h
        · omega
      rw [z]
      omega
    · have := Nat.le_of_dvd (by omega) np
      omega
  · have := Nat.le_of_dvd (by omega) dq
    omega

private theorem prod_bound {p p' B B' : Int} (h1 : -B ≤ p) (h2 : p ≤ B) (h3 : -B' ≤ p')
    (h4 : p' ≤ B') : -(B * B') ≤ p * p' ∧ p * p' ≤ B * B' := by
  have a := Int.mul_nonneg (show 0 ≤ B - p by omega) (show 0 ≤ B' + p' by omega)
  have b := Int.mul_nonneg (show 0 ≤ B + p by omega) (show 0 ≤ B' - p' by omega)
  have c := Int.mul_nonneg (show 0 ≤ B + p by omega) (show 0 ≤ B' + p' by omega)
  have d := Int.mul_nonneg (show 0 ≤ B - p by omega) (show 0 ≤ B' - p' by omega)
  constructor <;> grind

private theorem isq (p : Int) : 0 ≤ p * p := by
  rcases Int.le_total 0 p with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem le_of_sq {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := Int.mul_nonneg (show 0 ≤ a - b - 1 by omega) (show 0 ≤ a + b + 1 by omega)
  grind

private theorem grow {a x : Int} (ha : 0 ≤ a) (hx : 1 ≤ x) : a ≤ a * x := by
  have := Int.mul_nonneg ha (show 0 ≤ x - 1 by omega)
  grind

private theorem one_le_mul {x y : Int} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y := by
  have := Int.mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ y - 1 by omega)
  grind

/-- Radice intera: `m² ≤ n < (m + 1)²`. -/
theorem root (n : Int) (h : 0 ≤ n) : ∃ m : Int, 0 ≤ m ∧ m * m ≤ n ∧ n < (m + 1) * (m + 1) := by
  refine ⟨(Nat.sqrt n.toNat : Nat), by omega, ?_, ?_⟩
  · have := Nat.sqrt_le n.toNat
    have e : ((Nat.sqrt n.toNat * Nat.sqrt n.toNat : Nat) : Int) ≤ (n.toNat : Int) := by
      exact_mod_cast this
    rw [Int.toNat_of_nonneg h] at e
    exact_mod_cast e
  · have := Nat.lt_succ_sqrt n.toNat
    have e : (n.toNat : Int) < ((Nat.succ (Nat.sqrt n.toNat) * Nat.succ (Nat.sqrt n.toNat) : Nat) : Int) := by
      exact_mod_cast this
    rw [Int.toNat_of_nonneg h] at e
    exact_mod_cast e

/-! Chiusura del reticolo. -/

theorem Lattice.mono {κ B B' : Int} {z : Gauss} (h : Lattice κ B z) (le : B ≤ B') :
    Lattice κ B' z := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := h
  exact ⟨p, q, hp, hq, by omega, by omega, by omega, by omega⟩

theorem Lattice.cast {κ κ' B : Int} {z : Gauss} (h : Lattice κ B z) (e : κ = κ') :
    Lattice κ' B z := e ▸ h

theorem Lattice.mul {κ κ' B B' : Int} {z w : Gauss} (hz : Lattice κ B z) (hw : Lattice κ' B' w) :
    Lattice (κ * κ') (2 * (B * B')) (z * w) := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := hz
  obtain ⟨p', q', hp', hq', a', b', c', d'⟩ := hw
  have x1 := prod_bound a b a' b'
  have x2 := prod_bound c d c' d'
  have x3 := prod_bound a b c' d'
  have x4 := prod_bound c d a' b'
  refine ⟨p * p' - q * q', p * q' + q * p', ?_, ?_, by omega, by omega, by omega, by omega⟩
  · simp only [Gauss.re_mul, Rat.intCast_mul, Rat.intCast_sub]
    rw [← hp, ← hq, ← hp', ← hq']
    grind
  · simp only [Gauss.im_mul, Rat.intCast_mul, Rat.intCast_add]
    rw [← hp, ← hq, ← hp', ← hq']
    grind

theorem Lattice.add {κ B B' : Int} {z w : Gauss} (hz : Lattice κ B z) (hw : Lattice κ B' w) :
    Lattice κ (B + B') (z + w) := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := hz
  obtain ⟨p', q', hp', hq', a', b', c', d'⟩ := hw
  refine ⟨p + p', q + q', ?_, ?_, by omega, by omega, by omega, by omega⟩
  · simp only [Gauss.re_add, Rat.intCast_add]
    rw [← hp, ← hp']
    grind
  · simp only [Gauss.im_add, Rat.intCast_add]
    rw [← hq, ← hq']
    grind

theorem Lattice.neg {κ B : Int} {z : Gauss} (hz : Lattice κ B z) : Lattice κ B (-z) := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := hz
  refine ⟨-p, -q, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · simp only [Gauss.re_neg, Rat.intCast_neg]
    rw [← hp]
    grind
  · simp only [Gauss.im_neg, Rat.intCast_neg]
    rw [← hq]
    grind

theorem Lattice.sub {κ B B' : Int} {z w : Gauss} (hz : Lattice κ B z) (hw : Lattice κ B' w) :
    Lattice κ (B + B') (z - w) := by
  have e : z - w = z + -w := by ext <;> simp <;> grind
  rw [e]
  exact hz.add hw.neg

theorem Lattice.conj {κ B : Int} {z : Gauss} (hz : Lattice κ B z) : Lattice κ B z.conj := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := hz
  refine ⟨p, -q, hp, ?_, by omega, by omega, by omega, by omega⟩
  simp only [Gauss.conj, Rat.intCast_neg]
  rw [← hq]
  grind

theorem Lattice.rescale {κ B k : Int} {z : Gauss} (hz : Lattice κ B z) (hk : 0 ≤ k) :
    Lattice (κ * k) (B * k) z := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := hz
  have x1 := Int.mul_nonneg (show 0 ≤ B - p by omega) hk
  have x2 := Int.mul_nonneg (show 0 ≤ B + p by omega) hk
  have x3 := Int.mul_nonneg (show 0 ≤ B - q by omega) hk
  have x4 := Int.mul_nonneg (show 0 ≤ B + q by omega) hk
  refine ⟨p * k, q * k, ?_, ?_, by grind, by grind, by grind, by grind⟩
  · simp only [Rat.intCast_mul]
    rw [← hp]
    grind
  · simp only [Rat.intCast_mul]
    rw [← hq]
    grind

theorem Lattice.height {κ b B : Int} {z : Gauss} (hz : Lattice κ b z) (pos : 0 < κ)
    (hκ : κ ≤ B) (hb : b ≤ B) : Height B z.re ∧ Height B z.im := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := hz
  exact ⟨⟨p, κ, pos, hp, by omega, by omega, hκ⟩, ⟨q, κ, pos, hq, by omega, by omega, hκ⟩⟩

/-! Dati interi della matrice. -/

private theorem cast_pos {k : Int} (h : 0 < k) : (0 : Rat) < k := Rat.intCast_pos.mpr h

theorem det_lattice {G : Matrix 2} {g H : Int} (ent : ∀ i j, Lattice g H (G i j)) :
    Lattice (g * g) (4 * (H * H)) (det G) :=
  (((ent 0 0).mul (ent 1 1)).sub ((ent 0 1).mul (ent 1 0))).mono (by grind)

theorem cofactor_lattice {G : Matrix 2} {g H : Int} (ent : ∀ i j, Lattice g H (G i j))
    (i j : Fin 2) : Lattice g H (cofactor G i j) := by
  unfold cofactor
  split
  · exact ent _ _
  · exact (ent _ _).neg

private theorem normSq_lattice {κ B : Int} {z : Gauss} (h : Lattice κ B z) :
    ∃ f : Int, normSq z * (κ * κ) = f ∧ 0 ≤ f ∧ f ≤ 2 * (B * B) := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := h
  have x1 := prod_bound a b a b
  have x2 := prod_bound c d c d
  have y1 := isq p
  have y2 := isq q
  refine ⟨p * p + q * q, ?_, by omega, by omega⟩
  simp only [normSq, Rat.intCast_mul, Rat.intCast_add]
  rw [← hp, ← hq]
  grind

theorem frobenius_lattice {G : Matrix 2} {g H : Int} (ent : ∀ i j, Lattice g H (G i j)) :
    ∃ f : Int, frobenius G * (g * g) = f ∧ 0 ≤ f ∧ f ≤ 8 * (H * H) := by
  obtain ⟨f0, e0, a0, b0⟩ := normSq_lattice (ent 0 0)
  obtain ⟨f1, e1, a1, b1⟩ := normSq_lattice (ent 0 1)
  obtain ⟨f2, e2, a2, b2⟩ := normSq_lattice (ent 1 0)
  obtain ⟨f3, e3, a3, b3⟩ := normSq_lattice (ent 1 1)
  refine ⟨f0 + f1 + f2 + f3, ?_, by omega, by omega⟩
  simp only [frobenius, Rat.intCast_add]
  rw [← e0, ← e1, ← e2, ← e3]
  grind

/-- Il monomio che limita ogni numero del certificato. -/
def certificateBound (g H N : Int) : Int := 137 * (g * g * g * g) * (H * H * H * H) * (N * N)

/-- Il costo dei quattro termini, come in `Universe.CertificateCut.certificate`. -/
theorem terms_cost (G : Matrix 2) (s : Rat) (hs : 0 < s) (h : detNorm G ≤ s * s) :
    cost Term.x (terms G s hs) * cost Term.y (terms G s hs) ≤ frobenius G + 2 * s := by
  rw [cost_x, cost_y]
  have pos := CertificateCut.scale_pos G s hs
  have k := Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)
  have f := frobenius_nonneg G
  have le : (CertificateCut.scale G s)⁻¹ * (2 * detNorm G + s * frobenius G) ≤ (CertificateCut.scale G s)⁻¹ * CertificateCut.scale G s :=
    Rat.mul_le_mul_of_nonneg_left (by unfold CertificateCut.scale; grind)
      (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [k] at le
  have := Rat.mul_le_mul_of_nonneg_left le (show 0 ≤ frobenius G + 2 * s by grind)
  grind

private theorem mono_le {c c' a x : Int} (ha : 0 ≤ a) (hx : 1 ≤ x) (hc : 0 ≤ c) (le : c ≤ c') :
    c * a ≤ c' * (a * x) := by
  have h1 := Int.mul_nonneg ha (show 0 ≤ x - 1 by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ c' - c by omega) ha
  have h3 := Int.mul_nonneg (show 0 ≤ c' by omega) h1
  grind

private theorem div_cast (a k : Int) (hk : 0 < k) : ((a : Rat) / (k : Rat)) * (k : Rat) = a :=
  Rat.div_mul_cancel (Rat.ne_of_gt (cast_pos hk))

private theorem basis_lattice (l i : Fin 2) : Lattice 1 1 (basis l i) := by
  unfold basis
  split
  · exact ⟨1, 0, by simp, by simp, by omega, by omega, by omega, by omega⟩
  · exact ⟨0, 0, by simp, by simp, by omega, by omega, by omega, by omega⟩

/-- **Certificato piccolo.** Per ogni precisione `N` c'è un certificato di costo
al più `F + 2σ + 2/N`, con `σ² ≤ D`, i cui numeri sono rapporti di interi
limitati da `137 g⁴ H⁴ N²`. -/
theorem small_certificate (G : Matrix 2) (g H N : Int) (hg : 0 < g) (hH : 0 < H) (hN : 0 < N)
    (ent : ∀ i j, Lattice g H (G i j)) :
    ∃ (σ : Rat) (ts : List (Term 2)), 0 ≤ σ ∧ σ * σ ≤ detNorm G ∧ cross ts = G ∧
      cost Term.x ts * cost Term.y ts ≤ frobenius G + 2 * σ + 2 / (N : Rat) ∧
      ∀ t ∈ ts, Height (certificateBound g H N) t.d ∧
        ∀ i, (Height (certificateBound g H N) (t.x i).re ∧
          Height (certificateBound g H N) (t.x i).im) ∧
          Height (certificateBound g H N) (t.y i).re ∧
          Height (certificateBound g H N) (t.y i).im := by
  obtain ⟨d, hd, d0, db⟩ := normSq_lattice (det_lattice ent)
  change detNorm G * _ = _ at hd
  obtain ⟨f, hf, f0, fb⟩ := frobenius_lattice ent
  obtain ⟨m, m0, mlo, mhi⟩ := root (N * N * d) (Int.mul_nonneg (isq N) d0)
  have gg : 1 ≤ g * g := one_le_mul hg hg
  have g4 : 1 ≤ g * g * (g * g) := one_le_mul gg gg
  have hh : 1 ≤ H * H := one_le_mul hH hH
  have h4 : 1 ≤ H * H * (H * H) := one_le_mul hh hh
  have nn : 1 ≤ N * N := one_le_mul hN hN
  have hhn : 1 ≤ H * H * N := one_le_mul hh hN
  have kpos : 0 < g * g * N := one_le_mul gg hN
  -- la radice è limitata da `6 H² N`
  have mb : m ≤ 6 * (H * H * N) := by
    apply le_of_sq (by omega)
    have a := Int.mul_le_mul_of_nonneg_left db (isq N)
    have b := Int.mul_nonneg (isq N) (show 0 ≤ H * H * (H * H) by omega)
    grind
  let σ : Rat := (m : Rat) / ((g * g * N : Int) : Rat)
  let s : Rat := ((m + 1 : Int) : Rat) / ((g * g * N : Int) : Rat)
  have hσ : σ * ((g * g * N : Int) : Rat) = m := div_cast _ _ kpos
  have hs : s * ((g * g * N : Int) : Rat) = (m + 1 : Int) := div_cast _ _ kpos
  have kq := cast_pos kpos
  have kk := Rat.mul_pos kq kq
  have σ0 : 0 ≤ σ := by
    apply Rat.le_of_mul_le_mul_right (c := ((g * g * N : Int) : Rat)) _ kq
    rw [hσ, Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr m0
  have spos : 0 < s := by
    apply Rat.lt_of_mul_lt_mul_right (c := ((g * g * N : Int) : Rat)) _ (Rat.le_of_lt kq)
    rw [hs, Rat.zero_mul]
    exact cast_pos (by omega)
  have key : detNorm G * (((g * g * N : Int) : Rat) * ((g * g * N : Int) : Rat)) =
      ((N * N * d : Int) : Rat) := by
    simp only [Rat.intCast_mul] at hd ⊢
    rw [← hd]
    grind
  have σD : σ * σ ≤ detNorm G := by
    apply Rat.le_of_mul_le_mul_right (c := ((g * g * N : Int) : Rat) * ((g * g * N : Int) : Rat))
      _ kk
    rw [key]
    have e : σ * σ * (((g * g * N : Int) : Rat) * ((g * g * N : Int) : Rat)) =
        ((m * m : Int) : Rat) := by
      simp only [Rat.intCast_mul] at hσ ⊢
      rw [← hσ]
      grind
    rw [e]
    exact Rat.intCast_le_intCast.mpr mlo
  have Ds : detNorm G ≤ s * s := by
    apply Rat.le_of_mul_le_mul_right (c := ((g * g * N : Int) : Rat) * ((g * g * N : Int) : Rat))
      _ kk
    rw [key]
    have e : s * s * (((g * g * N : Int) : Rat) * ((g * g * N : Int) : Rat)) =
        (((m + 1) * (m + 1) : Int) : Rat) := by
      simp only [Rat.intCast_mul] at hs ⊢
      rw [← hs]
      grind
    rw [e]
    exact Rat.intCast_le_intCast.mpr (Int.le_of_lt mhi)
  have step : 2 * s ≤ 2 * σ + 2 / (N : Rat) := by
    have nq := cast_pos hN
    have e : (2 / (N : Rat)) * (N : Rat) = 2 := Rat.div_mul_cancel (Rat.ne_of_gt nq)
    have diff : (s - σ) * ((g * g * N : Int) : Rat) = 1 := by
      have : ((m + 1 : Int) : Rat) = (m : Rat) + 1 := by simp
      grind
    have ggq : (1 : Rat) ≤ ((g * g : Int) : Rat) := by
      have := Rat.intCast_le_intCast.mpr gg
      simpa using this
    have sσ : 0 ≤ (s - σ) * (N : Rat) := by
      apply Rat.le_of_mul_le_mul_right (c := ((g * g : Int) : Rat)) _ (by grind)
      simp only [Rat.intCast_mul] at diff ⊢
      grind
    have le1 : (s - σ) * (N : Rat) ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_left ggq sσ
      simp only [Rat.intCast_mul] at diff this
      grind
    apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ nq
    grind
  refine ⟨σ, terms G s spos, σ0, σD, terms_cross G s spos, ?_, ?_⟩
  · have := terms_cost G s spos Ds
    grind
  -- grandezze
  have m1 : m + 1 ≤ 7 * (H * H * N) := by omega
  have B0 : certificateBound g H N =
      137 * ((g * g * (g * g)) * ((H * H * (H * H)) * (N * N))) := by
    unfold certificateBound
    grind
  have gn0 : 0 ≤ g * g * (g * g) * (N * N) := by
    have := one_le_mul g4 nn
    omega
  have hn0 : 0 ≤ H * H * (H * H) * (N * N) := by
    have := one_le_mul h4 nn
    omega
  have all1 : 1 ≤ (g * g * (g * g)) * ((H * H * (H * H)) * (N * N)) :=
    one_le_mul g4 (one_le_mul h4 nn)
  -- pesi
  let Δ : Int := d * (N * N) + (m + 1) * f * N + (m + 1) * (m + 1)
  have hΔ : CertificateCut.scale G s * (((g * g * (g * g)) * (N * N) : Int) : Rat) = (Δ : Rat) := by
    simp only [Δ, CertificateCut.scale, Rat.intCast_mul, Rat.intCast_add] at hd hf hs ⊢
    rw [← hd, ← hf, ← hs]
    grind
  have sc := CertificateCut.scale_pos G s spos
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt sc)
  have Δpos : 0 < Δ := by
    apply Rat.intCast_pos.mp
    rw [← hΔ]
    exact Rat.mul_pos sc (cast_pos (one_le_mul g4 nn))
  have Δb : Δ ≤ certificateBound g H N := by
    have a := Int.mul_le_mul_of_nonneg_right db (isq N)
    have b : (m + 1) * f ≤ 7 * (H * H * N) * (8 * (H * H)) :=
      Int.mul_le_mul m1 fb f0 (by omega)
    have b' := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ N by omega)
    have c : (m + 1) * (m + 1) ≤ 7 * (H * H * N) * (7 * (H * H * N)) :=
      Int.mul_le_mul m1 m1 (by omega) (by omega)
    have e := mono_le (c := 137) (c' := 137) hn0 g4 (by omega) (by omega)
    rw [B0]
    grind
  have w1 : Height (certificateBound g H N) (CertificateCut.scale G s)⁻¹ := by
    refine ⟨(g * g * (g * g)) * (N * N), Δ, Δpos, ?_, ?_, ?_, Δb⟩
    · rw [← hΔ]
      grind
    · have := one_le_mul g4 nn
      have := one_le_mul hg hH
      rw [B0]
      grind
    · have e := mono_le (c := 1) (c' := 137) gn0 h4 (by omega) (by omega)
      rw [B0]
      grind
  have w2 : Height (certificateBound g H N) (s * (CertificateCut.scale G s)⁻¹) := by
    refine ⟨(m + 1) * (g * g * N), Δ, Δpos, ?_, ?_, ?_, Δb⟩
    · simp only [Rat.intCast_mul] at hs hΔ ⊢
      rw [← hΔ, ← hs]
      grind
    · have := Int.mul_nonneg (show 0 ≤ m + 1 by omega) (show 0 ≤ g * g * N by omega)
      rw [B0]
      grind
    · have a := Int.mul_le_mul_of_nonneg_right m1 (show 0 ≤ g * g * N by omega)
      have e := mono_le (c := 7) (c' := 137) (a := g * g * (H * H) * (N * N))
        (x := g * g * (H * H)) (by
          have := one_le_mul (one_le_mul gg hh) nn
          omega) (one_le_mul gg hh) (by omega) (by omega)
      rw [B0]
      grind
  -- vettori
  have hS : Lattice (g * g * N) (m + 1) (⟨s, 0⟩ : Gauss) :=
    ⟨m + 1, 0, hs, by simp, by omega, by omega, by omega, by omega⟩
  have hn (i j : Fin 2) : Lattice (g * g * N * g) (22 * (H * H * H * N)) (numer G s i j) := by
    have a := hS.mul (ent i j)
    have b := (((det_lattice ent).mul (cofactor_lattice ent i j).conj).rescale
      (show 0 ≤ N by omega)).cast (show g * g * g * N = g * g * N * g by grind)
    have c := Int.mul_le_mul_of_nonneg_right m1 (show 0 ≤ H by omega)
    exact (a.add b).mono (by grind)
  have img (x : Col 2) (κ b : Int) (hx : ∀ i, Lattice κ b (x i)) (j : Fin 2) :
      Lattice (κ * (g * g * N * g)) (88 * (b * (H * H * H * N))) (image G s x j) :=
    (((hx 0).mul (hn 0 j)).add ((hx 1).mul (hn 1 j))).mono (by grind)
  have col (l i : Fin 2) : Lattice g H (column G l i) := (ent i l).conj
  have hhh : 1 ≤ H * H * H := one_le_mul hh hH
  have bg : g ≤ certificateBound g H N := by
    have e := mono_le (c := 1) (c' := 137) (a := g) (x := g * g * g * ((H * H * (H * H)) * (N * N)))
      (by omega) (one_le_mul (one_le_mul gg hg) (one_le_mul h4 nn)) (by omega) (by omega)
    rw [B0]
    grind
  have bH : H ≤ certificateBound g H N := by
    have e := mono_le (c := 1) (c' := 137) (a := H) (x := H * H * H * ((g * g * (g * g)) * (N * N)))
      (by omega) (one_le_mul hhh (one_le_mul g4 nn)) (by omega) (by omega)
    rw [B0]
    grind
  have b1 : 1 ≤ certificateBound g H N := by
    rw [B0]
    omega
  have by1 : 88 * (H * (H * H * H * N)) ≤ certificateBound g H N := by
    have e := mono_le (c := 88) (c' := 137) (a := H * H * (H * H) * N)
      (x := g * g * (g * g) * N) (by
        have := one_le_mul h4 hN
        omega) (one_le_mul g4 hN) (by omega) (by omega)
    rw [B0]
    grind
  have by2 : 88 * (1 * (H * H * H * N)) ≤ certificateBound g H N := by
    have e := mono_le (c := 88) (c' := 137) (a := H * H * H * N)
      (x := g * g * (g * g) * H * N) (by
        have := one_le_mul hhh hN
        omega) (one_le_mul (one_le_mul g4 hH) hN) (by omega) (by omega)
    rw [B0]
    grind
  have k1 : g * (g * g * N * g) ≤ certificateBound g H N := by
    have e := mono_le (c := 1) (c' := 137) (a := g * g * (g * g) * N)
      (x := H * H * (H * H) * N) (by
        have := one_le_mul g4 hN
        omega) (one_le_mul h4 hN) (by omega) (by omega)
    rw [B0]
    grind
  have k2 : 1 * (g * g * N * g) ≤ certificateBound g H N := by
    have e := mono_le (c := 1) (c' := 137) (a := g * g * g * N)
      (x := g * (H * H * (H * H)) * N) (by
        have := one_le_mul (one_le_mul gg hg) hN
        omega) (one_le_mul (one_le_mul hg h4) hN) (by omega) (by omega)
    rw [B0]
    grind
  have kp1 : 0 < g * (g * g * N * g) := one_le_mul hg (one_le_mul kpos hg)
  have kp2 : 0 < 1 * (g * g * N * g) := by
    have := one_le_mul kpos hg
    omega
  intro t ht
  simp only [terms, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨w1, fun i => ⟨(col 0 i).height hg bg bH,
      (img (column G 0) g H (col 0) i).height kp1 k1 by1⟩⟩
  · exact ⟨w1, fun i => ⟨(col 1 i).height hg bg bH,
      (img (column G 1) g H (col 1) i).height kp1 k1 by1⟩⟩
  · exact ⟨w2, fun i => ⟨(basis_lattice 0 i).height (by omega) b1 b1,
      (img (basis 0) 1 1 (basis_lattice 0) i).height kp2 k2 by2⟩⟩
  · exact ⟨w2, fun i => ⟨(basis_lattice 1 i).height (by omega) b1 b1,
      (img (basis 1) 1 1 (basis_lattice 1) i).height kp2 k2 by2⟩⟩

/-! La porta: punto stereografico con numeratori interi. -/

/-- Prima coordinata complessa del punto stereografico, per `a ≥ 0`. -/
def posX (a b c d r : Rat) : Gauss :=
  if r + a = 0 then 1 else
    ⟨((r + a) * (r + a) - (b * b + c * c + d * d)) / ((r + a) * (r + a) + (b * b + c * c + d * d)),
      2 * (r + a) * b / ((r + a) * (r + a) + (b * b + c * c + d * d))⟩

/-- Seconda coordinata complessa del punto stereografico, per `a ≥ 0`. -/
def posY (a b c d r : Rat) : Gauss :=
  if r + a = 0 then 0 else
    ⟨2 * (r + a) * c / ((r + a) * (r + a) + (b * b + c * c + d * d)),
      2 * (r + a) * d / ((r + a) * (r + a) + (b * b + c * c + d * d))⟩

/-- Il punto della sfera unitaria vicino alla direzione `(a, b, c, d)`. -/
def pointX (a b c d r : Rat) : Gauss :=
  if 0 ≤ a then posX a b c d r else -posX (-a) (-b) (-c) (-d) r

def pointY (a b c d r : Rat) : Gauss :=
  if 0 ≤ a then posY a b c d r else -posY (-a) (-b) (-c) (-d) r

private theorem rsq (x : Rat) : 0 ≤ x * x := JointReaders.sq_nonneg x

private theorem pos_facts (a b c d r : Rat) (ha : 0 ≤ a) (hr : 0 ≤ r) (h : r + a ≠ 0) :
    0 < (r + a) * (r + a) + (b * b + c * c + d * d) ∧
    (posX a b c d r).re * ((r + a) * (r + a) + (b * b + c * c + d * d)) =
      (r + a) * (r + a) - (b * b + c * c + d * d) ∧
    (posX a b c d r).im * ((r + a) * (r + a) + (b * b + c * c + d * d)) = 2 * (r + a) * b ∧
    (posY a b c d r).re * ((r + a) * (r + a) + (b * b + c * c + d * d)) = 2 * (r + a) * c ∧
    (posY a b c d r).im * ((r + a) * (r + a) + (b * b + c * c + d * d)) = 2 * (r + a) * d := by
  have sp : 0 < r + a := by grind
  have vp : 0 < (r + a) * (r + a) + (b * b + c * c + d * d) := by
    have := Rat.mul_pos sp sp
    have := rsq b
    have := rsq c
    have := rsq d
    grind
  have vn := Rat.ne_of_gt vp
  simp only [posX, posY, h, ite_false]
  exact ⟨vp, Rat.div_mul_cancel vn, Rat.div_mul_cancel vn, Rat.div_mul_cancel vn,
    Rat.div_mul_cancel vn⟩

private theorem pos_unit (a b c d r : Rat) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    normSq (posX a b c d r) + normSq (posY a b c d r) = 1 := by
  by_cases h : r + a = 0
  · simp only [posX, posY, h, ite_true]
    decide +kernel
  · obtain ⟨vp, hx, hy, hz, hw⟩ := pos_facts a b c d r ha hr h
    unfold normSq
    generalize (posX a b c d r).re = x, (posX a b c d r).im = y, (posY a b c d r).re = z,
      (posY a b c d r).im = w at hx hy hz hw ⊢
    generalize hv : (r + a) * (r + a) + (b * b + c * c + d * d) = v at vp hx hy hz hw
    have e : (x * x + y * y + (z * z + w * w) - 1) * (v * v) = 0 := by
      calc
        _ = (x * v) * (x * v) + (y * v) * (y * v) + (z * v) * (z * v) + (w * v) * (w * v) -
            v * v := by grind
        _ = _ := by rw [hx, hy, hz, hw, ← hv]; grind
    have := (Rat.mul_eq_zero.mp e).resolve_right (Rat.ne_of_gt (Rat.mul_pos vp vp))
    grind

private theorem pos_dot (a b c d r : Rat) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (le : r * r ≤ a * a + b * b + c * c + d * d) :
    r ≤ a * (posX a b c d r).re + b * (posX a b c d r).im + c * (posY a b c d r).re +
      d * (posY a b c d r).im := by
  by_cases h : r + a = 0
  · simp only [posX, posY, h, ite_true]
    simp
    grind
  · obtain ⟨vp, hx, hy, hz, hw⟩ := pos_facts a b c d r ha hr h
    generalize (posX a b c d r).re = x, (posX a b c d r).im = y, (posY a b c d r).re = z,
      (posY a b c d r).im = w at hx hy hz hw ⊢
    generalize hv : (r + a) * (r + a) + (b * b + c * c + d * d) = v at vp hx hy hz hw
    have e : (a * x + b * y + c * z + d * w - r) * v =
        (r + a) * (a * a + b * b + c * c + d * d - r * r) := by
      calc
        _ = a * (x * v) + b * (y * v) + c * (z * v) + d * (w * v) - r * v := by grind
        _ = _ := by rw [hx, hy, hz, hw, ← hv]; grind
    have p := Rat.mul_nonneg (show 0 ≤ r + a by grind)
      (show 0 ≤ a * a + b * b + c * c + d * d - r * r by grind)
    have q : 0 * v ≤ (a * x + b * y + c * z + d * w - r) * v := by
      rw [e, Rat.zero_mul]
      exact p
    have := Rat.le_of_mul_le_mul_right q vp
    grind

private theorem pos_lattice (a b c d r : Rat) (κ A B C E R Z : Int) (hκ : 0 < κ)
    (ha : a * (κ : Rat) = A) (hb : b * (κ : Rat) = B) (hc : c * (κ : Rat) = C)
    (hd : d * (κ : Rat) = E) (hr : r * (κ : Rat) = R) (A0 : 0 ≤ A) (R0 : 0 ≤ R)
    (Z1 : 1 ≤ Z) (Ab : A ≤ Z) (Rb : R ≤ Z) (B1 : -Z ≤ B) (B2 : B ≤ Z) (C1 : -Z ≤ C)
    (C2 : C ≤ Z) (E1 : -Z ≤ E) (E2 : E ≤ Z) :
    ∃ V : Int, 0 < V ∧ V ≤ 7 * (Z * Z) ∧ Lattice V V (posX a b c d r) ∧
      Lattice V V (posY a b c d r) := by
  have kq := cast_pos hκ
  have a0 : 0 ≤ a := by
    apply Rat.le_of_mul_le_mul_right (c := (κ : Rat)) _ kq
    rw [ha, Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr A0
  have r0 : 0 ≤ r := by
    apply Rat.le_of_mul_le_mul_right (c := (κ : Rat)) _ kq
    rw [hr, Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr R0
  by_cases h : r + a = 0
  · refine ⟨1, by omega, ?_, ?_, ?_⟩
    · have := one_le_mul Z1 Z1
      omega
    · simp only [posX, h, ite_true]
      exact ⟨1, 0, by simp, by simp, by omega, by omega, by omega, by omega⟩
    · simp only [posY, h, ite_true]
      exact ⟨0, 0, by simp, by simp, by omega, by omega, by omega, by omega⟩
  · obtain ⟨vp, hx, hy, hz, hw⟩ := pos_facts a b c d r a0 r0 h
    have S0 : R + A ≠ 0 := by
      intro e
      apply h
      have : ((R + A : Int) : Rat) = 0 := by rw [e]; rfl
      rw [Rat.intCast_add, ← hr, ← ha] at this
      have k := Rat.mul_eq_zero.mp (show (r + a) * (κ : Rat) = 0 by grind)
      exact k.resolve_right (Rat.ne_of_gt kq)
    have Sp : 1 ≤ R + A := by omega
    have s1 := prod_bound (show -(2 * Z) ≤ R + A by omega) (show R + A ≤ 2 * Z by omega)
      (show -(2 * Z) ≤ R + A by omega) (show R + A ≤ 2 * Z by omega)
    have s2 := prod_bound B1 B2 B1 B2
    have s3 := prod_bound C1 C2 C1 C2
    have s4 := prod_bound E1 E2 E1 E2
    have n1 := one_le_mul Sp Sp
    have n2 := isq B
    have n3 := isq C
    have n4 := isq E
    have m2 := isq (R + A - B)
    have m2' := isq (R + A + B)
    have m3 := isq (R + A - C)
    have m3' := isq (R + A + C)
    have m4 := isq (R + A - E)
    have m4' := isq (R + A + E)
    have vV : ((r + a) * (r + a) + (b * b + c * c + d * d)) * ((κ : Rat) * (κ : Rat)) =
        (((R + A) * (R + A) + (B * B + C * C + E * E) : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_add]
      rw [← ha, ← hb, ← hc, ← hd, ← hr]
      grind
    generalize hv : (r + a) * (r + a) + (b * b + c * c + d * d) = v at vp hx hy hz hw vV
    refine ⟨(R + A) * (R + A) + (B * B + C * C + E * E), by omega, by grind, ?_, ?_⟩
    · refine ⟨(R + A) * (R + A) - (B * B + C * C + E * E), 2 * (R + A) * B, ?_, ?_,
        by omega, by omega, by grind, by grind⟩
      · rw [← vV, ← Rat.mul_assoc, hx]
        simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub]
        rw [← ha, ← hb, ← hc, ← hd, ← hr]
        grind
      · rw [← vV, ← Rat.mul_assoc, hy]
        simp only [Rat.intCast_mul, Rat.intCast_add]
        rw [← ha, ← hb, ← hr]
        simp
        grind
    · refine ⟨2 * (R + A) * C, 2 * (R + A) * E, ?_, ?_, by grind, by grind, by grind, by grind⟩
      · rw [← vV, ← Rat.mul_assoc, hz]
        simp only [Rat.intCast_mul, Rat.intCast_add]
        rw [← ha, ← hc, ← hr]
        simp
        grind
      · rw [← vV, ← Rat.mul_assoc, hw]
        simp only [Rat.intCast_mul, Rat.intCast_add]
        rw [← ha, ← hd, ← hr]
        simp
        grind

theorem point_unit (a b c d r : Rat) (hr : 0 ≤ r) :
    normSq (pointX a b c d r) + normSq (pointY a b c d r) = 1 := by
  unfold pointX pointY
  split
  · exact pos_unit a b c d r (by assumption) hr
  · have := pos_unit (-a) (-b) (-c) (-d) r (by grind) hr
    simp only [normSq, Gauss.re_neg, Gauss.im_neg] at this ⊢
    grind

theorem point_dot (a b c d r : Rat) (hr : 0 ≤ r)
    (le : r * r ≤ a * a + b * b + c * c + d * d) :
    r ≤ a * (pointX a b c d r).re + b * (pointX a b c d r).im + c * (pointY a b c d r).re +
      d * (pointY a b c d r).im := by
  unfold pointX pointY
  split
  · exact pos_dot a b c d r (by assumption) hr le
  · have := pos_dot (-a) (-b) (-c) (-d) r (by grind) hr (by grind)
    simp only [Gauss.re_neg, Gauss.im_neg]
    grind

theorem point_flat (a b r : Rat) : pointY a b 0 0 r = 0 := by
  unfold pointY posY
  split <;> split <;> ext <;> simp [Rat.div_def]

/-- Il punto stereografico di un vettore con numeratori interi limitati da `Z`
ha coordinate che sono rapporti di interi limitati da `7 Z²`. -/
theorem point_lattice (a b c d r : Rat) (κ A B C E R Z : Int) (hκ : 0 < κ)
    (ha : a * (κ : Rat) = A) (hb : b * (κ : Rat) = B) (hc : c * (κ : Rat) = C)
    (hd : d * (κ : Rat) = E) (hr : r * (κ : Rat) = R) (R0 : 0 ≤ R)
    (Z1 : 1 ≤ Z) (A1 : -Z ≤ A) (A2 : A ≤ Z) (Rb : R ≤ Z) (B1 : -Z ≤ B) (B2 : B ≤ Z)
    (C1 : -Z ≤ C) (C2 : C ≤ Z) (E1 : -Z ≤ E) (E2 : E ≤ Z) :
    ∃ V : Int, 0 < V ∧ V ≤ 7 * (Z * Z) ∧ Lattice V V (pointX a b c d r) ∧
      Lattice V V (pointY a b c d r) := by
  have kq := cast_pos hκ
  unfold pointX pointY
  split
  · rename_i a0
    have A0 : 0 ≤ A := by
      apply Rat.intCast_nonneg.mp
      rw [← ha]
      exact Rat.mul_nonneg a0 (Rat.le_of_lt kq)
    exact pos_lattice a b c d r κ A B C E R Z hκ ha hb hc hd hr A0 R0 Z1 A2 Rb B1 B2 C1 C2 E1 E2
  · rename_i a0
    have A0 : 0 ≤ -A := by
      apply Rat.intCast_nonneg.mp
      rw [Rat.intCast_neg, ← ha]
      have := Rat.mul_nonneg (show 0 ≤ -a by grind) (Rat.le_of_lt kq)
      grind
    obtain ⟨V, Vp, Vb, lx, ly⟩ := pos_lattice (-a) (-b) (-c) (-d) r κ (-A) (-B) (-C) (-E) R Z hκ
      (by rw [Rat.intCast_neg, ← ha]; grind) (by rw [Rat.intCast_neg, ← hb]; grind)
      (by rw [Rat.intCast_neg, ← hc]; grind) (by rw [Rat.intCast_neg, ← hd]; grind) hr A0 R0 Z1
      (by omega) Rb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨V, Vp, Vb, lx.neg, ly.neg⟩

/-- Approssimazione dal basso di una radice con denominatore `κ N`:
`x² ≤ t < (x + 1/N)²`, con `x κ N` intero. -/
theorem approx (t : Rat) (κ τ N : Int) (hκ : 0 < κ) (hN : 0 < N)
    (ht : t * ((κ * κ : Int) : Rat) = τ) (τ0 : 0 ≤ τ) :
    ∃ (m : Int) (x : Rat), 0 ≤ m ∧ m * m ≤ N * N * τ ∧ x * ((κ * N : Int) : Rat) = m ∧ 0 ≤ x ∧
      x * x ≤ t ∧ t < (x + 1 / (N : Rat)) * (x + 1 / (N : Rat)) := by
  obtain ⟨m, m0, mlo, mhi⟩ := root (N * N * τ) (Int.mul_nonneg (isq N) τ0)
  have kpos : 0 < κ * N := one_le_mul hκ hN
  obtain ⟨x, hx⟩ : ∃ x : Rat, x * ((κ * N : Int) : Rat) = m := ⟨_, div_cast _ _ kpos⟩
  have kq := cast_pos kpos
  have kk := Rat.mul_pos kq kq
  have key : t * (((κ * N : Int) : Rat) * ((κ * N : Int) : Rat)) = ((N * N * τ : Int) : Rat) := by
    simp only [Rat.intCast_mul] at ht ⊢
    rw [← ht]
    grind
  have x0 : 0 ≤ x := by
    apply Rat.le_of_mul_le_mul_right (c := ((κ * N : Int) : Rat)) _ kq
    rw [hx, Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr m0
  refine ⟨m, x, m0, mlo, hx, x0, ?_, ?_⟩
  · apply Rat.le_of_mul_le_mul_right (c := ((κ * N : Int) : Rat) * ((κ * N : Int) : Rat)) _ kk
    rw [key]
    have e : x * x * (((κ * N : Int) : Rat) * ((κ * N : Int) : Rat)) = ((m * m : Int) : Rat) := by
      simp only [Rat.intCast_mul] at hx ⊢
      rw [← hx]
      grind
    rw [e]
    exact Rat.intCast_le_intCast.mpr mlo
  · have nq := cast_pos hN
    have e : (1 / (N : Rat)) * (N : Rat) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt nq)
    have κq : (1 : Rat) ≤ (κ : Rat) := by
      have := Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ κ from hκ)
      simpa using this
    have mq : (0 : Rat) ≤ (m : Rat) := Rat.intCast_nonneg.mpr m0
    have big : ((m + 1 : Int) : Rat) ≤ (x + 1 / (N : Rat)) * ((κ * N : Int) : Rat) := by
      have one : ((m + 1 : Int) : Rat) = (m : Rat) + 1 := by simp
      rw [one]
      simp only [Rat.intCast_mul] at hx ⊢
      have split : (x + 1 / (N : Rat)) * ((κ : Rat) * (N : Rat)) =
          x * ((κ : Rat) * (N : Rat)) + (1 / (N : Rat) * (N : Rat)) * (κ : Rat) := by grind
      rw [split, hx, e]
      grind
    have up : ((N * N * τ : Int) : Rat) < (((m + 1) * (m + 1) : Int) : Rat) :=
      Rat.intCast_lt_intCast.mpr mhi
    have p := Rat.mul_nonneg
      (show 0 ≤ (x + 1 / (N : Rat)) * ((κ * N : Int) : Rat) - ((m + 1 : Int) : Rat) by grind)
      (show 0 ≤ (x + 1 / (N : Rat)) * ((κ * N : Int) : Rat) + ((m + 1 : Int) : Rat) by
        have : (0 : Rat) ≤ ((m + 1 : Int) : Rat) := Rat.intCast_nonneg.mpr (by omega)
        grind)
    apply Rat.lt_of_mul_lt_mul_right (c := ((κ * N : Int) : Rat) * ((κ * N : Int) : Rat)) _
      (Rat.le_of_lt kk)
    rw [key]
    simp only [Rat.intCast_mul] at up p ⊢
    grind

/-- Limite del denominatore della fase: `252 H⁴ N²`. -/
def phaseBound (H N : Int) : Int := 252 * (H * H * (H * H)) * (N * N)

/-- Il monomio che limita ogni numero della porta: `504 · 252³ · H¹⁴ N⁸`. -/
def gateBound (H N : Int) : Int :=
  504 * (H * H) * (N * N) * (phaseBound H N * phaseBound H N * phaseBound H N)

theorem gateBound_eq (H N : Int) : gateBound H N = 8065516032 * H ^ 14 * N ^ 8 := by
  unfold gateBound phaseBound
  grind

/-- **Porta piccola.** Per ogni precisione `N` c'è una porta unitaria su ℚ(i)
di guadagno almeno `r²`, con `D < (ρ + 1/N)²` e `F + 2ρ < (r + 1/N)²`, le cui
entrate sono rapporti di interi limitati da `504 · 252³ · H¹⁴ N⁸`. Il limite
non dipende dal denominatore comune `g`. -/
theorem small_gate (G : Matrix 2) (g H N : Int) (hg : 0 < g) (hH : 0 < H) (hN : 0 < N)
    (ent : ∀ i j, Lattice g H (G i j)) :
    ∃ (W : Matrix 2) (ρ r : Rat), Unitary (act W) ∧ 0 ≤ ρ ∧ 0 ≤ r ∧
      detNorm G < (ρ + 1 / (N : Rat)) * (ρ + 1 / (N : Rat)) ∧
      frobenius G + 2 * ρ < (r + 1 / (N : Rat)) * (r + 1 / (N : Rat)) ∧
      r * r ≤ visibilitySq W G ∧
      ∀ i j, Height (gateBound H N) (W i j).re ∧ Height (gateBound H N) (W i j).im := by
  have gg : 1 ≤ g * g := one_le_mul hg hg
  have hh : 1 ≤ H * H := one_le_mul hH hH
  have hhn : 1 ≤ H * H * N := one_le_mul hh hN
  have n0 : 0 ≤ N := by omega
  -- primo passo: la fase
  obtain ⟨d, hd, d0, db⟩ := normSq_lattice (det_lattice ent)
  change detNorm G * _ = _ at hd
  obtain ⟨m, ρ, m0, mlo, hρ, ρ0, ρD, Dρ⟩ := approx (detNorm G) (g * g) d N gg hN
    (by rw [Rat.intCast_mul]; exact hd) d0
  have mb : m ≤ 6 * (H * H * N) := by
    apply le_of_sq (by omega)
    have a := Int.mul_le_mul_of_nonneg_left db (isq N)
    have b := Int.mul_nonneg (isq N) (show 0 ≤ H * H * (H * H) by
      have := one_le_mul hh hh
      omega)
    grind
  obtain ⟨P, Q, hP, hQ, pa, pb, qa, qb⟩ := det_lattice ent
  have pn := prod_bound pa pb (show -N ≤ N by omega) (Int.le_refl N)
  have qn := prod_bound qa qb (show -N ≤ N by omega) (Int.le_refl N)
  obtain ⟨V, Vp, Vb, lω, -⟩ := point_lattice (det G).re (-(det G).im) 0 0 ρ (g * g * N)
    (P * N) (-(Q * N)) 0 0 m (6 * (H * H * N)) (one_le_mul gg hN)
    (by simp only [Rat.intCast_mul] at hP ⊢; rw [← hP]; grind)
    (by simp only [Rat.intCast_mul, Rat.intCast_neg] at hQ ⊢; rw [← hQ]; grind)
    (by simp) (by simp) hρ m0 (by omega) (by grind) (by grind) mb (by grind) (by grind)
    (by omega) (by omega) (by omega) (by omega)
  have unit := point_unit (det G).re (-(det G).im) 0 0 ρ ρ0
  rw [point_flat, normSq_zero, Rat.add_zero] at unit
  have dot := point_dot (det G).re (-(det G).im) 0 0 ρ ρ0 (by
    unfold detNorm normSq at ρD
    grind)
  rw [point_flat] at dot
  generalize pointX (det G).re (-(det G).im) 0 0 ρ = ω at lω unit dot
  have hdot : ρ ≤ (ω * det G).re := by
    simp only [Gauss.re_mul, Gauss.re_zero, Gauss.im_zero] at dot ⊢
    grind
  have V0 : 0 ≤ V := by omega
  have Vc : V ≤ phaseBound H N := by
    unfold phaseBound
    grind
  -- secondo passo: la colonna
  have lA : Lattice (g * V) (3 * (H * V)) (firstA G ω) :=
    ((((ent 0 0).conj.rescale V0).add ((lω.mul (ent 1 1)).cast (Int.mul_comm V g)))).mono
      (by grind)
  have lB : Lattice (g * V) (3 * (H * V)) (firstB G ω) :=
    ((((ent 1 0).conj.rescale V0).sub ((lω.mul (ent 0 1)).cast (Int.mul_comm V g)))).mono
      (by grind)
  have norm := first_norm G ω unit
  obtain ⟨tA, eA, a0, ab⟩ := normSq_lattice lA
  obtain ⟨tB, eB, b0, bb⟩ := normSq_lattice lB
  have gV : 0 < g * V := one_le_mul hg Vp
  have hv1 : 1 ≤ H * V := one_le_mul hH Vp
  obtain ⟨m₂, r, n0', nlo, hr, r0, rT, Tr⟩ := approx (normSq (firstA G ω) + normSq (firstB G ω))
    (g * V) (tA + tB) N gV hN (by
      rw [Rat.intCast_add, Rat.intCast_mul, ← eA, ← eB]
      grind) (by omega)
  have nb : m₂ ≤ 6 * (H * V * N) := by
    apply le_of_sq (by
      have := one_le_mul hv1 hN
      omega)
    have a := Int.mul_le_mul_of_nonneg_left (show tA + tB ≤ 36 * ((H * V) * (H * V)) by grind)
      (isq N)
    grind
  obtain ⟨pA, qA, hpA, hqA, pA1, pA2, qA1, qA2⟩ := lA
  obtain ⟨pB, qB, hpB, hqB, pB1, pB2, qB1, qB2⟩ := lB
  have x1 := prod_bound pA1 pA2 (show -N ≤ N by omega) (Int.le_refl N)
  have x2 := prod_bound qA1 qA2 (show -N ≤ N by omega) (Int.le_refl N)
  have x3 := prod_bound pB1 pB2 (show -N ≤ N by omega) (Int.le_refl N)
  have x4 := prod_bound qB1 qB2 (show -N ≤ N by omega) (Int.le_refl N)
  have hvn : 1 ≤ H * V * N := one_le_mul hv1 hN
  obtain ⟨V₂, V2p, V2b, lX, lY⟩ := point_lattice (firstA G ω).re (firstA G ω).im
    (firstB G ω).re (firstB G ω).im r (g * V * N) (pA * N) (qA * N) (pB * N) (qB * N) m₂
    (6 * (H * V * N)) (one_le_mul gV hN)
    (by simp only [Rat.intCast_mul] at hpA ⊢; rw [← hpA]; grind)
    (by simp only [Rat.intCast_mul] at hqA ⊢; rw [← hqA]; grind)
    (by simp only [Rat.intCast_mul] at hpB ⊢; rw [← hpB]; grind)
    (by simp only [Rat.intCast_mul] at hqB ⊢; rw [← hqB]; grind)
    hr n0' (by omega) (by grind) (by grind) nb (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind)
  have unit2 := point_unit (firstA G ω).re (firstA G ω).im (firstB G ω).re (firstB G ω).im r r0
  have dot2 := point_dot (firstA G ω).re (firstA G ω).im (firstB G ω).re (firstB G ω).im r r0 (by
    unfold normSq at rT
    grind)
  generalize pointX (firstA G ω).re (firstA G ω).im (firstB G ω).re (firstB G ω).im r = X
    at lX unit2 dot2
  generalize pointY (firstA G ω).re (firstA G ω).im (firstB G ω).re (firstB G ω).im r = Y
    at lY unit2 dot2
  refine ⟨complete ω X Y, ρ, r, complete_unitary ω X Y unit unit2, ρ0, r0, Dρ, ?_, ?_, ?_⟩
  · rw [norm] at Tr
    grind
  · have pr := projection G ω X Y
    have e : (X * (firstA G ω).conj + Y * (firstB G ω).conj).re =
        (firstA G ω).re * X.re + (firstA G ω).im * X.im + (firstB G ω).re * Y.re +
          (firstB G ω).im * Y.im := by
      simp [Gauss.conj]
      grind
    rw [e] at pr
    have p := Rat.mul_nonneg (show 0 ≤ (pair (complete ω X Y) G).re - r by grind)
      (show 0 ≤ (pair (complete ω X Y) G).re + r by grind)
    have im := rsq (pair (complete ω X Y) G).im
    unfold visibilitySq normSq
    grind
  · -- grandezze
    have V20 : 0 ≤ V₂ := by omega
    have kp : 0 < V * V₂ := one_le_mul Vp V2p
    have c0 : 0 ≤ phaseBound H N := by omega
    have cube : V * V * V ≤ phaseBound H N * phaseBound H N * phaseBound H N :=
      Int.mul_le_mul (Int.mul_le_mul Vc Vc V0 c0) Vc V0 (Int.mul_nonneg c0 c0)
    have hn2 : 0 ≤ 504 * (H * H) * (N * N) := by
      have := one_le_mul hh (one_le_mul hN hN)
      grind
    have s1 := Int.mul_le_mul_of_nonneg_left cube hn2
    have s2 := Int.mul_le_mul_of_nonneg_left V2b V0
    have top : 2 * (V * V₂) ≤ gateBound H N := by
      unfold gateBound
      grind
    have low : V * V₂ ≤ gateBound H N := by omega
    have eX : Lattice (V * V₂) (2 * (V * V₂)) X :=
      ((lX.rescale V0).cast (Int.mul_comm V₂ V)).mono (by grind)
    have eY : Lattice (V * V₂) (2 * (V * V₂)) Y :=
      ((lY.rescale V0).cast (Int.mul_comm V₂ V)).mono (by grind)
    have eX' : Lattice (V * V₂) (2 * (V * V₂)) (ω * X.conj) := lω.mul lX.conj
    have eY' : Lattice (V * V₂) (2 * (V * V₂)) (-(ω * Y.conj)) := (lω.mul lY.conj).neg
    intro i j
    unfold complete
    split <;> split
    · exact eX.height kp low top
    · exact eY.height kp low top
    · exact eY'.height kp low top
    · exact eX'.height kp low top

end Universe.WitnessBound
