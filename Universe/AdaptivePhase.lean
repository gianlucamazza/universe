/-
Campioni finiti: limite ottimale anche per quadrature adattive.
Si evita la radice con il prodotto delle masse di errore e successo.
-/
import Universe.FiniteIdentifiability

namespace Universe.AdaptivePhase

open Universe.Ring Universe.JointReaders Universe.FiniteIdentifiability
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)

private theorem shape_algebra (a b x y E k : Rat) (hE : E ≤ 1)
    (hu : a*a + x*x = E) (hv : b*b + y*y = E)
    (hk : 4*k = (a-b)*(a-b) + (x-y)*(x-y)) :
    (1-2*k-a*b)*(1-2*k-a*b) ≤ (1-a*a)*(1-b*b) := by
  have e : 1-2*k-a*b = 1-E+x*y := by grind
  have h := Rat.mul_nonneg (show 0 ≤ 1-E by grind) (sq_nonneg (x-y))
  rw [e]
  calc
    _ ≤ (1-E+x*x)*(1-E+y*y) := by grind
    _ = _ := by grind

/-- Per una quadratura, l'identità di Gram fornisce il limite quadratico
senza approssimare le radici. -/
theorem phase_cross (c : Quadrature) (g z w : Gauss) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1) :
    let a := mean c.1 g z
    let b := mean c.1 g w
    let k := normSq g * normSq (z - w) / 4
    (1 - 2 * k - a * b) * (1 - 2 * k - a * b) ≤
      (1 - a * a) * (1 - b * b) := by
  intro a b k
  let u := c.1.conj * (g * z)
  let v := c.1.conj * (g * w)
  have hc : normSq c.1.conj = 1 := by
    have h := c.2
    simp [normSq, Gauss.conj] at h ⊢
    grind
  have hu : normSq u = normSq g := by
    simp only [u, normSq_mul, hc, hz, Rat.one_mul, Rat.mul_one]
  have hv : normSq v = normSq g := by
    simp only [v, normSq_mul, hc, hw, Rat.one_mul, Rat.mul_one]
  have hd : normSq (u - v) = normSq g * normSq (z - w) := by
    have e : u - v = c.1.conj * (g * (z - w)) := by
      simp only [u, v]
      ext <;> simp [Gauss.conj] <;> grind
    rw [e, normSq_mul, normSq_mul, hc, Rat.one_mul]
  change (1 - 2 * k - u.re * v.re) * (1 - 2 * k - u.re * v.re) ≤
    (1 - u.re * u.re) * (1 - v.re * v.re)
  have hK : 4 * k = normSq (u - v) := by rw [hd]; dsimp [k]; grind
  exact shape_algebra u.re v.re u.im v.im (normSq g) k hg hu hv hK

/-- Il prodotto di errore e successo si conserva lungo una biforcazione.
Le ipotesi sono solo aritmetiche: nessuna indipendenza fra le scelte. -/
theorem combine (e0 c0 e1 c1 L a b k : Rat)
    (he0 : 0 ≤ e0) (hc0 : 0 ≤ c0) (he1 : 0 ≤ e1) (hc1 : 0 ≤ c1)
    (hL : 0 ≤ L) (ha : a * a ≤ 1) (hb : b * b ≤ 1)
    (hshape : (1 - 2 * k - a * b) * (1 - 2 * k - a * b) ≤
      (1 - a * a) * (1 - b * b))
    (h0 : L * (coin a false * coin b false) ≤ e0 * c0)
    (h1 : L * (coin a true * coin b true) ≤ e1 * c1) :
    L * (1 - k) ≤ (e0 + e1) * (c0 + c1) := by
  let A := L * (coin a false * coin b false)
  let B := L * (coin a true * coin b true)
  have A0 : 0 ≤ A := Rat.mul_nonneg hL (Rat.mul_nonneg (coin_nonneg ha _) (coin_nonneg hb _))
  have B0 : 0 ≤ B := Rat.mul_nonneg hL (Rat.mul_nonneg (coin_nonneg ha _) (coin_nonneg hb _))
  have hAB : A * B ≤ e0 * c0 * (e1 * c1) := by
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h0 B0)
      (Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg he0 hc0))
  have d : L * (1 - k) - A - B = L * (1 - 2 * k - a * b) / 2 := by
    simp [A, B, coin]; grind
  have hD : (L * (1 - k) - A - B) * (L * (1 - k) - A - B) ≤ 4 * A * B := by
    rw [d]
    unfold A B
    simp only [coin, Bool.false_eq_true, ite_false, ite_true]
    have h := Rat.mul_le_mul_of_nonneg_left hshape (sq_nonneg L)
    grind
  have hC : 0 ≤ e0 * c1 + e1 * c0 :=
    Rat.add_nonneg (Rat.mul_nonneg he0 hc1) (Rat.mul_nonneg he1 hc0)
  have hS := sq_nonneg (e0 * c1 - e1 * c0)
  have cross : L * (1 - k) - A - B ≤ e0 * c1 + e1 * c0 := by
    apply le_of_sq hC
    grind
  change A ≤ e0 * c0 at h0
  change B ≤ e1 * c1 at h1
  grind

/-- Weighted error summed over a decision tree. A history is stored
chronologically, and the same strategy is used under either hypothesis. -/
def risk (choose : List Bool → Quadrature) (g z w : Gauss)
    (guess : List Bool → Bool) : Nat → List Bool → Rat → Rat → Rat
  | 0, hist, p, q => if guess hist then p else q
  | n + 1, hist, p, q =>
      let a := mean (choose hist).1 g z
      let b := mean (choose hist).1 g w
      risk choose g z w guess n (hist ++ [false]) (p * coin a false) (q * coin b false) +
      risk choose g z w guess n (hist ++ [true]) (p * coin a true) (q * coin b true)

private theorem prob (choose : List Bool → Quadrature) (g z w : Gauss)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1) (hist : List Bool) :
    ∀ o, 0 ≤ coin (mean (choose hist).1 g z) o ∧ 0 ≤ coin (mean (choose hist).1 g w) o :=
  fun o => ⟨coin_nonneg (trial (choose hist) g z w hg hz hw).1 o,
    coin_nonneg (trial (choose hist) g z w hg hz hw).2.1 o⟩

theorem risk_nonneg (choose : List Bool → Quadrature) (g z w : Gauss)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1)
    (guess : List Bool → Bool) (n : Nat) (hist : List Bool) (p q : Rat)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ risk choose g z w guess n hist p q := by
  induction n generalizing hist p q with
  | zero => simp only [risk]; split <;> assumption
  | succ n ih =>
    simp only [risk]
    exact Rat.add_nonneg (ih _ _ _ (Rat.mul_nonneg hp (prob choose g z w hg hz hw hist false).1)
        (Rat.mul_nonneg hq (prob choose g z w hg hz hw hist false).2))
      (ih _ _ _ (Rat.mul_nonneg hp (prob choose g z w hg hz hw hist true).1)
        (Rat.mul_nonneg hq (prob choose g z w hg hz hw hist true).2))

theorem risk_total (choose : List Bool → Quadrature) (g z w : Gauss)
    (guess : List Bool → Bool) (n : Nat) (hist : List Bool) (p q : Rat) :
    risk choose g z w guess n hist p q +
      risk choose g z w (fun h => !guess h) n hist p q = p + q := by
  induction n generalizing hist p q with
  | zero =>
    simp only [risk]
    by_cases h : guess hist = true <;> simp_all <;> grind
  | succ n ih =>
    simp only [risk]
    have f := ih (hist ++ [false]) (p * coin (mean (choose hist).1 g z) false)
      (q * coin (mean (choose hist).1 g w) false)
    have t := ih (hist ++ [true]) (p * coin (mean (choose hist).1 g z) true)
      (q * coin (mean (choose hist).1 g w) true)
    simp only [coin, Bool.false_eq_true, ite_false, ite_true] at f t ⊢
    grind

def survival (k : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => survival k n * (1 - k)

theorem survival_nonneg (k : Rat) (hk : k ≤ 1) (n : Nat) : 0 ≤ survival k n := by
  induction n with
  | zero => exact (show (0 : Rat) ≤ 1 by decide +kernel)
  | succ n ih => exact Rat.mul_nonneg ih (by grind)

theorem survival_linear (k : Rat) (_h0 : 0 ≤ k) (h1 : k ≤ 1) (n : Nat) :
    1 - (n : Rat) * k ≤ survival k n := by
  induction n with
  | zero => exact (show (1 - 0 * k : Rat) ≤ 1 by grind)
  | succ n ih =>
    have h := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - k by grind)
    have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have d := Rat.mul_nonneg hn (sq_nonneg k)
    rw [survival, Rat.natCast_add]
    have e : (1 - (n : Rat) * k) * (1 - k) =
        1 - ((n : Rat) + 1) * k + (n : Rat) * (k*k) := by grind
    rw [e] at h
    grind

theorem risk_product (choose : List Bool → Quadrature) (g z w : Gauss)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1)
    (guess : List Bool → Bool) (n : Nat) (hist : List Bool) (p q : Rat)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let k := normSq g * normSq (z - w) / 4
    p * q * survival k n ≤ risk choose g z w guess n hist p q *
      risk choose g z w (fun h => !guess h) n hist p q := by
  intro k
  induction n generalizing hist p q with
  | zero =>
    simp only [risk, survival]
    by_cases h : guess hist = true <;> simp_all <;> grind
  | succ n ih =>
    let a := mean (choose hist).1 g z
    let b := mean (choose hist).1 g w
    have ht := trial (choose hist) g z w hg hz hw
    have hk : k ≤ 1 := ht.2.2.2.1
    let L := p * q * survival k n
    have hL : 0 ≤ L := Rat.mul_nonneg (Rat.mul_nonneg hp hq) (survival_nonneg k hk n)
    have step (o : Bool) :
        0 ≤ risk choose g z w guess n (hist ++ [o]) (p * coin a o) (q * coin b o) ∧
        0 ≤ risk choose g z w (fun h => !guess h) n (hist ++ [o]) (p * coin a o) (q * coin b o) ∧
        L * (coin a o * coin b o) ≤
          risk choose g z w guess n (hist ++ [o]) (p * coin a o) (q * coin b o) *
          risk choose g z w (fun h => !guess h) n (hist ++ [o]) (p * coin a o) (q * coin b o) := by
      have hpo := Rat.mul_nonneg hp (coin_nonneg ht.1 o)
      have hqo := Rat.mul_nonneg hq (coin_nonneg ht.2.1 o)
      refine ⟨risk_nonneg choose g z w hg hz hw guess n _ _ _ hpo hqo,
        risk_nonneg choose g z w hg hz hw _ n _ _ _ hpo hqo, ?_⟩
      have h := ih (hist ++ [o]) (p * coin a o) (q * coin b o) hpo hqo
      exact Rat.le_trans (show L * (coin a o * coin b o) ≤
          p * coin a o * (q * coin b o) * survival k n by dsimp [L]; grind) h
    obtain ⟨e0, c0, h0⟩ := step false
    obtain ⟨e1, c1, h1⟩ := step true
    have h := combine _ _ _ _ L a b k e0 c0 e1 c1 hL ht.1 ht.2.1
      (phase_cross (choose hist) g z w hg hz hw) h0 h1
    simp only [risk, survival]
    change p * q * (survival k n * (1 - k)) ≤ _
    exact Rat.le_trans (show p * q * (survival k n * (1 - k)) ≤ L * (1 - k) by
      dsimp [L]; grind) h

/-- Sharp multiplicative bound, for every deterministic common adaptive policy
on freshly prepared copies and every decision rule. W is twice the equal-prior
error. The bound also applies to fixed quadratures. -/
theorem adaptive_sharp (choose : List Bool → Quadrature) (g z w : Gauss)
    (hg : normSq g ≤ 1) (hz : normSq z = 1) (hw : normSq w = 1)
    (guess : List Bool → Bool) (n : Nat) :
    let k := normSq g * normSq (z - w) / 4
    let W := risk choose g z w guess n [] 1 1
    (1 - W) * (1 - W) ≤ 1 - survival k n := by
  intro k W
  have h := risk_product choose g z w hg hz hw guess n [] 1 1
    (by decide +kernel) (by decide +kernel)
  have e := risk_total choose g z w guess n [] 1 1
  change 1 * 1 * survival k n ≤ W * _ at h
  change W + _ = 1 + 1 at e
  change (1 - W) * (1 - W) ≤ 1 - survival k n
  clear_value W k
  generalize risk choose g z w (fun h => !guess h) n [] 1 1 = C at h e
  generalize survival k n = S at h ⊢
  have eC : C = 2 - W := by grind
  rw [eC] at h
  have id : W * (2 - W) = 1 - (1 - W) * (1 - W) := by grind
  rw [id] at h
  grind

/-- Linear necessary bound with any certified upper bound T on visibility². -/
theorem adaptive_samples (choose : List Bool → Quadrature) (g z w : Gauss)
    (T : Rat) (hT : normSq g ≤ T) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1) (guess : List Bool → Bool) (n : Nat) :
    let W := risk choose g z w guess n [] 1 1
    4 * ((1 - W) * (1 - W)) ≤ n * (T * normSq (z - w)) := by
  intro W
  have ht := trial (choose []) g z w hg hz hw
  have h := adaptive_sharp choose g z w hg hz hw guess n
  have l := survival_linear _ ht.2.2.1 ht.2.2.2.1 n
  have b := Rat.mul_le_mul_of_nonneg_right hT (normSq_nonneg (z - w))
  have t := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ (n : Rat) from Rat.natCast_nonneg)
  change (1 - W) * (1 - W) ≤ _ at h
  grind

/-- A rational one-copy witness saturates the constant 4 (and the product bound). -/
theorem sharp_example :
    let c : Quadrature := ⟨1, by decide +kernel⟩
    let gain : Gauss := ⟨3/5, 0⟩
    let W := risk (fun _ => c) gain 1 (-1) (fun h => h == [false]) 1 [] 1 1
    W = 2/5 ∧ 4 * ((1-W)*(1-W)) = normSq gain * normSq ((1 : Gauss) - (-1)) := by
  decide +kernel

end Universe.AdaptivePhase
