/-
Guadagno ignoto: strategie adattive, guadagno nullo, moduli diversi.

Una strategia adattiva sceglie la quadratura di ogni prova dagli esiti
precedenti. Una strategia a due stadi è un caso particolare (`twoStage`).
`W` è il doppio dell'errore a priori uguali, come in
`Universe.AdaptivePhase.risk`.

Limite necessario. `adaptive_amplitude_samples`: per ogni strategia
adattiva e due coerenze qualunque, anche di modulo diverso, con
`|a|², |a'|² ≤ T < 1`, vale `2 (1 − T) (1 − W)² ≤ n |a − a'|²`. È la
versione adattiva di `Universe.UnknownGain.amplitude_samples`.

Guadagno nullo. `zero_gain_blind`: con guadagno zero ogni strategia ha
`W = 1`, cioè errore `1/2`. `zero_gain_test`: quanto costa distinguere una
coerenza da zero. `no_uniform_samples`: per ogni `n` c'è un guadagno non
nullo con `W ≥ 1/2` per ogni strategia: senza un limite inferiore al
guadagno nessun numero di copie basta.

Limite sufficiente. `gain_free_rule`: con guadagno reale positivo `r`
ignoto, la regola che sceglie fra due fasi dal segno di
`Re(conj(z − w) â)` non usa il guadagno e sbaglia con probabilità al più
`4 (2 − r²) / (n r² |z − w|²)`, anche se le due ipotesi hanno guadagni
diversi. Con `r ≥ r₀ > 0` bastano `n ≥ 8 / (ε r₀² |z − w|²)` prove per
asse (`gain_free_samples`).

Fase. `direction_irrational`: con una prova per asse la direzione `â/|â|`
non è un razionale di Gauss per nessun esito. `scaled_direction_risk` dà
il rischio di `r â` per ogni `r` razionale; la normalizzazione chiede
`2r² = 1` (`no_rational_normalizer`) e il rischio della direzione,
`2 − √2 V` sulla carta, non è razionale (`direction_risk_irrational`).
-/
import Universe.UnknownGain
import Universe.VisibilityCut

namespace Universe.AdaptiveGain

open Universe.Ring Universe.JointReaders Universe.FiniteIdentifiability
open Universe.ReaderIndependence (pairs)
open Universe.PhaseEstimator (outcomes joint)
open Universe.AdaptivePhase (risk combine survival survival_nonneg survival_linear risk_total
  adaptive_samples)
open Universe.UnknownGain (test quadrature quadrature_sq quadrature_sub risk_eq_test amplitude
  amplitude_tail joint_nonneg one_copy_blind equal_modulus_samples)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul parallelogram)

/-! Strategie adattive fra due coerenze qualunque. -/

theorem test_succ (choose : List Bool → Quadrature) (a b : Gauss) (guess : List Bool → Bool)
    (n : Nat) (hist : List Bool) (p q : Rat) :
    test choose a b guess (n + 1) hist p q =
      test choose a b guess n (hist ++ [false])
        (p * coin (quadrature (choose hist).1 a) false)
        (q * coin (quadrature (choose hist).1 b) false) +
      test choose a b guess n (hist ++ [true])
        (p * coin (quadrature (choose hist).1 a) true)
        (q * coin (quadrature (choose hist).1 b) true) := by
  simp only [test, risk, mean, quadrature, Gauss.one_mul]

private theorem unit_sq (c : Quadrature) (a : Gauss) (ha : normSq a ≤ 1) :
    quadrature c.1 a * quadrature c.1 a ≤ 1 :=
  Rat.le_trans (quadrature_sq c a) ha

theorem test_nonneg (choose : List Bool → Quadrature) (a b : Gauss) (ha : normSq a ≤ 1)
    (hb : normSq b ≤ 1) (guess : List Bool → Bool) (n : Nat) (hist : List Bool) (p q : Rat)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ test choose a b guess n hist p q := by
  induction n generalizing hist p q with
  | zero => simp only [test, risk]; split <;> assumption
  | succ n ih =>
    rw [test_succ]
    exact Rat.add_nonneg
      (ih _ _ _ (Rat.mul_nonneg hp (coin_nonneg (unit_sq _ a ha) _))
        (Rat.mul_nonneg hq (coin_nonneg (unit_sq _ b hb) _)))
      (ih _ _ _ (Rat.mul_nonneg hp (coin_nonneg (unit_sq _ a ha) _))
        (Rat.mul_nonneg hq (coin_nonneg (unit_sq _ b hb) _)))

/-- Una prova con medie `x`, `y` di quadrato al più `T < 1`: c'è una
perdita `k' ≤ k` che soddisfa la forma quadratica di
`Universe.AdaptivePhase.combine`, se `(x − y)² ≤ 2k(1 − T)`. -/
theorem unequal_shape (x y T k : Rat) (hx : x * x ≤ T) (hy : y * y ≤ T) (hT : T < 1)
    (k0 : 0 ≤ k) (hk : (x - y) * (x - y) ≤ 2 * k * (1 - T)) :
    ∃ k' : Rat, k' ≤ k ∧
      (1 - 2 * k' - x * y) * (1 - 2 * k' - x * y) ≤ (1 - x * x) * (1 - y * y) := by
  have s := sq_nonneg (x - y)
  have xy : x * y ≤ T := by grind
  by_cases c : 2 * k ≤ 1 - x * y
  · refine ⟨k, Rat.le_refl, ?_⟩
    have h1 := Rat.mul_nonneg k0 (show 0 ≤ T - x * y by grind)
    have h2 := Rat.mul_nonneg k0 (show 0 ≤ 1 - x * y - 2 * k by grind)
    grind
  · refine ⟨(1 - x * y) / 2, by grind, ?_⟩
    have h := Rat.mul_nonneg (show 0 ≤ 1 - x * x by grind) (show 0 ≤ 1 - y * y by grind)
    have e : 1 - 2 * ((1 - x * y) / 2) - x * y = 0 := by grind
    rw [e]
    grind

/-- Il prodotto di errore e successo lungo l'albero delle decisioni, per
due coerenze di modulo qualunque sotto `T < 1`. -/
theorem test_product (choose : List Bool → Quadrature) (a b : Gauss) (T k : Rat)
    (ha : normSq a ≤ T) (hb : normSq b ≤ T) (hT : T < 1) (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (hk : normSq (a - b) ≤ 2 * k * (1 - T)) (guess : List Bool → Bool) (n : Nat)
    (hist : List Bool) (p q : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * q * survival k n ≤ test choose a b guess n hist p q *
      test choose a b (fun h => !guess h) n hist p q := by
  have a1 : normSq a ≤ 1 := by grind
  have b1 : normSq b ≤ 1 := by grind
  induction n generalizing hist p q with
  | zero =>
    simp only [test, risk, survival]
    by_cases h : guess hist = true <;> simp_all <;> grind
  | succ n ih =>
    obtain ⟨x, ex⟩ : ∃ x : Rat, x = quadrature (choose hist).1 a := ⟨_, rfl⟩
    obtain ⟨y, ey⟩ : ∃ y : Rat, y = quadrature (choose hist).1 b := ⟨_, rfl⟩
    have hx : x * x ≤ T := ex ▸ Rat.le_trans (quadrature_sq _ a) ha
    have hy : y * y ≤ T := ey ▸ Rat.le_trans (quadrature_sq _ b) hb
    have hd : (x - y) * (x - y) ≤ 2 * k * (1 - T) := by
      rw [ex, ey, quadrature_sub]
      exact Rat.le_trans (quadrature_sq _ (a - b)) hk
    obtain ⟨k', le, shape⟩ := unequal_shape x y T k hx hy hT k0 hd
    let L := p * q * survival k n
    have hL : 0 ≤ L := Rat.mul_nonneg (Rat.mul_nonneg hp hq) (survival_nonneg k k1 n)
    have x1 : x * x ≤ 1 := by grind
    have y1 : y * y ≤ 1 := by grind
    have step (o : Bool) :
        0 ≤ test choose a b guess n (hist ++ [o]) (p * coin x o) (q * coin y o) ∧
        0 ≤ test choose a b (fun h => !guess h) n (hist ++ [o]) (p * coin x o) (q * coin y o) ∧
        L * (coin x o * coin y o) ≤
          test choose a b guess n (hist ++ [o]) (p * coin x o) (q * coin y o) *
          test choose a b (fun h => !guess h) n (hist ++ [o]) (p * coin x o) (q * coin y o) := by
      have hpo := Rat.mul_nonneg hp (coin_nonneg x1 o)
      have hqo := Rat.mul_nonneg hq (coin_nonneg y1 o)
      refine ⟨test_nonneg choose a b a1 b1 guess n _ _ _ hpo hqo,
        test_nonneg choose a b a1 b1 _ n _ _ _ hpo hqo, ?_⟩
      have h := ih (hist ++ [o]) (p * coin x o) (q * coin y o) hpo hqo
      exact Rat.le_trans (show L * (coin x o * coin y o) ≤
          p * coin x o * (q * coin y o) * survival k n by dsimp [L]; grind) h
    obtain ⟨e0, c0, h0⟩ := step false
    obtain ⟨e1, c1, h1⟩ := step true
    have h := combine _ _ _ _ L x y k' e0 c0 e1 c1 hL x1 y1 shape h0 h1
    have m := Rat.mul_nonneg hL (show 0 ≤ k - k' by grind)
    rw [test_succ, test_succ, ← ex, ← ey]
    change p * q * (survival k n * (1 - k)) ≤ _
    exact Rat.le_trans (show p * q * (survival k n * (1 - k)) ≤ L * (1 - k') by
      dsimp [L] at m ⊢; grind) h

/-- Limite necessario per ogni strategia adattiva, senza ipotesi sul
guadagno e senza moduli uguali: se `T < 1` maggiora `|a|²` e `|a'|²`,
allora `2 (1 − T) (1 − W)² ≤ n |a − a'|²`. -/
theorem adaptive_amplitude_samples (choose : List Bool → Quadrature) (a b : Gauss) (T : Rat)
    (ha : normSq a ≤ T) (hb : normSq b ≤ T) (hT : T < 1) (guess : List Bool → Bool) (n : Nat) :
    let W := test choose a b guess n [] 1 1
    2 * (1 - T) * ((1 - W) * (1 - W)) ≤ n * normSq (a - b) := by
  intro W
  obtain ⟨D, eD⟩ : ∃ D : Rat, D = normSq (a - b) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := eD ▸ normSq_nonneg (a - b)
  have a1 : normSq a ≤ 1 := by grind
  have b1 : normSq b ≤ 1 := by grind
  have one0 : (0 : Rat) ≤ 1 := by decide +kernel
  have W0 : 0 ≤ W := test_nonneg choose a b a1 b1 guess n [] 1 1 one0 one0
  have C0 := test_nonneg choose a b a1 b1 (fun h => !guess h) n [] 1 1 one0 one0
  have tot := risk_total choose 1 a b guess n [] 1 1
  change W + test choose a b (fun h => !guess h) n [] 1 1 = 1 + 1 at tot
  rw [← eD]
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  cases n with
  | zero =>
    have e : W = 1 := by
      simp only [W, test, risk]
      split <;> rfl
    rw [e]
    have := Rat.mul_nonneg n0 D0
    grind
  | succ m =>
    by_cases big : 2 * (1 - T) ≤ D
    · have sq : (1 - W) * (1 - W) ≤ 1 := by
        have := Rat.mul_nonneg W0 (show 0 ≤ 2 - W by grind)
        grind
      have h1 := Rat.mul_le_mul_of_nonneg_left sq (show 0 ≤ 2 * (1 - T) by grind)
      have h2 : (1 : Rat) ≤ (m + 1 : Nat) := by
        have : (0 : Rat) ≤ m := Rat.natCast_nonneg
        rw [Rat.natCast_add]
        change 1 ≤ (m : Rat) + 1
        grind
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 D0
      grind
    · have t0 : 2 * (1 - T) ≠ 0 := by grind
      have hi := Rat.mul_inv_cancel _ t0
      have i0 : 0 < (2 * (1 - T))⁻¹ := Rat.inv_pos.mpr (by grind)
      obtain ⟨k, ek⟩ : ∃ k : Rat, k = D * (2 * (1 - T))⁻¹ := ⟨_, rfl⟩
      have k0 : 0 ≤ k := ek ▸ Rat.mul_nonneg D0 (Rat.le_of_lt i0)
      have back : 2 * k * (1 - T) = D := by
        have : 2 * k * (1 - T) = D * (2 * (1 - T) * (2 * (1 - T))⁻¹) := by rw [ek]; grind
        rw [this, hi, Rat.mul_one]
      have k1 : k ≤ 1 := by
        apply Classical.byContradiction
        intro c
        have := Rat.mul_pos (show 0 < k - 1 by grind) (show 0 < 2 * (1 - T) by grind)
        grind
      have h := test_product choose a b T k ha hb hT k0 k1 (by rw [back, eD]; exact Rat.le_refl)
        guess (m + 1) [] 1 1 one0 one0
      have l := survival_linear k k0 k1 (m + 1)
      change 1 * 1 * survival k (m + 1) ≤ W * _ at h
      generalize test choose a b (fun h => !guess h) (m + 1) [] 1 1 = C at h tot
      generalize survival k (m + 1) = S at h l
      have eC : C = 2 - W := by grind
      rw [eC] at h
      have sq : (1 - W) * (1 - W) ≤ ((m + 1 : Nat) : Rat) * k := by grind
      have big := Rat.mul_le_mul_of_nonneg_left sq (show 0 ≤ 2 * (1 - T) by grind)
      have e : 2 * (1 - T) * (((m + 1 : Nat) : Rat) * k) = ((m + 1 : Nat) : Rat) * D := by
        rw [← back]; grind
      rw [e] at big
      exact big

/-- Strategia a due stadi: `m` prove lungo `first`, poi una direzione
scelta dagli esiti del primo stadio. -/
def twoStage (m : Nat) (first : Quadrature) (second : List Bool → Quadrature) :
    List Bool → Quadrature :=
  fun hist => if hist.length < m then first else second (hist.take m)

/-- Il limite vale in particolare per ogni strategia a due stadi. -/
theorem two_stage_samples (m : Nat) (first : Quadrature) (second : List Bool → Quadrature)
    (a b : Gauss) (T : Rat) (ha : normSq a ≤ T) (hb : normSq b ≤ T) (hT : T < 1)
    (guess : List Bool → Bool) (n : Nat) :
    let W := test (twoStage m first second) a b guess n [] 1 1
    2 * (1 - T) * ((1 - W) * (1 - W)) ≤ n * normSq (a - b) :=
  adaptive_amplitude_samples _ a b T ha hb hT guess n

/-! Guadagno nullo e limite inferiore al guadagno. -/

/-- Con guadagno zero nessuna strategia adattiva distingue due fasi:
`W = 1`, cioè errore `1/2`, per ogni numero di prove. -/
theorem zero_gain_blind (choose : List Bool → Quadrature) (z w : Gauss)
    (guess : List Bool → Bool) (n : Nat) : risk choose 0 z w guess n [] 1 1 = 1 := by
  have h := equal_modulus_samples choose 0 0 rfl (by decide +kernel) guess n
  rw [risk_eq_test, Gauss.zero_mul, Gauss.zero_mul]
  change 4 * ((1 - test choose 0 0 guess n [] 1 1) * (1 - test choose 0 0 guess n [] 1 1)) ≤
    n * normSq ((0 : Gauss) - 0) at h
  have e : normSq ((0 : Gauss) - 0) = 0 := by decide +kernel
  rw [e] at h
  generalize test choose 0 0 guess n [] 1 1 = W at h
  have u := le_of_sq (a := 1 - W) (b := 0) Rat.le_refl (by grind)
  have v := le_of_sq (a := W - 1) (b := 0) Rat.le_refl (by grind)
  grind

/-- Distinguere una coerenza `a` da zero: `2 (1 − T) (1 − W)² ≤ n |a|²`. -/
theorem zero_gain_test (choose : List Bool → Quadrature) (a : Gauss) (T : Rat)
    (ha : normSq a ≤ T) (hT : T < 1) (guess : List Bool → Bool) (n : Nat) :
    let W := test choose a 0 guess n [] 1 1
    2 * (1 - T) * ((1 - W) * (1 - W)) ≤ n * normSq a := by
  have h := adaptive_amplitude_samples choose a 0 T ha
    (Rat.le_trans (by decide +kernel) (Rat.le_trans (normSq_nonneg a) ha)) hT guess n
  have e : a - 0 = a := by ext <;> simp <;> grind
  rwa [e] at h

/-- Se `n |g|² ≤ 1/4`, ogni strategia adattiva fra due fasi ha `W ≥ 1/2`:
errore almeno `1/4`. -/
theorem gain_floor (choose : List Bool → Quadrature) (g z w : Gauss) (hg : normSq g ≤ 1)
    (hz : normSq z = 1) (hw : normSq w = 1) (guess : List Bool → Bool) (n : Nat)
    (small : (n : Rat) * normSq g ≤ 1/4) :
    1/2 ≤ risk choose g z w guess n [] 1 1 := by
  have h := adaptive_samples choose g z w (normSq g) Rat.le_refl hg hz hw guess n
  have par := parallelogram z w
  have pos := normSq_nonneg (z + w)
  have d4 : normSq (z - w) ≤ 4 := by grind
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have m := Rat.mul_le_mul_of_nonneg_left d4 (Rat.mul_nonneg n0 (normSq_nonneg g))
  change 4 * ((1 - risk choose g z w guess n [] 1 1) * (1 - risk choose g z w guess n [] 1 1)) ≤ _
    at h
  generalize risk choose g z w guess n [] 1 1 = W at h ⊢
  have u := le_of_sq (a := 1 - W) (b := 1/2) (by decide +kernel) (by grind)
  grind

private theorem small_gain (m q : Rat) (m0 : 0 ≤ m) (q0 : 0 ≤ q)
    (e : (m + 1) * (m + 1) * q = 1/4) : m * q ≤ 1/4 ∧ q ≤ 1 := by
  have a := Rat.mul_nonneg (show 0 ≤ m * m + m + 1 by
    have := Rat.mul_nonneg m0 m0; grind) q0
  have b := Rat.mul_nonneg (show 0 ≤ m * m + 2 * m by
    have := Rat.mul_nonneg m0 m0; grind) q0
  have e1 : (m + 1) * (m + 1) * q ≤ 1/4 := by rw [e]; exact Rat.le_refl
  constructor <;> grind

/-- Nessun numero di copie basta per tutti i guadagni non nulli: per ogni
`n` c'è un guadagno reale positivo con `W ≥ 1/2` per ogni strategia. -/
theorem no_uniform_samples (n : Nat) :
    ∃ g : Gauss, g ≠ 0 ∧ ∀ (choose : List Bool → Quadrature) (z w : Gauss),
      normSq z = 1 → normSq w = 1 → ∀ guess : List Bool → Bool,
        1/2 ≤ risk choose g z w guess n [] 1 1 := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have m0 : (n : Rat) + 1 ≠ 0 := by grind
  have hi := Rat.mul_inv_cancel _ m0
  have i0 : 0 < ((n : Rat) + 1)⁻¹ := Rat.inv_pos.mpr (by grind)
  obtain ⟨c, ec⟩ : ∃ c : Rat, c = ((n : Rat) + 1)⁻¹ / 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by grind
  have mc : ((n : Rat) + 1) * c = 1/2 := by rw [ec]; grind
  have cc := sq_nonneg c
  have e : ((n : Rat) + 1) * ((n : Rat) + 1) * (c * c) = 1/4 := by
    have : ((n : Rat) + 1) * ((n : Rat) + 1) * (c * c) =
        (((n : Rat) + 1) * c) * (((n : Rat) + 1) * c) := by grind
    rw [this, mc]; decide +kernel
  obtain ⟨small, one⟩ := small_gain n (c * c) n0 cc e
  have norm : normSq (⟨c, 0⟩ : Gauss) = c * c := by simp [normSq]; grind
  refine ⟨⟨c, 0⟩, fun h => ?_, fun choose z w hz hw guess => ?_⟩
  · have := congrArg Gauss.re h
    change c = 0 at this
    grind
  · exact gain_floor choose _ z w (by rw [norm]; exact one) hz hw guess n
      (by rw [norm]; exact small)

/-! Limite sufficiente: una regola che non usa il guadagno. -/

/-- Sceglie `z` contro `w` dal segno di `Re(conj(z − w) â)`. -/
def prefers (z w : Gauss) (n : Nat) (o : List Bool × List Bool) : Bool :=
  decide (0 ≤ ((z - w).conj * amplitude n o).re)

private theorem tail_event (X N E r : Rat) (hN : 0 ≤ N) (hc0 : 0 ≤ r * N / 2)
    (hX : r * N / 2 ≤ X) (hCS : X * X ≤ N * E) (hE : 0 ≤ E) : r * r * N / 4 ≤ E := by
  by_cases z : N = 0
  · rw [z]; grind
  · apply Classical.byContradiction
    intro lt
    have h1 := Rat.mul_pos (show 0 < N by grind) (show 0 < r * r * N / 4 - E by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ X - r * N / 2 by grind)
      (show 0 ≤ X + r * N / 2 by grind)
    grind

private theorem cauchy_re (d e : Gauss) :
    (d.conj * e).re * (d.conj * e).re ≤ normSq d * normSq e := by
  have := sq_nonneg (d.re * e.im - d.im * e.re)
  simp only [normSq, Gauss.conj, Gauss.re_mul]
  grind

/-- Markov sull'evento `Re(conj(z − w) â) ≤ 0`, quando la verità è `r z`. -/
private theorem rule_bound (r : Rat) (hr : 0 ≤ r) (hr1 : r ≤ 1) (z w : Gauss)
    (hz : normSq z = 1) (hw : normSq w = 1) (n : Nat) (hn : (n : Rat) ≠ 0)
    (E : List Bool × List Bool → Bool)
    (hE : ∀ o, E o = true → ((z - w).conj * amplitude n o).re ≤ 0) :
    let a : Gauss := ⟨r, 0⟩ * z
    (n : Rat) * (r * r * normSq (z - w)) * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if E o then joint a.re a.im n o else 0) ≤ 4 * (2 - r * r) := by
  intro a
  have na : normSq a = r * r := by
    simp only [a, normSq_mul, hz]
    simp [normSq]
    grind
  have a1 : normSq a ≤ 1 := by
    have := Rat.mul_nonneg hr (show 0 ≤ 1 - r by grind)
    grind
  have t := amplitude_tail a a1 n hn (r * r * normSq (z - w) / 4)
  rw [na] at t
  have le : sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if E o then joint a.re a.im n o else 0) ≤
      sum (pairs (outcomes n) (outcomes n)) (fun o =>
        if r * r * normSq (z - w) / 4 ≤ normSq (amplitude n o - a) then joint a.re a.im n o
        else 0) := by
    apply sum_le
    intro o _
    have p0 := joint_nonneg a a1 n o
    by_cases h : E o = true
    · have neg := hE o h
      have cs := cauchy_re (z - w) (a - amplitude n o)
      have flip : normSq (a - amplitude n o) = normSq (amplitude n o - a) := by
        simp only [normSq, Gauss.re_sub, Gauss.im_sub]; grind
      have mean : ((z - w).conj * a).re = r * normSq (z - w) / 2 := by
        simp only [a, normSq, Gauss.conj, Gauss.re_mul, Gauss.im_mul, Gauss.re_sub,
          Gauss.im_sub] at hz hw ⊢
        grind
      have lin : ((z - w).conj * (a - amplitude n o)).re =
          ((z - w).conj * a).re - ((z - w).conj * amplitude n o).re := by
        simp only [Gauss.conj, Gauss.re_mul, Gauss.re_sub, Gauss.im_sub]; grind
      have N0 := normSq_nonneg (z - w)
      have ev := tail_event _ (normSq (z - w)) (normSq (a - amplitude n o)) r N0
        (by have := Rat.mul_nonneg hr N0; grind) (by rw [lin, mean]; grind) cs
        (normSq_nonneg _)
      rw [flip] at ev
      simp only [h, ev, ↓reduceIte]
      exact Rat.le_refl
    · simp only [h]; split <;> grind
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have s0 := Rat.mul_nonneg (Rat.mul_nonneg hr hr) (normSq_nonneg (z - w))
  have m := Rat.mul_le_mul_of_nonneg_left le (Rat.mul_nonneg n0 s0)
  grind

/-- Regola senza guadagno. La verità è `a = r z`, con `r ≥ 0` reale ignoto
e `z` unitario; l'alternativa ha fase `w` e guadagno qualunque. La regola
sbaglia con probabilità al più `4 (2 − r²) / (n r² |z − w|²)`. Per `r = 0`
il limite è vuoto, come deve (`zero_gain_blind`). -/
theorem gain_free_rule (r : Rat) (hr : 0 ≤ r) (hr1 : r ≤ 1) (z w : Gauss) (hz : normSq z = 1)
    (hw : normSq w = 1) (n : Nat) (hn : (n : Rat) ≠ 0) :
    let a : Gauss := ⟨r, 0⟩ * z
    (n : Rat) * (r * r * normSq (z - w)) * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then 0 else joint a.re a.im n o) ≤ 4 * (2 - r * r) := by
  intro a
  have h := rule_bound r hr hr1 z w hz hw n hn (fun o => !prefers z w n o) fun o ho => by
    simp only [prefers, Bool.not_eq_true', decide_eq_false_iff_not] at ho
    grind
  have e : sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then 0 else joint a.re a.im n o) =
      sum (pairs (outcomes n) (outcomes n)) (fun o =>
        if (!prefers z w n o) = true then joint a.re a.im n o else 0) :=
    sum_congr _ _ _ fun o _ => by cases prefers z w n o <;> rfl
  rw [e]
  exact h

/-- Lo stesso quando la verità è l'altra ipotesi, `a' = r' w`, con il suo
guadagno `r'`: i due moduli possono essere diversi. -/
theorem gain_free_rule_other (r : Rat) (hr : 0 ≤ r) (hr1 : r ≤ 1) (z w : Gauss)
    (hz : normSq z = 1) (hw : normSq w = 1) (n : Nat) (hn : (n : Rat) ≠ 0) :
    let b : Gauss := ⟨r, 0⟩ * w
    (n : Rat) * (r * r * normSq (z - w)) * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then joint b.re b.im n o else 0) ≤ 4 * (2 - r * r) := by
  intro b
  have h := rule_bound r hr hr1 w z hw hz n hn (fun o => prefers z w n o) fun o ho => by
    simp only [prefers, decide_eq_true_eq] at ho
    simp only [Gauss.conj, Gauss.re_mul, Gauss.re_sub, Gauss.im_sub] at ho ⊢
    grind
  have flip : normSq (w - z) = normSq (z - w) := by
    simp only [normSq, Gauss.re_sub, Gauss.im_sub]; grind
  rw [flip] at h
  exact h

/-- Con un limite inferiore `r₀ ≤ r` al guadagno: errore al più
`8 / (n r₀² |z − w|²)`, quindi bastano `n ≥ 8 / (ε r₀² |z − w|²)` prove
per asse. Il limite inferiore è necessario (`no_uniform_samples`). -/
theorem gain_free_samples (r0 r : Rat) (h0 : 0 ≤ r0) (hr : r0 ≤ r) (hr1 : r ≤ 1) (z w : Gauss)
    (hz : normSq z = 1) (hw : normSq w = 1) (n : Nat) (hn : (n : Rat) ≠ 0) :
    let a : Gauss := ⟨r, 0⟩ * z
    (n : Rat) * (r0 * r0 * normSq (z - w)) * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then 0 else joint a.re a.im n o) ≤ 8 := by
  intro a
  have r00 : 0 ≤ r := Rat.le_trans h0 hr
  have h := gain_free_rule r r00 hr1 z w hz hw n hn
  have na : normSq a = r * r := by
    simp only [a, normSq_mul, hz]
    simp [normSq]
    grind
  have a1 : normSq a ≤ 1 := by
    have := Rat.mul_nonneg r00 (show 0 ≤ 1 - r by grind)
    grind
  have e0 : 0 ≤ sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then 0 else joint a.re a.im n o) :=
    sum_nonneg _ _ fun o _ => by
      have := joint_nonneg a a1 n o
      split <;> grind
  change (n : Rat) * (r * r * normSq (z - w)) * sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then 0 else joint a.re a.im n o) ≤ _ at h
  generalize sum (pairs (outcomes n) (outcomes n)) (fun o =>
      if prefers z w n o then 0 else joint a.re a.im n o) = S at h e0 ⊢
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have sq : r0 * r0 ≤ r * r := by
    have := Rat.mul_le_mul_of_nonneg_left hr h0
    have := Rat.mul_le_mul_of_nonneg_right hr r00
    grind
  have k := Rat.mul_le_mul_of_nonneg_right sq
    (Rat.mul_nonneg (Rat.mul_nonneg n0 (normSq_nonneg (z - w))) e0)
  have rr := sq_nonneg r
  grind

/-! La direzione della stima non è razionale. -/

/-- Con una prova per asse la stima ha modulo quadro 2 per ogni esito:
nessun razionale di Gauss unitario ne è la direzione. -/
theorem direction_irrational :
    ∀ o ∈ pairs (outcomes 1) (outcomes 1),
      ¬∃ (s : Rat) (u : Gauss), normSq u = 1 ∧ amplitude 1 o = ⟨s, 0⟩ * u := by
  intro o ho ⟨s, u, hu, e⟩
  have h := one_copy_blind o ho
  rw [e, normSq_mul, hu] at h
  have : s * s = 2 := by simp [normSq] at h; grind
  exact VisibilityCut.irrational s this

/-- Il rischio dello stimatore `r â`, con una prova per asse, per ogni
scala razionale `r` e ogni fase `z`. -/
theorem scaled_direction_risk (a z : Gauss) (r : Rat) :
    sum (pairs (outcomes 1) (outcomes 1)) (fun o =>
      joint a.re a.im 1 o * normSq ((⟨r, 0⟩ : Gauss) * amplitude 1 o - z)) =
      2 * (r * r) - 2 * r * (a.re * z.re + a.im * z.im) + normSq z := by
  simp [pairs, outcomes, ReaderIndependence.words, sum, joint, PhaseEstimator.axisLaw, run, coin,
    amplitude, score, normSq]
  grind

/-- La scala che normalizza la stima non è razionale. -/
theorem no_rational_normalizer : ¬∃ r : Rat, 2 * (r * r) = 1 := by
  intro ⟨r, h⟩
  exact VisibilityCut.irrational (2 * r) (by grind)

/-- Ostruzione. Con `a = V z`, `|z| = 1` e `2r² = 1`, il rischio qui sopra
vale `R = 2 − 2rV`, quindi `(2 − R)² = 2V²`. Per `V ≠ 0` razionale nessun
razionale lo soddisfa: il rischio esatto della direzione, `2 − √2 V`, è
irrazionale in ogni punto razionale con guadagno non nullo. -/
theorem direction_risk_irrational (V : Rat) (hV : V ≠ 0) :
    ¬∃ R : Rat, (2 - R) * (2 - R) = 2 * (V * V) := by
  intro ⟨R, h⟩
  have hi := Rat.mul_inv_cancel _ hV
  apply VisibilityCut.irrational ((2 - R) * V⁻¹)
  have : (2 - R) * V⁻¹ * ((2 - R) * V⁻¹) = (2 - R) * (2 - R) * (V⁻¹ * V⁻¹) := by grind
  rw [this, h]
  have : 2 * (V * V) * (V⁻¹ * V⁻¹) = 2 * ((V * V⁻¹) * (V * V⁻¹)) := by grind
  rw [this, hi]
  decide +kernel

/-- A `a = 3/5`, `z = 1`: il rischio di `r â` è `2r² − (6/5) r + 1`. -/
theorem direction_point (r : Rat) :
    sum (pairs (outcomes 1) (outcomes 1)) (fun o =>
      joint (3/5) 0 1 o * normSq ((⟨r, 0⟩ : Gauss) * amplitude 1 o - 1)) =
      2 * (r * r) - 6/5 * r + 1 := by
  have h := scaled_direction_risk ⟨3/5, 0⟩ 1 r
  simp only [Gauss.re_one, Gauss.im_one] at h
  rw [h]
  have : normSq (1 : Gauss) = 1 := by decide +kernel
  rw [this]
  grind

end Universe.AdaptiveGain
