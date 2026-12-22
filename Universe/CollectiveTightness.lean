/-
Moduli diversi e strettezza dei limiti di `Universe.CollectiveCopies`.

Una copia è `ρ_a = [[1, conj a], [a, 1]] / 2`, con `A = |a|²` e `B = |b|²`.

* Certificato di fedeltà per moduli qualunque. Per un razionale `λ ≥ 0` con
  `λ² (1 − A) ≤ 1 − B` sia `f = (1 + Re(conj a · b) + λ (1 − A)) / 2`. Per ogni
  effetto congiunto su `n` copie indipendenti `(1 − W)² ≤ 1 − f^n`
  (`joint_fidelity`). Quando `λ² (1 − A) = 1 − B` il numero `f` è la fedeltà
  esatta di una copia; altrimenti è un suo minorante razionale.
* Con `λ = 1` e `B ≤ A`: `1 − f = |a − b|² / 4 + (A − B) / 4`
  (`joint_unequal`), quindi `4 (1 − W)² ≤ n (|a − b|² + ||a|² − |b|²|)`
  (`joint_unequal_samples`). Il termine `||a|² − |b|²|` non si può togliere:
  `linear_fails`.
* Stati puri, tre copie, `a = 1`, `b = i`: nessun effetto razionale raggiunge
  il limite `7/8` (`pure_strict`), un proiettore razionale gli arriva vicino
  (`pure_near`).
* Tre copie antipodali `±3/5`: l'ottimo congiunto è `1 − W = 99/125`, quello
  del voto a maggioranza su misure locali fissate (`three_copies_optimum`).

Il certificato è `S = ρ_b + λ adj(ρ_a)`: vale
`S ρ_a S + μ adj(ρ_a) = f ρ_b` e `Tr(ρ_a S) = f`, con
`μ = ((1 − B) − λ² (1 − A)) / 4 ≥ 0`. Il blocco
`[[ρ_a, ρ_a S], [S ρ_a, f ρ_b]]` è una somma di quattro termini di Kraus.
-/
import Universe.CollectiveCopies

namespace Universe.CollectiveTightness

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg le_of_sq)
open Universe.LocalRecovery (normSq normSq_nonneg normSq_mul)
open Universe.CollectiveMeasurements (half psd2 mul_le)
open Universe.AdaptivePhase (survival)
open Universe.CollectiveCopies

/-! ## Somma di blocchi positivi -/

theorem contr_add (R₁ R₂ : M2) (E : Op) :
    contr (fun s t => R₁ s t + R₂ s t) E = fun i j => contr R₁ E i j + contr R₂ E i j := by
  funext i j
  simp only [contr, sum2]
  ext <;> simp <;> grind

/-- La somma di due blocchi che conservano la positività la conserva. -/
theorem good_add (R₁ R₂ : Bool → Bool → M2) (h₁ : Good R₁) (h₂ : Good R₂) :
    Good (fun α β s t => R₁ α β s t + R₂ α β s t) := by
  intro n B h v
  have e : bform n (step (fun α β s t => R₁ α β s t + R₂ α β s t) B) v =
      bform n (step R₁ B) v + bform n (step R₂ B) v := by
    simp only [bform, step, contr_add, form_add, sum2]
    ext <;> simp <;> grind
  have p₁ := h₁ n B h v
  have p₂ := h₂ n B h v
  rw [e]
  simp
  grind

/-! ## Il certificato per moduli qualunque -/

/-- `1 − f`, con `f = (1 + Re(conj a · b) + λ (1 − |a|²)) / 2`. -/
def infidelity (a b : Gauss) (l : Rat) : Rat :=
  (1 - (a.conj * b).re - l * (1 - normSq a)) / 2

/-- Il resto `μ = ((1 − |b|²) − λ² (1 − |a|²)) / 4`. -/
def slack (a b : Gauss) (l : Rat) : Rat := ((1 - normSq b) - l * l * (1 - normSq a)) / 4

/-- `x = (1, a)` e `S x`, con `S = ρ_b + λ adj(ρ_a)`. -/
def cvec1 (a b : Gauss) (l : Rat) : Bool → Bool → Gauss
  | false, false => 1
  | false, true => a
  | true, false => half (⟨1 + l - l * normSq a, 0⟩ + b.conj * a)
  | true, true => half (a + b)

/-- `e = (0, 1)` e `S e`. -/
def cvec2 (a b : Gauss) (l : Rat) : Bool → Bool → Gauss
  | false, false => 0
  | false, true => 1
  | true, false => half (b - ⟨l, 0⟩ * a).conj
  | true, true => ⟨(1 + l) / 2, 0⟩

/-- `(1, −a)` sul secondo blocco: con `cvec4` dà `adj(ρ_a)`. -/
def cvec3 (a : Gauss) : Bool → Bool → Gauss
  | false, _ => 0
  | true, false => 1
  | true, true => -a

def cvec4 : Bool → Bool → Gauss
  | false, _ => 0
  | true, false => 0
  | true, true => 1

/-- Il blocco `[[ρ_a, ρ_a S], [S ρ_a, S ρ_a S + μ adj(ρ_a)]]`. -/
def cert (a b : Gauss) (l : Rat) : Bool → Bool → M2 := fun α β s t =>
  kraus (1 / 2) ((1 - normSq a) / 2) (cvec1 a b l) (cvec2 a b l) α β s t +
    kraus (slack a b l / 2) (slack a b l * (1 - normSq a) / 2) (cvec3 a) cvec4 α β s t

theorem cert_good (a b : Gauss) (l : Rat) (ha : normSq a ≤ 1)
    (hl : l * l * (1 - normSq a) ≤ 1 - normSq b) : Good (cert a b l) := by
  have m0 : 0 ≤ slack a b l := by simp only [slack]; grind
  apply good_add
  · exact kraus_good _ _ _ _ (by decide +kernel) (by grind)
  · refine kraus_good _ _ _ _ (by grind) ?_
    have := Rat.mul_nonneg m0 (show 0 ≤ 1 - normSq a by grind)
    grind

theorem cert_ff (a b : Gauss) (l : Rat) : cert a b l false false = copy a := by
  funext s t
  cases s <;> cases t <;> ext <;>
    simp [cert, kraus, cvec1, cvec2, cvec3, cvec4, copy, half, Gauss.conj, normSq] <;> grind

/-- `S ρ_a S + μ adj(ρ_a) = f ρ_b`, senza ipotesi. -/
theorem cert_tt (a b : Gauss) (l : Rat) :
    cert a b l true true = fun s t => ⟨1 - infidelity a b l, 0⟩ * copy b s t := by
  funext s t
  cases s <;> cases t <;> ext <;>
    simp [cert, kraus, cvec1, cvec2, cvec3, cvec4, copy, half, Gauss.conj, normSq, slack,
      infidelity] <;> grind

/-- `Tr(ρ_a S) = f`. -/
theorem cert_tr (a b : Gauss) (l : Rat) :
    tr2 (cert a b l true false) = ⟨1 - infidelity a b l, 0⟩ ∧
      tr2 (cert a b l false true) = ⟨1 - infidelity a b l, 0⟩ := by
  constructor <;> ext <;>
    simp [tr2, cert, kraus, cvec1, cvec2, cvec3, cvec4, half, Gauss.conj, normSq,
      infidelity] <;> grind

theorem infidelity_le (a b : Gauss) (l : Rat) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (l0 : 0 ≤ l) : infidelity a b l ≤ 1 := by
  have s := normSq_nonneg (a + b)
  have m := Rat.mul_nonneg l0 (show 0 ≤ 1 - normSq a by grind)
  simp [infidelity, normSq, Gauss.conj] at s m ha hb ⊢
  grind

/-- `n` copie, moduli qualunque, effetto congiunto qualunque: Fuchs e van de
Graaf con il minorante razionale `f` della fedeltà di una copia. -/
theorem joint_fidelity (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (l : Rat) (l0 : 0 ≤ l) (hl : l * l * (1 - normSq a) ≤ 1 - normSq b)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    (1 - W) * (1 - W) ≤ 1 - survival (infidelity a b l) n := by
  intro W
  have hR := cert_good a b l ha hl
  have q1 := psd2 _ _ _ (quad (cert a b l) hR n E hE.nonneg)
  have q2 := psd2 _ _ _ (quad (cert a b l) hR n (compl E) (compl_nonneg hE))
  obtain ⟨t10, t01⟩ := cert_tr a b l
  obtain ⟨Q0, Q1⟩ := accept_bounds b hb n E hE
  have F0 := AdaptivePhase.survival_nonneg _ (infidelity_le a b l ha hb l0) n
  rw [cert_ff, cert_tt, trn_scale] at q1 q2
  simp only [trn_compl, trn_one _ 0 (copy_tr a), trn_one _ _ t10, trn_one _ _ t01,
    trn_one _ 0 (copy_tr b), survival_zero] at q2
  simp only [accept] at Q0 Q1
  have e : 1 - W = (trn (copy a) n E).re - (trn (copy b) n E).re := by
    simp only [W, errorSum, accept]
    grind
  rw [e]
  generalize trn (cert a b l true false) n E = X at q1 q2
  generalize trn (cert a b l false true) n E = Y at q1 q2
  generalize trn (copy a) n E = P at q1 q2 ⊢
  generalize trn (copy b) n E = Q at q1 q2 Q0 Q1 ⊢
  generalize survival (infidelity a b l) n = F at q1 q2 F0 ⊢
  simp [normSq, Gauss.conj] at q1 q2
  obtain ⟨P0, -, l⟩ := q1
  obtain ⟨P1, -, r⟩ := q2
  exact fuchs P.re Q.re F (X.re + Y.re) (X.im - Y.im) P0 (by grind) Q0 Q1 F0 (by grind)
    (by grind)

theorem infidelity_one (a b : Gauss) :
    infidelity a b 1 = normSq (a - b) / 4 + (normSq a - normSq b) / 4 := by
  simp [infidelity, normSq, Gauss.conj]
  grind

/-- Moduli diversi con `|b| ≤ |a|`: `1 − f = |a − b|² / 4 + (|a|² − |b|²) / 4`. -/
theorem joint_unequal (a b : Gauss) (ha : normSq a ≤ 1) (hba : normSq b ≤ normSq a)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let k := normSq (a - b) / 4 + (normSq a - normSq b) / 4
    let W := errorSum a b n E
    (1 - W) * (1 - W) ≤ 1 - survival k n := by
  intro k W
  have s := joint_fidelity a b ha (by grind) 1 (by decide +kernel) (by grind) n E hE
  rw [infidelity_one] at s
  exact s

theorem errorSum_swap (a b : Gauss) (n : Nat) (E : Op) :
    (1 - errorSum b a n E) * (1 - errorSum b a n E) =
      (1 - errorSum a b n E) * (1 - errorSum a b n E) := by
  simp only [errorSum]
  grind

/-- Forma lineare per moduli qualunque: `4 (1 − W)² ≤ n (|a − b|² + D)` per
ogni maggiorante `D` di `||a|² − |b|²|`. -/
theorem joint_unequal_samples (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (D : Rat) (h1 : normSq a - normSq b ≤ D) (h2 : normSq b - normSq a ≤ D)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    4 * ((1 - W) * (1 - W)) ≤ n * (normSq (a - b) + D) := by
  intro W
  have n0 : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  have key (a b : Gauss) (ha : normSq a ≤ 1) (hba : normSq b ≤ normSq a)
      (h1 : normSq a - normSq b ≤ D) :
      4 * ((1 - errorSum a b n E) * (1 - errorSum a b n E)) ≤ n * (normSq (a - b) + D) := by
    have s := joint_unequal a b ha hba n E hE
    have k0 : 0 ≤ normSq (a - b) / 4 + (normSq a - normSq b) / 4 := by
      have := normSq_nonneg (a - b)
      grind
    have k1 := infidelity_le a b 1 ha (by grind) (by decide +kernel)
    rw [infidelity_one] at k1
    have lin := AdaptivePhase.survival_linear _ k0 k1 n
    have m := Rat.mul_le_mul_of_nonneg_left h1 n0
    change (1 - errorSum a b n E) * (1 - errorSum a b n E) ≤ _ at s
    grind
  rcases (Rat.le_total : normSq b ≤ normSq a ∨ normSq a ≤ normSq b) with h | h
  · exact key a b ha h h1
  · have s := key b a hb h h2
    rw [errorSum_swap] at s
    have e : normSq (b - a) = normSq (a - b) := by simp [normSq]; grind
    rw [e] at s
    exact s

/-- Punti di controllo. Con `a = 3/5`, `b = 0` e `λ = 5/4` il resto è zero e
`1 − f = 1/10` è l'infedeltà esatta; `λ = 1` dà `9/50`. Con `a = 1`, `b = 0`
su due copie l'effetto `|++⟩⟨++|` ha `(1 − W)² = 9/16`, sotto `1 − f² = 3/4`. -/
theorem unequal_point :
    infidelity ⟨3/5, 0⟩ 0 (5/4) = 1/10 ∧ slack ⟨3/5, 0⟩ 0 (5/4) = 0 ∧
      infidelity ⟨3/5, 0⟩ 0 1 = 9/50 ∧
      (let W := errorSum 1 0 2 (ofMat CollectiveMeasurements.bothPlus)
       (1 - W) * (1 - W) = 9/16 ∧ 1 - survival (infidelity 1 0 1) 2 = 3/4) := by
  decide +kernel

/-! ## Proiettori di rango uno -/

theorem sumN_re_nonneg (n : Nat) (f : Index → Gauss) (h : ∀ l, 0 ≤ (f l).re) :
    0 ≤ (sumN n f).re := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    have p := ih (fun l => f (false :: l)) (fun l => h _)
    have q := ih (fun l => f (true :: l)) (fun l => h _)
    simp [sumN, sum2]
    grind

theorem norm2_nonneg (n : Nat) (v : Vec) : 0 ≤ norm2 n v := by
  apply sumN_re_nonneg
  intro l
  have := sq_nonneg (v l).re
  have := sq_nonneg (v l).im
  simp [Gauss.conj]
  grind

/-- Cauchy–Schwarz sui vettori di `n` qubit. -/
theorem cauchy (n : Nat) (x v : Vec) (hN : 0 < norm2 n x) :
    normSq (sumN n fun j => (x j).conj * v j) ≤ norm2 n x * norm2 n v := by
  have p := norm2_nonneg n (fun i =>
    ⟨norm2 n x, 0⟩ * v i + (-(sumN n fun j => (x j).conj * v j)) * x i)
  have c : (sumN n fun i => (v i).conj * x i) = (sumN n fun j => (x j).conj * v j).conj := by
    rw [sumN_conj]
    congr 1; funext j
    ext <;> simp [Gauss.conj] <;> grind
  generalize hD : (sumN n fun j => (x j).conj * v j) = D at p c ⊢
  have e : (sumN n fun i => (⟨norm2 n x, 0⟩ * v i + (-D) * x i).conj *
      (⟨norm2 n x, 0⟩ * v i + (-D) * x i)) =
      ⟨norm2 n x * norm2 n x, 0⟩ * (sumN n fun i => (v i).conj * v i) +
        ((-(⟨norm2 n x, 0⟩ * D)) * (sumN n fun i => (v i).conj * x i) +
          ((-(⟨norm2 n x, 0⟩ * D.conj)) * (sumN n fun i => (x i).conj * v i) +
            ⟨normSq D, 0⟩ * (sumN n fun i => (x i).conj * x i))) := by
    simp only [← sumN_mul, ← sumN_add]
    congr 1; funext i
    ext <;> simp [Gauss.conj, normSq] <;> grind
  change 0 ≤ (sumN n fun i => (⟨norm2 n x, 0⟩ * v i + (-D) * x i).conj *
    (⟨norm2 n x, 0⟩ * v i + (-D) * x i)).re at p
  rw [e, c, hD] at p
  have nx : (sumN n fun i => (x i).conj * x i).re = norm2 n x := rfl
  have nv : (sumN n fun i => (v i).conj * v i).re = norm2 n v := rfl
  generalize (sumN n fun i => (x i).conj * x i) = SX at p nx
  generalize (sumN n fun i => (v i).conj * v i) = SV at p nv
  generalize norm2 n x = N at p hN nx ⊢
  generalize norm2 n v = V at p nv ⊢
  clear e c hD
  subst nx nv
  simp [normSq, Gauss.conj] at p ⊢
  apply Rat.not_lt.mp
  intro lt
  have := Rat.mul_pos hN (show 0 < D.re * D.re + D.im * D.im - SX.re * SV.re by grind)
  grind

/-- `c |x⟩⟨x|` è un effetto quando `c ⟨x, x⟩ ≤ 1`. -/
theorem rank1_effect (n : Nat) (c : Rat) (x : Vec) (hc : 0 ≤ c) (hN : 0 < norm2 n x)
    (h : c * norm2 n x ≤ 1) : Effect n (rank1 c x) := by
  refine ⟨rank1_nonneg n c x hc, fun v => ?_⟩
  have cs := cauchy n x v hN
  have e : (sumN n fun i => (v i).conj * x i) = (sumN n fun j => (x j).conj * v j).conj := by
    rw [sumN_conj]
    congr 1; funext j
    ext <;> simp [Gauss.conj] <;> grind
  rw [rank1_form, e]
  generalize (sumN n fun j => (x j).conj * v j) = D at cs ⊢
  have v0 := norm2_nonneg n v
  have m1 := Rat.mul_le_mul_of_nonneg_left cs hc
  have m2 := Rat.mul_le_mul_of_nonneg_right h v0
  simp [normSq, Gauss.conj] at cs m1 ⊢
  grind

/-! ## Stati puri: il limite non è raggiunto sui razionali -/

private theorem even_root (a : Int) (h : (a * a) % 2 = 0) : a = 2 * (a / 2) := by
  rw [Int.mul_emod] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with e | e <;> rw [e] at h <;> omega

private theorem descent (a b : Int) (hb : 0 < b) (h : a * a = 14 * (b * b)) : False := by
  have ha := even_root a (by rw [h]; omega)
  have he : 7 * (b * b) = 2 * ((a / 2) * (a / 2)) := by rw [ha] at h; grind
  have h2 := even_root b (by omega)
  exact descent (a / 2) (b / 2) (by omega) (by rw [h2] at he; grind)
termination_by b.toNat
decreasing_by omega

/-- Nessun razionale ha quadrato `7/8`. -/
theorem no_root (r : Rat) : r * r ≠ 7 / 8 := by
  intro h
  have hp := Int.natCast_pos.mpr r.den_pos
  have hn : (↑(r.den : Int) : Rat) ≠ 0 := by
    intro e
    have := Rat.intCast_inj.mp (show (↑(r.den : Int) : Rat) = ↑(0 : Int) from e)
    omega
  have e := r.num_divInt_den
  rw [Rat.divInt_eq_div] at e
  have hh : r * (↑(r.den : Int) : Rat) = ↑r.num := by
    exact (congrArg (fun x : Rat => x * (↑(r.den : Int) : Rat)) e.symm).trans
      (Rat.div_mul_cancel hn)
  apply descent (4 * r.num) r.den hp
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, ← hh]
  grind

/-- Stati puri `a = 1`, `b = i`, tre copie: il limite `1 − (1/2)³ = 7/8` non è
raggiunto da alcun effetto razionale di Gauss. -/
theorem pure_strict (E : Op) (hE : Effect 3 E) :
    let W := errorSum 1 Gauss.i 3 E
    (1 - W) * (1 - W) < 7 / 8 := by
  intro W
  have s := joint_copies 1 Gauss.i (by decide +kernel) (by decide +kernel) 3 E hE
  have v : 1 - survival (normSq ((1 : Gauss) - Gauss.i) / 4) 3 = 7 / 8 := by decide +kernel
  change (1 - W) * (1 - W) ≤ _ at s
  rw [v] at s
  have ne := no_root (1 - W)
  grind

/-- Vettore prodotto `(1, c) ⊗ … ⊗ (1, c)`. -/
def pvec (c : Gauss) : Vec
  | [] => 1
  | s :: l => (if s then c else 1) * pvec c l

/-- `ψ_1^{⊗3} + ((1 + i)/8) ψ_i^{⊗3}`, vicino al vettore ottimo. -/
def nearVec : Vec := fun l => pvec 1 l + ⟨1/8, 1/8⟩ * pvec Gauss.i l

/-- Il proiettore razionale su `nearVec` dà `1 − W = 217/232`: il quadrato
dista dal limite `7/8` meno di `1/7000`. -/
theorem pure_near :
    let E := rank1 (4/29) nearVec
    let W := errorSum 1 Gauss.i 3 E
    Effect 3 E ∧ W = 15/232 ∧ 7/8 - 1/7000 < (1 - W) * (1 - W) := by
  refine ⟨rank1_effect 3 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel

/-! ## Coerenze reali: le copie commutano -/

/-- Peso della parola `o` nella base X per la coerenza reale `t`, con i
vettori non normalizzati di `xvec`. -/
def wt (t : Rat) : List Bool → Rat
  | [] => 1
  | o :: os => (if o then (1 + t) / 4 else (1 - t) / 4) * wt t os

theorem tail_xvec (o : Bool) (os : List Bool) (s : Bool) :
    tail (xvec (o :: os)) s = fun l => (if s && !o then -1 else 1) * xvec os l := rfl

/-- Per coerenza reale `ρ^{⊗n}` è diagonale nella base X prodotto. -/
theorem real_trace (t : Rat) (n : Nat) (E : Op) :
    trn (copy ⟨t, 0⟩) n E =
      sumN n fun o => ⟨wt t o, 0⟩ * form n E (xvec o) (xvec o) := by
  induction n generalizing E with
  | zero => simp only [trn, sumN, form, wt, xvec]; ext <;> simp [Gauss.conj] <;> grind
  | succ n ih =>
    rw [trn, ih, sumN]
    simp only [form_contr, form_succ, tail_xvec, form_scale, sum2, ← sumN_add]
    congr 1; funext o
    ext <;> simp [wt, copy, half, Gauss.conj] <;> grind

/-- Tre copie antipodali `a = 3/5`, `b = −3/5`: ogni effetto congiunto ha
`W ≥ 26/125`, il valore del voto a maggioranza di `three_copies_point`. -/
theorem three_copies_optimum (E : Op) (hE : Effect 3 E) :
    26/125 ≤ errorSum ⟨3/5, 0⟩ ⟨-3/5, 0⟩ 3 E := by
  have key (e : List Bool → Gauss) (h0 : ∀ o, o.length = 3 → 0 ≤ (e o).re)
      (h1 : ∀ o, o.length = 3 → (e o).re ≤ 8) :
      (sumN 3 fun o => ⟨wt (3/5) o, 0⟩ * e o).re -
        (sumN 3 fun o => ⟨wt (-3/5) o, 0⟩ * e o).re ≤ 99/125 := by
    have a1 := h0 [true, true, true] rfl
    have a2 := h0 [true, true, false] rfl
    have a3 := h0 [true, false, true] rfl
    have a4 := h0 [false, true, true] rfl
    have a5 := h1 [true, false, false] rfl
    have a6 := h1 [false, true, false] rfl
    have a7 := h1 [false, false, true] rfl
    have a8 := h1 [false, false, false] rfl
    have b1 := h1 [true, true, true] rfl
    have b2 := h1 [true, true, false] rfl
    have b3 := h1 [true, false, true] rfl
    have b4 := h1 [false, true, true] rfl
    have b5 := h0 [true, false, false] rfl
    have b6 := h0 [false, true, false] rfl
    have b7 := h0 [false, false, true] rfl
    have b8 := h0 [false, false, false] rfl
    simp [sumN, sum2, wt]
    grind
  have nrm (o : List Bool) (h : o.length = 3) : norm2 3 (xvec o) = 8 := by
    match o, h with
    | [a, b, c], _ => cases a <;> cases b <;> cases c <;> decide +kernel
  have b := key (fun o => form 3 E (xvec o) (xvec o)) (fun o _ => hE.nonneg _)
    (fun o h => nrm o h ▸ hE.le_one (xvec o))
  simp only [errorSum, accept, real_trace]
  grind

/-! ## Uno stato puro contro uno misto: il termine in più serve -/

/-- L'operatore con tutti gli elementi uguali a `c`. -/
def flat (c : Rat) : Op := fun _ _ => ⟨c, 0⟩

theorem trn_flat (t c : Rat) (n : Nat) :
    trn (copy ⟨t, 0⟩) n (flat c) = ⟨c * survival (-t) n, 0⟩ := by
  induction n generalizing c with
  | zero => simp only [trn, flat, survival]; ext <;> simp
  | succ n ih =>
    have e : contr (copy ⟨t, 0⟩) (flat c) = flat (c * (1 + t)) := by
      funext i j
      simp only [contr, sum2, flat, copy, half]
      ext <;> simp [Gauss.conj] <;> grind
    rw [trn, e, ih, survival]
    ext <;> simp <;> grind

theorem survival_mul (k m : Rat) (n : Nat) :
    survival k n * survival m n = survival (1 - (1 - k) * (1 - m)) n := by
  induction n with
  | zero => simp only [survival]; grind
  | succ n ih => simp only [survival, ← ih]; grind

theorem sumN_const (n : Nat) (z : Gauss) :
    sumN n (fun _ => z) = ⟨survival (-1) n, 0⟩ * z := by
  induction n with
  | zero => simp only [sumN, survival]; ext <;> simp <;> grind
  | succ n ih => simp only [sumN, sum2, ih, survival]; ext <;> simp <;> grind

theorem two_pow (n : Nat) : survival (1/2) n * survival (-1) n = 1 := by
  rw [survival_mul]
  have e : (1 : Rat) - (1 - 1/2) * (1 - -1) = 0 := by decide +kernel
  rw [e, survival_zero]

/-- Il proiettore su `|+⟩^{⊗n}` è un effetto. -/
theorem flat_effect (n : Nat) : Effect n (flat (survival (1/2) n)) := by
  have e : flat (survival (1/2) n) = rank1 (survival (1/2) n) (fun _ => 1) := by
    funext i j
    simp only [flat, rank1]
    ext <;> simp [Gauss.conj] <;> grind
  have nrm : norm2 n (fun _ => 1) = survival (-1) n := by
    simp only [norm2, sumN_const]
    simp [Gauss.conj]
    grind
  have h0 := AdaptivePhase.survival_nonneg (1/2) (by decide +kernel) n
  have h2 := AdaptivePhase.survival_nonneg (-1) (by decide +kernel) n
  have tp := two_pow n
  rw [e]
  refine rank1_effect n _ _ h0 ?_ (by rw [nrm, tp]; decide +kernel)
  rw [nrm]
  apply Rat.not_le.mp
  intro le
  have z : survival (-1) n = 0 := by grind
  rw [z] at tp
  grind

/-- `(1 − k)^n (1 + n k) ≤ 1`. -/
theorem survival_inverse (k : Rat) (k0 : 0 ≤ k) (k1 : k ≤ 1) (n : Nat) :
    survival k n * (1 + n * k) ≤ 1 := by
  induction n with
  | zero => simp only [survival]; grind
  | succ n ih =>
    have s0 := AdaptivePhase.survival_nonneg k k1 n
    have n0 : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have m := Rat.mul_nonneg s0 (Rat.mul_nonneg (show 0 ≤ (n : Rat) + 1 by grind)
      (Rat.mul_nonneg k0 k0))
    rw [survival, Rat.natCast_add]
    have one : ((1 : Nat) : Rat) = 1 := rfl
    rw [one]
    grind

/-- `a = 1` puro, `b = 1 − 1/n` misto, `n` copie, proiettore su `|+⟩^{⊗n}`:
`1 − W ≥ 1/3` mentre `n |a − b|² = 1/n`. Nessuna costante `C` dà
`4 (1 − W)² ≤ C n |a − b|²` per moduli diversi. -/
theorem linear_fails (n : Nat) (hn : 0 < n) :
    let b : Gauss := ⟨1 - 1 / n, 0⟩
    let E := flat (survival (1/2) n)
    let W := errorSum 1 b n E
    Effect n E ∧ n * normSq (1 - b) = 1 / n ∧ 1/3 ≤ 1 - W := by
  intro b E W
  have n0 : (0 : Rat) < n := by exact_mod_cast hn
  have ne : (n : Rat) ≠ 0 := by grind
  have inv : (n : Rat) * (1 / n) = 1 := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.mul_inv_cancel _ ne
  have i0 : (0 : Rat) ≤ 1 / n := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos n0 (show 0 < -(1 / (n : Rat)) by grind)
    grind
  have i1 : (1 : Rat) / n ≤ 1 := by
    apply Rat.not_lt.mp
    intro lt
    have n1 : (1 : Rat) ≤ n := by exact_mod_cast hn
    have := Rat.mul_pos n0 (show 0 < 1 / (n : Rat) - 1 by grind)
    grind
  refine ⟨flat_effect n, ?_, ?_⟩
  · simp [b, normSq]
    grind
  · have one : (1 : Gauss) = ⟨1, 0⟩ := rfl
    have pa : accept 1 n E = 1 := by
      simp only [accept, E]
      rw [one, trn_flat]
      exact two_pow n
    have pb : accept b n E = survival (1 / n / 2) n := by
      simp only [accept, E, b]
      rw [trn_flat, survival_mul]
      congr 1
      grind
    have s := survival_inverse (1 / n / 2) (by grind) (by grind) n
    have h : (n : Rat) * (1 / n / 2) = 1 / 2 := by grind
    rw [h] at s
    simp only [W, errorSum, pa, pb]
    grind

end Universe.CollectiveTightness
