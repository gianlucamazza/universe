/-
Moduli diversi: un limite più stretto, simmetrico e senza casi.

Con `A = |a|²` e `B = |b|²` il certificato di
`Universe.CollectiveTightness.joint_fidelity` vale per ogni `λ ≥ 0` con
`λ² (1 − A) ≤ 1 − B`. Qui `λ = 2 (1 − B) / (2 − A − B)`: allora `λ (1 − A)` è
la media armonica di `1 − A` e `1 − B`, che sta sotto la media geometrica.

* `1 − f = |a − b|² / 4 + (A − B)² / (4 (2 − A − B))` (`harmonic_infidelity`),
  e per ogni effetto congiunto su `n` copie indipendenti
  `(1 − W)² ≤ 1 − f^n` (`joint_harmonic`), quindi
  `4 (1 − W)² ≤ n (|a − b|² + (A − B)² / (2 − A − B))`
  (`joint_harmonic_samples`).
* Il termine nuovo non supera `||a|² − |b|²|` (`modulus_le`): il limite
  lineare di `Universe.CollectiveTightness.joint_unequal_samples` ne segue.
  Per `|a| = |b|` è zero (`modulus_equal`).
* Nessun moltiplicatore fa meglio di un fattore due sul termine del modulo
  (`certificate_floor`).
* Lontano dagli stati puri, `A, B ≤ T < 1`:
  `(1 − T) · 4 (1 − W)² ≤ n (1 + T) |a − b|²` (`mixed_samples`).
* Copie indipendenti con coerenze diverse `(a_i, b_i)` e moltiplicatori
  `λ_i`: `(1 − W)² ≤ 1 − ∏ f_i ≤ Σ (1 − f_i)` (`joint_independent`,
  `independent_samples_admissible`). L'infedeltà di una copia ammissibile
  non è negativa (`infidelity_nonneg`).
-/
import Universe.CollectiveTightness

namespace Universe.CollectiveHarmonic

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg le_of_sq)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.CollectiveMeasurements (psd2)
open Universe.AdaptivePhase (survival)
open Universe.CollectiveCopies
open Universe.CollectiveTightness

/-- `λ = 2 (1 − |b|²) / (2 − |a|² − |b|²)`; zero se entrambi gli stati sono puri. -/
def harmonic (a b : Gauss) : Rat := 2 * (1 - normSq b) / (2 - normSq a - normSq b)

/-- `(|a|² − |b|²)² / (2 − |a|² − |b|²)`; zero se entrambi gli stati sono puri. -/
def modulusTerm (a b : Gauss) : Rat :=
  (normSq a - normSq b) * (normSq a - normSq b) / (2 - normSq a - normSq b)

/-- L'inverso di un razionale non negativo. -/
private theorem inv_cases (s : Rat) (hs : 0 ≤ s) :
    (s = 0 ∧ s⁻¹ = 0) ∨ (0 < s ∧ s * s⁻¹ = 1 ∧ 0 < s⁻¹) := by
  rcases (Rat.le_iff_lt_or_eq.mp hs) with p | p
  · have ne : s ≠ 0 := by grind
    have e : s * s⁻¹ = 1 := Rat.mul_inv_cancel _ ne
    refine Or.inr ⟨p, e, ?_⟩
    apply Rat.not_le.mp
    intro le
    have := Rat.mul_nonneg hs (show 0 ≤ -s⁻¹ by grind)
    grind
  · subst p
    exact Or.inl ⟨rfl, Rat.inv_zero⟩

private theorem valid_algebra (x y i : Rat) (y0 : 0 ≤ y)
    (h : (x + y = 0 ∧ i = 0) ∨ (0 < x + y ∧ (x + y) * i = 1 ∧ 0 < i)) :
    0 ≤ 2 * y * i ∧ 2 * y * i * (2 * y * i) * x ≤ y := by
  rcases h with ⟨-, rfl⟩ | ⟨-, hsi, i0⟩
  · refine ⟨by grind, by grind⟩
  · have yi := Rat.mul_nonneg y0 (show 0 ≤ i by grind)
    refine ⟨by grind, ?_⟩
    have hy : y = y * (((x + y) * i) * ((x + y) * i)) := by rw [hsi]; grind
    have t := Rat.mul_nonneg (Rat.mul_nonneg y0 (sq_nonneg i)) (sq_nonneg (x - y))
    grind

/-- Il moltiplicatore armonico soddisfa il vincolo del certificato. -/
theorem harmonic_valid (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) :
    0 ≤ harmonic a b ∧
      harmonic a b * harmonic a b * (1 - normSq a) ≤ 1 - normSq b := by
  have c := inv_cases (2 - normSq a - normSq b) (by grind)
  have e : 2 - normSq a - normSq b = (1 - normSq a) + (1 - normSq b) := by grind
  rw [e] at c
  have v := valid_algebra (1 - normSq a) (1 - normSq b) ((1 - normSq a) + (1 - normSq b))⁻¹
    (by grind) c
  simp only [harmonic, Rat.div_def, e]
  exact v

private theorem infidelity_algebra (A B R i : Rat)
    (h : (2 - A - B = 0 ∧ i = 0) ∨ (2 - A - B) * i = 1) :
    (1 - R - 2 * (1 - B) * i * (1 - A)) / 2 =
      (A + B - 2 * R) / 4 + (A - B) * (A - B) * i / 4 := by
  rcases h with ⟨z, rfl⟩ | hsi
  · grind
  · have e : 2 - A - B = (2 - A - B) * ((2 - A - B) * i) := by rw [hsi]; grind
    grind

/-- `1 − f = |a − b|² / 4 + (|a|² − |b|²)² / (4 (2 − |a|² − |b|²))`, senza ipotesi. -/
theorem harmonic_infidelity (a b : Gauss) :
    infidelity a b (harmonic a b) = normSq (a - b) / 4 + modulusTerm a b / 4 := by
  have h : (2 - normSq a - normSq b = 0 ∧ (2 - normSq a - normSq b)⁻¹ = 0) ∨
      (2 - normSq a - normSq b) * (2 - normSq a - normSq b)⁻¹ = 1 := by
    by_cases z : 2 - normSq a - normSq b = 0
    · exact Or.inl ⟨z, by rw [z]; exact Rat.inv_zero⟩
    · exact Or.inr (Rat.mul_inv_cancel _ z)
  have g := infidelity_algebra (normSq a) (normSq b) (a.conj * b).re
    (2 - normSq a - normSq b)⁻¹ h
  have d : normSq (a - b) = normSq a + normSq b - 2 * (a.conj * b).re := by
    simp [normSq, Gauss.conj]
    grind
  simp only [infidelity, harmonic, modulusTerm, Rat.div_def] at g ⊢
  rw [d]
  grind

/-- `n` copie indipendenti, moduli qualunque, effetto congiunto qualunque. -/
theorem joint_harmonic (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let k := normSq (a - b) / 4 + modulusTerm a b / 4
    let W := errorSum a b n E
    (1 - W) * (1 - W) ≤ 1 - survival k n := by
  intro k W
  have v := harmonic_valid a b ha hb
  have s := joint_fidelity a b ha hb (harmonic a b) v.1 v.2 n E hE
  rw [harmonic_infidelity] at s
  exact s

theorem modulus_nonneg (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) :
    0 ≤ modulusTerm a b := by
  rcases inv_cases (2 - normSq a - normSq b) (by grind) with ⟨-, z⟩ | ⟨-, -, i0⟩
  · simp only [modulusTerm, Rat.div_def, z]
    grind
  · have := Rat.mul_nonneg (sq_nonneg (normSq a - normSq b))
      (show 0 ≤ (2 - normSq a - normSq b)⁻¹ by grind)
    simp only [modulusTerm, Rat.div_def]
    exact this

/-- Per uguale modulo il termine è zero: si ritrova
`Universe.CollectiveCopies.joint_copies`. -/
theorem modulus_equal (a b : Gauss) (h : normSq a = normSq b) : modulusTerm a b = 0 := by
  simp only [modulusTerm, Rat.div_def, h]
  grind

private theorem le_algebra (x y D i : Rat) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h1 : x - y ≤ D)
    (h2 : y - x ≤ D) (hsi : (x + y) * i = 1) (i0 : 0 ≤ i) : (x - y) * (x - y) * i ≤ D := by
  have D0 : 0 ≤ D := by grind
  have q : (x - y) * (x - y) ≤ D * (x + y) := by
    rcases (Rat.le_total : y ≤ x ∨ x ≤ y) with c | c
    · have := Rat.mul_nonneg (show 0 ≤ D - (x - y) by grind) (show 0 ≤ x - y by grind)
      have := Rat.mul_nonneg D0 y0
      grind
    · have := Rat.mul_nonneg (show 0 ≤ D - (y - x) by grind) (show 0 ≤ y - x by grind)
      have := Rat.mul_nonneg D0 x0
      grind
  have m := Rat.mul_le_mul_of_nonneg_right q i0
  have e : D * (x + y) * i = D := by rw [Rat.mul_assoc, hsi, Rat.mul_one]
  rw [e] at m
  exact m

/-- Il termine nuovo non supera `||a|² − |b|²|`: il limite è almeno stretto
quanto `Universe.CollectiveTightness.joint_unequal_samples`. -/
theorem modulus_le (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) (D : Rat)
    (h1 : normSq a - normSq b ≤ D) (h2 : normSq b - normSq a ≤ D) : modulusTerm a b ≤ D := by
  rcases inv_cases (2 - normSq a - normSq b) (by grind) with ⟨-, z⟩ | ⟨-, hsi, i0⟩
  · simp only [modulusTerm, Rat.div_def, z]
    grind
  · have e : 2 - normSq a - normSq b = (1 - normSq a) + (1 - normSq b) := by grind
    rw [e] at hsi i0
    have := le_algebra (1 - normSq a) (1 - normSq b) D ((1 - normSq a) + (1 - normSq b))⁻¹
      (by grind) (by grind) (by grind) (by grind) hsi (by grind)
    have f : normSq a - normSq b = -((1 - normSq a) - (1 - normSq b)) := by grind
    simp only [modulusTerm, Rat.div_def, e, f]
    grind

/-- Forma lineare: `4 (1 − W)² ≤ n (|a − b|² + (|a|² − |b|²)² / (2 − |a|² − |b|²))`. -/
theorem joint_harmonic_samples (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    4 * ((1 - W) * (1 - W)) ≤ n * (normSq (a - b) + modulusTerm a b) := by
  intro W
  have s := joint_harmonic a b ha hb n E hE
  have v := harmonic_valid a b ha hb
  have k1 := infidelity_le a b (harmonic a b) ha hb v.1
  rw [harmonic_infidelity] at k1
  have k0 : 0 ≤ normSq (a - b) / 4 + modulusTerm a b / 4 := by
    have := normSq_nonneg (a - b)
    have := modulus_nonneg a b ha hb
    grind
  have lin := AdaptivePhase.survival_linear _ k0 k1 n
  change (1 - W) * (1 - W) ≤ _ at s
  grind

private theorem floor_algebra (x y l i : Rat) (x0 : 0 ≤ x)
    (hl : l * l * x ≤ y) (hsi : (x + y) * i = 1) (i0 : 0 ≤ i) :
    (x - y) * (x - y) * i ≤ 2 * (x + y) - 4 * (l * x) := by
  have q := sq_nonneg ((x + y) - 2 * (l * x))
  have hs := Rat.mul_le_mul_of_nonneg_right hl x0
  have t := Rat.mul_nonneg (show 0 ≤ (x + y) * (x + y) + 4 * (x * y) - 4 * ((x + y) * (l * x))
    by grind) i0
  have e1 : (x + y) * (x + y) * i = x + y := by rw [Rat.mul_assoc, hsi, Rat.mul_one]
  have e2 : (x + y) * (l * x) * i = l * x := by
    rw [Rat.mul_comm (x + y) (l * x), Rat.mul_assoc, hsi, Rat.mul_one]
  grind

/-- Nessun moltiplicatore ammesso scende sotto
`|a − b|² / 4 + (|a|² − |b|²)² / (8 (2 − |a|² − |b|²))`: il termine del modulo
del limite armonico è al più il doppio di quello di ogni altro certificato. -/
theorem certificate_floor (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) (l : Rat)
    (hl : l * l * (1 - normSq a) ≤ 1 - normSq b) :
    normSq (a - b) / 4 + modulusTerm a b / 8 ≤ infidelity a b l := by
  have d : normSq (a - b) = normSq a + normSq b - 2 * (a.conj * b).re := by
    simp [normSq, Gauss.conj]
    grind
  rcases inv_cases (2 - normSq a - normSq b) (by grind) with ⟨z0, z⟩ | ⟨-, hsi, i0⟩
  · have m : l * (1 - normSq a) = 0 := by
      have : 1 - normSq a = 0 := by grind
      rw [this]
      exact Rat.mul_zero _
    simp only [modulusTerm, Rat.div_def, z, infidelity]
    rw [d]
    grind
  · have e : 2 - normSq a - normSq b = (1 - normSq a) + (1 - normSq b) := by grind
    rw [e] at hsi i0
    have := floor_algebra (1 - normSq a) (1 - normSq b) l
      ((1 - normSq a) + (1 - normSq b))⁻¹ (by grind) hl hsi (by grind)
    have f : normSq a - normSq b = -((1 - normSq a) - (1 - normSq b)) := by grind
    simp only [modulusTerm, Rat.div_def, e, f, infidelity]
    rw [d]
    grind

/-- Stati misti, `|a|², |b|² ≤ T < 1`: il limite torna quadratico in `|a − b|`,
con una costante che diverge solo verso gli stati puri. -/
theorem mixed_samples (a b : Gauss) (T : Rat) (hT : T < 1) (ha : normSq a ≤ T)
    (hb : normSq b ≤ T) (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    (1 - T) * (4 * ((1 - W) * (1 - W))) ≤ n * ((1 + T) * normSq (a - b)) := by
  intro W
  have s := joint_harmonic_samples a b (by grind) (by grind) n E hE
  change 4 * ((1 - W) * (1 - W)) ≤ _ at s
  have n0 : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  have d0 := normSq_nonneg (a - b)
  have a0 := normSq_nonneg a
  have b0 := normSq_nonneg b
  have m0 := modulus_nonneg a b (by grind) (by grind)
  -- `(A − B)² ≤ |a − b|² |a + b|² ≤ |a − b|² · 2 (A + B)`
  have lag : (normSq a - normSq b) * (normSq a - normSq b) ≤
      normSq (a - b) * (2 * (normSq a + normSq b)) := by
    have i1 := sq_nonneg (2 * (a.re * b.im - a.im * b.re))
    have i2 := sq_nonneg (normSq (a - b))
    simp [normSq] at i1 i2 ⊢
    grind
  have top : (normSq a - normSq b) * (normSq a - normSq b) ≤ 4 * T * normSq (a - b) := by
    have := Rat.mul_nonneg d0 (show 0 ≤ 4 * T - 2 * (normSq a + normSq b) by grind)
    grind
  have key : (1 - T) * modulusTerm a b ≤ 2 * T * normSq (a - b) := by
    rcases inv_cases (2 - normSq a - normSq b) (by grind) with ⟨z0, -⟩ | ⟨-, hsi, i0⟩
    · grind
    · have e : (2 - normSq a - normSq b) * modulusTerm a b =
          (normSq a - normSq b) * (normSq a - normSq b) := by
        simp only [modulusTerm, Rat.div_def]
        rw [Rat.mul_comm, Rat.mul_assoc, Rat.mul_comm _ (2 - normSq a - normSq b), hsi,
          Rat.mul_one]
      have := Rat.mul_nonneg (show 0 ≤ (2 - normSq a - normSq b) - 2 * (1 - T) by grind) m0
      grind
  have p1 := Rat.mul_le_mul_of_nonneg_left s (show 0 ≤ 1 - T by grind)
  have p2 := Rat.mul_le_mul_of_nonneg_left key n0
  grind

/-- Punto di controllo `a = 3/5`, `b = 0`: `1 − f = 9/82`, fra il valore esatto
`1/10` e quello di `λ = 1`, `9/50`. -/
theorem harmonic_point :
    harmonic ⟨3/5, 0⟩ 0 = 50/41 ∧ modulusTerm ⟨3/5, 0⟩ 0 = 81/1025 ∧
      infidelity ⟨3/5, 0⟩ 0 (harmonic ⟨3/5, 0⟩ 0) = 9/82 ∧
      infidelity ⟨3/5, 0⟩ 0 (5/4) = 1/10 ∧ infidelity ⟨3/5, 0⟩ 0 1 = 9/50 := by
  decide +kernel

/-- Lo stesso limite per misure con un numero qualunque di esiti. -/
theorem povm_harmonic (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (n : Nat) (L : List (Op × Bool)) (hL : Povm n L) :
    let W := povmError a b n L
    4 * ((1 - W) * (1 - W)) ≤ n * (normSq (a - b) + modulusTerm a b) := by
  intro W
  simp only [W, povm_error a b n L hL]
  exact joint_harmonic_samples a b ha hb n _ (povm_effect n L hL)

/-! ## Copie indipendenti con coerenze diverse -/

/-- `Tr((R₁ ⊗ … ⊗ R_n) E)`: una matrice diversa per ogni copia. -/
def trs : List M2 → Op → Gauss
  | [], E => E [] []
  | R :: Rs, E => trs Rs (contr R E)

theorem trs_add (Rs : List M2) (A B : Op) :
    trs Rs (fun i j => A i j + B i j) = trs Rs A + trs Rs B := by
  induction Rs generalizing A B with
  | nil => rfl
  | cons R Rs ih =>
    simp only [trs]
    rw [← ih]
    congr 1; funext i j
    simp only [contr, sum2]
    ext <;> simp <;> grind

theorem trs_smul (Rs : List M2) (c : Gauss) (A : Op) :
    trs Rs (fun i j => c * A i j) = c * trs Rs A := by
  induction Rs generalizing A with
  | nil => rfl
  | cons R Rs ih =>
    simp only [trs]
    rw [← ih]
    congr 1; funext i j
    simp only [contr, sum2]
    ext <;> simp <;> grind

/-- Il prodotto delle tracce. -/
def trP : List M2 → Gauss
  | [] => 1
  | R :: Rs => tr2 R * trP Rs

theorem trs_one (Rs : List M2) : trs Rs one = trP Rs := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih => simp only [trs, contr_one, trs_smul, ih, trP]

theorem trs_compl (Rs : List M2) (E : Op) :
    trs Rs (compl E) = trP Rs + (-1) * trs Rs E := by
  have e : compl E = fun i j => one i j + (-1) * E i j := rfl
  rw [e, trs_add, trs_smul, trs_one]

/-- `Σ Tr((R₁)_{αβ} ⊗ … ⊗ (R_n)_{αβ} B_{βα})`, un blocco per copia. -/
def phis : List (Bool → Bool → M2) → Blk → Gauss
  | [], B => sum2 fun β => sum2 fun α => B β α [] []
  | R :: Rs, B => phis Rs (step R B)

theorem phis_nonneg (Rs : List (Bool → Bool → M2)) (hR : ∀ R ∈ Rs, Good R) (B : Blk)
    (h : Pos Rs.length B) : 0 ≤ (phis Rs B).re := by
  induction Rs generalizing B with
  | nil =>
    have := h (fun _ _ => 1)
    simp [bform, form, sumN, sum2, Gauss.conj] at this
    simp [phis, sum2]
    grind
  | cons R Rs ih =>
    exact ih (fun Q hQ => hR Q (List.mem_cons_of_mem _ hQ)) (step R B)
      (hR R List.mem_cons_self _ B h)

theorem phis_trs (Rs : List (Bool → Bool → M2)) (B : Blk) :
    phis Rs B = sum2 fun β => sum2 fun α => trs (Rs.map fun R => R α β) (B β α) := by
  induction Rs generalizing B with
  | nil => rfl
  | cons R Rs ih => simp only [phis, ih, List.map, trs, step]

/-- La matrice `2 × 2` delle tracce è non negativa, con un blocco per copia. -/
theorem quads (Rs : List (Bool → Bool → M2)) (hR : ∀ R ∈ Rs, Good R) (E : Op)
    (h : ∀ v, 0 ≤ (form Rs.length E v v).re) (s t : Gauss) :
    0 ≤ normSq s * (trs (Rs.map fun R => R false false) E).re +
      normSq t * (trs (Rs.map fun R => R true true) E).re +
      (s.conj * t * (trs (Rs.map fun R => R true false) E +
        (trs (Rs.map fun R => R false true) E).conj)).re := by
  have p := phis_nonneg Rs hR (twist (fun b => if b then t else s) E) (twist_pos _ _ E h)
  have e (β α : Bool) : twist (fun b => if b then t else s) E β α =
      fun i j => (((if β then t else s : Gauss)).conj * (if α then t else s)) * E i j := rfl
  rw [phis_trs] at p
  simp only [sum2, e, trs_smul] at p
  simp [normSq, Gauss.conj] at p ⊢
  grind

/-- Una copia: le due coerenze e il moltiplicatore del certificato. -/
abbrev Copy := Gauss × Gauss × Rat

/-- Il prodotto delle fedeltà certificate. -/
def fidL : List Copy → Rat
  | [] => 1
  | p :: L => (1 - infidelity p.1 p.2.1 p.2.2) * fidL L

/-- I vincoli di ogni copia: stati nel disco e moltiplicatore ammesso. -/
def Admissible (p : Copy) : Prop :=
  normSq p.1 ≤ 1 ∧ normSq p.2.1 ≤ 1 ∧ 0 ≤ p.2.2 ∧
    p.2.2 * p.2.2 * (1 - normSq p.1) ≤ 1 - normSq p.2.1

theorem fidL_nonneg (L : List Copy) (h : ∀ p ∈ L, Admissible p) : 0 ≤ fidL L := by
  induction L with
  | nil => exact (show (0 : Rat) ≤ 1 by decide +kernel)
  | cons p L ih =>
    obtain ⟨ha, hb, l0, -⟩ := h p List.mem_cons_self
    have k := infidelity_le p.1 p.2.1 p.2.2 ha hb l0
    exact Rat.mul_nonneg (by grind) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem trs_scaled (L : List Copy) (E : Op) :
    trs (L.map fun p => fun s t =>
        (⟨1 - infidelity p.1 p.2.1 p.2.2, 0⟩ : Gauss) * copy p.2.1 s t) E =
      ⟨fidL L, 0⟩ * trs (L.map fun p => copy p.2.1) E := by
  induction L generalizing E with
  | nil => simp only [List.map, trs, fidL]; ext <;> simp <;> grind
  | cons p L ih =>
    have e : contr (fun s t => (⟨1 - infidelity p.1 p.2.1 p.2.2, 0⟩ : Gauss) * copy p.2.1 s t) E =
        fun i j => (⟨1 - infidelity p.1 p.2.1 p.2.2, 0⟩ : Gauss) * contr (copy p.2.1) E i j := by
      funext i j
      simp only [contr, sum2]
      ext <;> simp <;> grind
    simp only [List.map, trs, e, trs_smul, ih, fidL]
    ext <;> simp <;> grind

theorem trP_copies (L : List Copy) (sel : Copy → Gauss) :
    trP (L.map fun p => copy (sel p)) = 1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map, trP, ih, copy_tr]
    ext <;> simp <;> grind

theorem trP_scaled (L : List Copy) :
    trP (L.map fun p => fun s t =>
        (⟨1 - infidelity p.1 p.2.1 p.2.2, 0⟩ : Gauss) * copy p.2.1 s t) = ⟨fidL L, 0⟩ := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have e : tr2 (fun s t => (⟨1 - infidelity p.1 p.2.1 p.2.2, 0⟩ : Gauss) * copy p.2.1 s t) =
        ⟨1 - infidelity p.1 p.2.1 p.2.2, 0⟩ := by
      have c := copy_tr p.2.1
      simp only [tr2] at c ⊢
      rw [← Gauss.mul_add, c]
      ext <;> simp <;> grind
    simp only [List.map, trP, ih, e, fidL]
    ext <;> simp <;> grind

theorem trP_mixed (L : List Copy) :
    trP (L.map fun p => cert p.1 p.2.1 p.2.2 true false) = ⟨fidL L, 0⟩ ∧
      trP (L.map fun p => cert p.1 p.2.1 p.2.2 false true) = ⟨fidL L, 0⟩ := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons p L ih =>
    obtain ⟨t10, t01⟩ := cert_tr p.1 p.2.1 p.2.2
    simp only [List.map, trP, ih.1, ih.2, t10, t01, fidL]
    constructor <;> ext <;> simp <;> grind

/-- La probabilità di accettare un prodotto di stati è fra 0 e 1. -/
theorem trs_bounds (L : List Copy) (sel : Copy → Gauss) (h : ∀ p ∈ L, normSq (sel p) ≤ 1)
    (E : Op) (hE : Effect L.length E) :
    0 ≤ (trs (L.map fun p => copy (sel p)) E).re ∧
      (trs (L.map fun p => copy (sel p)) E).re ≤ 1 := by
  induction L generalizing E with
  | nil =>
    have a := hE.nonneg (fun _ => 1)
    have b := hE.le_one (fun _ => 1)
    simp [form, sumN, norm2, Gauss.conj] at a b
    simp only [List.map, trs]
    grind
  | cons p L ih =>
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _
      (contr_effect (sel p) (h p List.mem_cons_self) L.length E hE)

/-- Somma dei due errori su copie indipendenti con coerenze diverse. -/
def errorL (L : List Copy) (E : Op) : Rat :=
  1 - (trs (L.map fun p => copy p.1) E).re + (trs (L.map fun p => copy p.2.1) E).re

/-- Copie indipendenti, ognuna con le sue due coerenze e il suo
moltiplicatore: per ogni effetto congiunto `(1 − W)² ≤ 1 − ∏ f_i`. -/
theorem joint_independent (L : List Copy) (hL : ∀ p ∈ L, Admissible p) (E : Op)
    (hE : Effect L.length E) :
    (1 - errorL L E) * (1 - errorL L E) ≤ 1 - fidL L := by
  have len : (L.map fun p => cert p.1 p.2.1 p.2.2).length = L.length := List.length_map _
  have hR : ∀ R ∈ L.map (fun p => cert p.1 p.2.1 p.2.2), Good R := by
    intro R hR
    simp only [List.mem_map] at hR
    obtain ⟨p, hp, rfl⟩ := hR
    obtain ⟨ha, -, -, hl⟩ := hL p hp
    exact cert_good p.1 p.2.1 p.2.2 ha hl
  have q1 := psd2 _ _ _ (quads _ hR E (by rw [len]; exact hE.nonneg))
  have q2 := psd2 _ _ _ (quads _ hR (compl E) (by rw [len]; exact fun v => compl_nonneg hE v))
  obtain ⟨m10, m01⟩ := trP_mixed L
  obtain ⟨Q0, Q1⟩ := trs_bounds L (fun p => p.2.1) (fun p hp => (hL p hp).2.1) E hE
  have F0 := fidL_nonneg L hL
  simp only [List.map_map, Function.comp_def, cert_ff, cert_tt, trs_scaled, trs_compl,
    trP_copies L (fun p => p.1), trP_scaled, m10, m01] at q1 q2
  simp only [errorL]
  generalize trs (L.map fun p => cert p.1 p.2.1 p.2.2 true false) E = X at q1 q2
  generalize trs (L.map fun p => cert p.1 p.2.1 p.2.2 false true) E = Y at q1 q2
  generalize trs (L.map fun p => copy p.1) E = P at q1 q2 ⊢
  generalize trs (L.map fun p => copy p.2.1) E = Q at q1 q2 Q0 Q1 ⊢
  generalize fidL L = F at q1 q2 F0 ⊢
  simp [normSq, Gauss.conj] at q1 q2
  obtain ⟨P0, -, l⟩ := q1
  obtain ⟨P1, -, r⟩ := q2
  have := fuchs P.re Q.re F (X.re + Y.re) (X.im - Y.im) P0 (by grind) Q0 Q1 F0 (by grind)
    (by grind)
  grind

/-- La somma delle infedeltà certificate. -/
def infL : List Copy → Rat
  | [] => 0
  | p :: L => infidelity p.1 p.2.1 p.2.2 + infL L

/-- `1 − ∏ (1 − k_i) ≤ Σ k_i` per `0 ≤ k_i ≤ 1`. -/
theorem fidL_linear (L : List Copy) (h : ∀ p ∈ L, Admissible p)
    (k0 : ∀ p ∈ L, 0 ≤ infidelity p.1 p.2.1 p.2.2) : 1 - infL L ≤ fidL L := by
  induction L with
  | nil => simp only [infL, fidL]; grind
  | cons p L ih =>
    obtain ⟨ha, hb, l0, -⟩ := h p List.mem_cons_self
    have k1 := infidelity_le p.1 p.2.1 p.2.2 ha hb l0
    have kp := k0 p List.mem_cons_self
    have r := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (fun q hq => k0 q (List.mem_cons_of_mem _ hq))
    have f0 := fidL_nonneg L (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have f1 : fidL L ≤ 1 := by
      clear r ih
      induction L with
      | nil => simp only [fidL]; grind
      | cons q L ih2 =>
        obtain ⟨qa, qb, ql, -⟩ := h q (List.mem_cons_of_mem _ List.mem_cons_self)
        have kq := k0 q (List.mem_cons_of_mem _ List.mem_cons_self)
        have kq1 := infidelity_le q.1 q.2.1 q.2.2 qa qb ql
        have g0 := fidL_nonneg L (fun z hz =>
          h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
        have g1 := ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h z List.mem_cons_self
          · exact h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
          (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact k0 z List.mem_cons_self
          · exact k0 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) g0
        have := Rat.mul_nonneg kq g0
        have := Rat.mul_nonneg (show 0 ≤ 1 - infidelity q.1 q.2.1 q.2.2 by grind)
          (show 0 ≤ 1 - fidL L by grind)
        simp only [fidL]
        grind
    have m1 := Rat.mul_nonneg kp (show 0 ≤ 1 - fidL L by grind)
    have m2 := Rat.mul_nonneg (show 0 ≤ 1 - infidelity p.1 p.2.1 p.2.2 by grind)
      (show 0 ≤ fidL L - (1 - infL L) by grind)
    simp only [infL, fidL]
    grind

/-- Forma lineare: `(1 − W)² ≤ Σ k_i`. -/
theorem independent_samples (L : List Copy) (hL : ∀ p ∈ L, Admissible p)
    (k0 : ∀ p ∈ L, 0 ≤ infidelity p.1 p.2.1 p.2.2) (E : Op) (hE : Effect L.length E) :
    (1 - errorL L E) * (1 - errorL L E) ≤ infL L := by
  have a := joint_independent L hL E hE
  have b := fidL_linear L hL k0
  grind

private theorem nonneg_algebra (p q c D l : Rat) (p0 : 0 ≤ p) (q0 : 0 ≤ q) (D0 : 0 ≤ D)
    (hl : l * l * p ≤ q) (e : 2 * c = D + p + q) : l * p ≤ c := by
  refine le_of_sq (by grind) ?_
  have h1 := Rat.mul_nonneg (show 0 ≤ q - l * l * p by grind) p0
  have h2 := sq_nonneg (p - q)
  have h3 := Rat.mul_nonneg (show 0 ≤ 2 * c - (p + q) by grind)
    (show 0 ≤ 2 * c + (p + q) by grind)
  grind

/-- L'infedeltà certificata non è negativa: con `p = 1 − |a|²`, `q = 1 − |b|²`
e `c = 1 − Re(conj a · b)` si ha `2 c = |a − b|² + p + q`, quindi
`c² ≥ p q ≥ (λ p)²`. Il segno di `λ` non serve. -/
theorem infidelity_nonneg (a b : Gauss) (l : Rat) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (hl : l * l * (1 - normSq a) ≤ 1 - normSq b) : 0 ≤ infidelity a b l := by
  have key := nonneg_algebra (1 - normSq a) (1 - normSq b) (1 - (a.conj * b).re)
    (normSq (a - b)) l (by grind) (by grind) (normSq_nonneg _) hl
    (by simp [normSq, Gauss.conj]; grind)
  simp only [infidelity, Rat.div_def]
  exact Rat.mul_nonneg (by grind) (by decide +kernel)

theorem admissible_nonneg (p : Copy) (h : Admissible p) : 0 ≤ infidelity p.1 p.2.1 p.2.2 :=
  infidelity_nonneg p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2.2

/-- `1 − ∏ (1 − k_i) ≤ Σ k_i` per copie ammissibili, senza altre ipotesi. -/
theorem fidL_linear_admissible (L : List Copy) (h : ∀ p ∈ L, Admissible p) :
    1 - infL L ≤ fidL L :=
  fidL_linear L h fun p hp => admissible_nonneg p (h p hp)

/-- Forma lineare `(1 − W)² ≤ Σ k_i` per copie ammissibili, senza altre ipotesi. -/
theorem independent_samples_admissible (L : List Copy) (hL : ∀ p ∈ L, Admissible p) (E : Op)
    (hE : Effect L.length E) : (1 - errorL L E) * (1 - errorL L E) ≤ infL L :=
  independent_samples L hL (fun p hp => admissible_nonneg p (hL p hp)) E hE

/-- La copia `(a, b)` con il moltiplicatore armonico. -/
def harmonicCopy (a b : Gauss) : Copy := (a, b, harmonic a b)

theorem harmonic_admissible (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1) :
    Admissible (harmonicCopy a b) :=
  ⟨ha, hb, (harmonic_valid a b ha hb).1, (harmonic_valid a b ha hb).2⟩

/-- Su copie uguali `errorL` è `errorSum`. -/
theorem trs_replicate (R : M2) (n : Nat) (E : Op) : trs (List.replicate n R) E = trn R n E := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => simp only [List.replicate, trs, trn, ih]

theorem errorL_replicate (a b : Gauss) (l : Rat) (n : Nat) (E : Op) :
    errorL (List.replicate n (a, b, l)) E = errorSum a b n E := by
  simp only [errorL, List.map_replicate, trs_replicate, errorSum, accept]

/-- Punto di controllo: una copia con `(3/5, 0)` e una con `(0, 4/5)`, ciascuna
con il suo moltiplicatore armonico. Le due infedeltà sono `9/82` e `4/17`. -/
theorem independent_point :
    fidL [harmonicCopy ⟨3/5, 0⟩ 0, harmonicCopy 0 ⟨4/5, 0⟩] = 949/1394 := by
  decide +kernel

end Universe.CollectiveHarmonic
