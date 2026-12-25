/-
Copie correlate: un limite in funzione dello stato congiunto.

Il limite di `Universe.CollectiveTightness.joint_fidelity` usa l'indipendenza
delle copie. Qui l'ipotesi è sullo stato congiunto di `n` qubit, qualunque.

* Un accoppiamento è un blocco `[[ρ, C], [C†, σ]]` non negativo contro gli
  effetti, dato dalle quattro tracce `τ α β E = Tr(Γ_{αβ} E)` (`Coupling`).
  Con `S = Tr ρ`, `T = Tr σ`, `P = Tr(ρ E)`, `Q = Tr(σ E)` e `G = 2 Tr C`,
  per ogni effetto `4 (T P − S Q)² ≤ S T (4 S T − |G|²)` (`coupling_bound`).
  Per stati normalizzati è `(1 − W)² ≤ 1 − |Tr C|²`: Fuchs e van de Graaf con
  un minorante `|Tr C|²` della fedeltà dei due stati congiunti.
* Le potenze tensoriali di un blocco di una copia sono un accoppiamento
  (`product_coupling`): si ritrova `joint_fidelity` (`joint_fidelity_coupling`).
* Una miscela finita di coppie di vettori `(w, x, y)` con pesi non negativi
  è un accoppiamento (`ensemble_coupling`), quindi
  `(T P − S Q)² ≤ S T (S T − |Σ w ⟨x, y⟩|²)` (`correlated_fidelity`).
* Due stati puri congiunti qualunque, anche entangled:
  `(‖y‖² p − ‖x‖² q)² ≤ ‖x‖² ‖y‖² (‖x‖² ‖y‖² − |⟨x, y⟩|²)` (`pure_joint`).
* Tre preparazioni di due copie con le stesse marginali `±3/5`: la coppia
  ortogonale ha `W = 0` (`entangled_orthogonal`), la coppia con
  sovrapposizione `4/5` ha `1 − W ≤ 3/5`, raggiunto da `|++⟩⟨++|`
  (`entangled_overlap`). Conta lo stato congiunto, non le marginali.
-/
import Universe.CollectiveTightness

namespace Universe.CollectiveCorrelated

open Universe.Ring Universe.FiniteIdentifiability
open Universe.JointReaders (sq_nonneg)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.CollectiveMeasurements (psd2)
open Universe.AdaptivePhase (survival)
open Universe.CollectiveCopies
open Universe.CollectiveTightness

/-! ## Fuchs e van de Graaf con tracce qualunque -/

private theorem inverse (S : Rat) (hS : 0 < S) : ∃ i : Rat, S * i = 1 ∧ 0 < i := by
  have ne : S ≠ 0 := by grind
  have e : S * S⁻¹ = 1 := Rat.mul_inv_cancel _ ne
  refine ⟨S⁻¹, e, ?_⟩
  apply Rat.not_le.mp
  intro le
  have := Rat.mul_nonneg (show 0 ≤ S by grind) (show 0 ≤ -S⁻¹ by grind)
  grind

/-- Forma omogenea di `Universe.CollectiveCopies.fuchs`: `P ≤ S`, `Q ≤ T`,
`|Z|² ≤ 4 P Q` e `|G − Z|² ≤ 4 (S − P)(T − Q)` danno
`4 (T P − S Q)² ≤ S T (4 S T − |G|²)`. -/
theorem fuchs_scaled (P Q S T x y g1 g2 : Rat) (P0 : 0 ≤ P) (P1 : P ≤ S) (Q0 : 0 ≤ Q)
    (Q1 : Q ≤ T) (hS : 0 < S) (hT : 0 < T) (h1 : x * x + y * y ≤ 4 * (P * Q))
    (h2 : (g1 - x) * (g1 - x) + (g2 - y) * (g2 - y) ≤ 4 * ((S - P) * (T - Q))) :
    4 * ((T * P - S * Q) * (T * P - S * Q)) ≤ S * T * (4 * (S * T) - (g1 * g1 + g2 * g2)) := by
  obtain ⟨i, Si, i0⟩ := inverse S hS
  obtain ⟨j, Tj, j0⟩ := inverse T hT
  have N0 : 0 ≤ g1 * g1 + g2 * g2 := Rat.add_nonneg (sq_nonneg g1) (sq_nonneg g2)
  have K0 : 0 ≤ (g1 * g1 + g2 * g2) * (i * j) * (i * j) / 4 := by
    have := Rat.mul_nonneg N0 (sq_nonneg (i * j))
    grind
  have p1 : P * i ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right P1 (show 0 ≤ i by grind)
    grind
  have q1 : Q * j ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right Q1 (show 0 ≤ j by grind)
    grind
  have F0 : 0 ≤ (g1 * g1 + g2 * g2) * (i * j) / 4 := by
    have := Rat.mul_nonneg N0 (Rat.mul_nonneg (show 0 ≤ i by grind) (show 0 ≤ j by grind))
    grind
  have a1 := Rat.mul_le_mul_of_nonneg_left h1 K0
  have a2 := Rat.mul_le_mul_of_nonneg_left h2 K0
  have rS : i * (S - P) = 1 - P * i := by grind
  have rT : j * (T - Q) = 1 - Q * j := by grind
  have e2 : (g1 * g1 + g2 * g2) * (i * j) * (i * j) / 4 * (4 * ((S - P) * (T - Q))) =
      4 * ((1 - P * i) * ((g1 * g1 + g2 * g2) * (i * j) / 4 * (1 - Q * j))) := by
    rw [← rS, ← rT]
    grind
  rw [e2] at a2
  have f := fuchs (P * i) (Q * j) ((g1 * g1 + g2 * g2) * (i * j) / 4)
    ((g1 * x + g2 * y) * (i * j) / 2) ((g1 * y - g2 * x) * (i * j) / 2)
    (Rat.mul_nonneg P0 (by grind)) p1 (Rat.mul_nonneg Q0 (by grind)) q1 F0 (by grind) (by grind)
  have m := Rat.mul_le_mul_of_nonneg_left f (sq_nonneg (S * T))
  have c1 : S * T * (P * i - Q * j) = T * P * (S * i) - S * Q * (T * j) := by grind
  have c2 : S * T * (S * T) * ((g1 * g1 + g2 * g2) * (i * j) / 4) =
      S * T * (g1 * g1 + g2 * g2) * ((S * i) * (T * j)) / 4 := by grind
  rw [Si, Tj] at c1 c2
  have c3 : S * T * (S * T) * ((P * i - Q * j) * (P * i - Q * j)) =
      S * T * (P * i - Q * j) * (S * T * (P * i - Q * j)) := by grind
  rw [c1] at c3
  grind

/-! ## Accoppiamenti -/

/-- Le quattro tracce `τ α β E = Tr(Γ_{αβ} E)` di un blocco `Γ` di operatori
su `n` qubit. Il blocco è non negativo contro ogni operatore non negativo, e
le tracce sono additive sul complemento. -/
structure Coupling (n : Nat) (τ : Bool → Bool → Op → Gauss) : Prop where
  pos : ∀ E, (∀ v, 0 ≤ (form n E v v).re) → ∀ s t : Gauss,
    0 ≤ normSq s * (τ false false E).re + normSq t * (τ true true E).re +
      (s.conj * t * (τ true false E + (τ false true E).conj)).re
  compl : ∀ E α β, τ α β (compl E) = τ α β one + (-1) * τ α β E

/-- Fuchs e van de Graaf per uno stato congiunto qualunque. Con `S = Tr ρ`,
`T = Tr σ`, `P = Tr(ρ E)`, `Q = Tr(σ E)` e `G = Tr C + conj Tr C†`:
`4 (T P − S Q)² ≤ S T (4 S T − |G|²)` per ogni effetto. -/
theorem coupling_bound (n : Nat) (τ : Bool → Bool → Op → Gauss) (h : Coupling n τ)
    (hS : 0 < (τ false false one).re) (hT : 0 < (τ true true one).re)
    (E : Op) (hE : Effect n E) :
    let S := (τ false false one).re
    let T := (τ true true one).re
    let P := (τ false false E).re
    let Q := (τ true true E).re
    let G := τ true false one + (τ false true one).conj
    4 * ((T * P - S * Q) * (T * P - S * Q)) ≤ S * T * (4 * (S * T) - normSq G) := by
  intro S T P Q G
  have q1 := psd2 _ _ _ (h.pos E hE.nonneg)
  have q2 := psd2 _ _ _ (h.pos (compl E) (compl_nonneg hE))
  simp only [h.compl] at q2
  obtain ⟨P0, Q0, l⟩ := q1
  obtain ⟨P1, Q1, r⟩ := q2
  simp only [S, T, P, Q, G]
  generalize τ false false one = s at hS P1 r ⊢
  generalize τ true true one = t at hT Q1 r ⊢
  generalize τ false false E = p at P0 P1 l r ⊢
  generalize τ true true E = q at Q0 Q1 l r ⊢
  generalize τ true false one = c at r ⊢
  generalize τ false true one = d at r ⊢
  generalize τ true false E = z at l r ⊢
  generalize τ false true E = w at l r ⊢
  simp [normSq, Gauss.conj] at P1 Q1 l r ⊢
  have f := fuchs_scaled p.re q.re s.re t.re (z.re + w.re) (z.im - w.im) (c.re + d.re)
    (c.im - d.im) P0 (by grind) Q0 (by grind) hS hT (by grind) (by grind)
  grind

/-! ## Copie indipendenti -/

/-- Le potenze tensoriali di un blocco di una copia sono un accoppiamento. -/
theorem product_coupling (R : Bool → Bool → M2) (hR : Good R) (n : Nat) :
    Coupling n (fun α β E => trn (R α β) n E) :=
  ⟨fun E hE s t => quad R hR n E hE s t, fun E α β => trn_compl (R α β) n E⟩

/-- `Universe.CollectiveTightness.joint_fidelity` come caso particolare di
`coupling_bound`: l'accoppiamento è la potenza tensoriale del certificato. -/
theorem joint_fidelity_coupling (a b : Gauss) (ha : normSq a ≤ 1) (hb : normSq b ≤ 1)
    (l : Rat) (l0 : 0 ≤ l) (hl : l * l * (1 - normSq a) ≤ 1 - normSq b)
    (n : Nat) (E : Op) (hE : Effect n E) :
    let W := errorSum a b n E
    (1 - W) * (1 - W) ≤ 1 - survival (infidelity a b l) n := by
  intro W
  obtain ⟨t10, t01⟩ := cert_tr a b l
  obtain ⟨A0, A1⟩ := accept_bounds a ha n E hE
  obtain ⟨Q0, Q1⟩ := accept_bounds b hb n E hE
  have F0 := AdaptivePhase.survival_nonneg _ (infidelity_le a b l ha hb l0) n
  have e : 1 - W = accept a n E - accept b n E := by
    simp only [W, errorSum]
    grind
  rw [e]
  rcases Rat.le_iff_lt_or_eq.mp F0 with pos | zero
  · have c := coupling_bound n _ (product_coupling (cert a b l) (cert_good a b l ha hl) n)
      (by
        simp only [cert_ff, trn_one _ 0 (copy_tr a), survival_zero]
        decide +kernel)
      (by
        simp only [cert_tt, trn_scale, trn_one _ 0 (copy_tr b), survival_zero]
        simp
        grind) E hE
    simp only [cert_ff, cert_tt, trn_scale, trn_one _ 0 (copy_tr a), trn_one _ 0 (copy_tr b),
      trn_one _ _ t10, trn_one _ _ t01, survival_zero] at c
    simp only [accept] at A0 A1 Q0 Q1 ⊢
    simp [normSq, Gauss.conj] at c
    generalize survival (infidelity a b l) n = F at pos c ⊢
    generalize (trn (copy a) n E).re = P at c A0 A1 ⊢
    generalize (trn (copy b) n E).re = Q at c Q0 Q1 ⊢
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos (Rat.mul_pos pos pos) (show 0 < (P - Q) * (P - Q) - (1 - F) by grind)
    grind
  · rw [← zero]
    have := Rat.mul_nonneg (show 0 ≤ 1 - (accept a n E - accept b n E) by grind)
      (show 0 ≤ 1 + (accept a n E - accept b n E) by grind)
    grind

/-! ## Miscele di coppie di vettori -/

/-- Un termine `w |x ⊕ y⟩⟨x ⊕ y|` del blocco. -/
structure Term where
  w : Rat
  x : Vec
  y : Vec

def side (k : Term) : Bool → Vec
  | false => k.x
  | true => k.y

/-- `Tr(Γ_{αβ} E) = Σ w ⟨v_β, E v_α⟩` per il blocco `Γ = Σ w |x ⊕ y⟩⟨x ⊕ y|`. -/
def etr (n : Nat) : List Term → Bool → Bool → Op → Gauss
  | [], _, _, _ => 0
  | k :: L, α, β, E => ⟨k.w, 0⟩ * form n E (side k β) (side k α) + etr n L α β E

theorem form_compl (n : Nat) (E : Op) (u v : Vec) :
    form n (compl E) u v = form n one u v + (-1) * form n E u v := by
  have e : compl E = fun i j => one i j + (-1) * E i j := rfl
  rw [e, form_add, form_smul]

/-- Una miscela con pesi non negativi è un accoppiamento. -/
theorem ensemble_coupling (n : Nat) (L : List Term) (hw : ∀ k ∈ L, 0 ≤ k.w) :
    Coupling n (etr n L) := by
  constructor
  · intro E hE s t
    induction L with
    | nil =>
      simp [etr, Gauss.conj]
      grind
    | cons k L ih =>
      have r := ih (fun k' hk => hw k' (List.mem_cons_of_mem _ hk))
      have p := Rat.mul_nonneg (hw k List.mem_cons_self)
        (hE (fun l => s * k.x l + t * k.y l))
      rw [form_plus, form_scale, form_scale, form_scale, form_scale] at p
      simp only [etr, side]
      generalize form n E k.x k.x = a at p ⊢
      generalize form n E k.x k.y = b at p ⊢
      generalize form n E k.y k.x = c at p ⊢
      generalize form n E k.y k.y = d at p ⊢
      generalize etr n L false false E = e1 at r ⊢
      generalize etr n L true true E = e2 at r ⊢
      generalize etr n L true false E = e3 at r ⊢
      generalize etr n L false true E = e4 at r ⊢
      simp [normSq, Gauss.conj] at p r ⊢
      grind
  · intro E α β
    clear hw
    induction L with
    | nil => simp only [etr]; ext <;> simp <;> grind
    | cons k L ih =>
      simp only [etr, ih, form_compl]
      ext <;> simp <;> grind

/-- `⟨u, v⟩`. -/
def ip (n : Nat) (u v : Vec) : Gauss := sumN n fun i => (u i).conj * v i

theorem ip_conj (n : Nat) (u v : Vec) : (ip n u v).conj = ip n v u := by
  simp only [ip]
  rw [sumN_conj]
  congr 1; funext i
  ext <;> simp [Gauss.conj] <;> grind

theorem etr_one_conj (n : Nat) (L : List Term) :
    (etr n L false true one).conj = etr n L true false one := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have c := ip_conj n k.y k.x
    simp only [etr, side, form_one, ← ih] at c ⊢
    simp only [ip] at c
    rw [← c]
    ext <;> simp [Gauss.conj] <;> grind

/-- Stato congiunto qualunque di `n` qubit. Sia `ρ = Σ w |x⟩⟨x|`,
`σ = Σ w |y⟩⟨y|`, con tracce `S`, `T` e sovrapposizione `g = Σ w ⟨x, y⟩`. Per
ogni effetto, con `P = Tr(ρ E)` e `Q = Tr(σ E)`:
`(T P − S Q)² ≤ S T (S T − |g|²)`. Per stati normalizzati è
`(1 − W)² ≤ 1 − |g|²`. -/
theorem correlated_fidelity (n : Nat) (L : List Term) (hw : ∀ k ∈ L, 0 ≤ k.w)
    (hS : 0 < (etr n L false false one).re) (hT : 0 < (etr n L true true one).re)
    (E : Op) (hE : Effect n E) :
    let S := (etr n L false false one).re
    let T := (etr n L true true one).re
    let P := (etr n L false false E).re
    let Q := (etr n L true true E).re
    let g := etr n L true false one
    (T * P - S * Q) * (T * P - S * Q) ≤ S * T * (S * T - normSq g) := by
  intro S T P Q g
  have c := coupling_bound n _ (ensemble_coupling n L hw) hS hT E hE
  rw [etr_one_conj] at c
  simp only [S, T, P, Q, g]
  generalize etr n L true false one = z at c ⊢
  simp [normSq] at c ⊢
  grind

/-- Due stati puri congiunti `|x⟩⟨x| / ‖x‖²` e `|y⟩⟨y| / ‖y‖²`, anche entangled.
Con `p = ⟨x, E x⟩` e `q = ⟨y, E y⟩`:
`(‖y‖² p − ‖x‖² q)² ≤ ‖x‖² ‖y‖² (‖x‖² ‖y‖² − |⟨x, y⟩|²)`. -/
theorem pure_joint (n : Nat) (x y : Vec) (hx : 0 < norm2 n x) (hy : 0 < norm2 n y)
    (E : Op) (hE : Effect n E) :
    let p := (form n E x x).re
    let q := (form n E y y).re
    (norm2 n y * p - norm2 n x * q) * (norm2 n y * p - norm2 n x * q) ≤
      norm2 n x * norm2 n y * (norm2 n x * norm2 n y - normSq (ip n x y)) := by
  intro p q
  have e (α β : Bool) (A : Op) : etr n [⟨1, x, y⟩] α β A =
      form n A (side ⟨1, x, y⟩ β) (side ⟨1, x, y⟩ α) := by
    simp only [etr]
    ext <;> simp <;> grind
  have nx : (form n one x x).re = norm2 n x := by rw [form_one]; rfl
  have ny : (form n one y y).re = norm2 n y := by rw [form_one]; rfl
  have c := correlated_fidelity n [⟨1, x, y⟩]
    (by
      intro k hk
      simp only [List.mem_singleton] at hk
      rw [hk]
      exact (show (0 : Rat) ≤ 1 by decide +kernel))
    (by rw [e]; simp only [side]; rw [nx]; exact hx)
    (by rw [e]; simp only [side]; rw [ny]; exact hy) E hE
  simp only [e, side, nx, ny] at c
  rw [form_one] at c
  exact c

/-! ## Punti di controllo su due copie -/

/-- Vettore di due qubit. -/
def vec2 (c00 c01 c10 c11 : Gauss) : Vec
  | [false, false] => c00
  | [false, true] => c01
  | [true, false] => c10
  | [true, true] => c11
  | _ => 0

/-- Marginale sulla prima copia di `c |x⟩⟨x|`. -/
def first (c : Rat) (x : Vec) : M2 := fun s t =>
  ⟨c, 0⟩ * sum2 fun r => x [s, r] * (x [t, r]).conj

/-- Marginale sulla seconda copia di `c |x⟩⟨x|`. -/
def second (c : Rat) (x : Vec) : M2 := fun s t =>
  ⟨c, 0⟩ * sum2 fun r => x [r, s] * (x [r, t]).conj

def twin : Vec := vec2 3 1 1 3
def anti : Vec := vec2 1 (-3) (-3) 1
def flip : Vec := vec2 3 (-1) (-1) 3

/-- Le tre coppie hanno marginali di coerenza `3/5`, `−3/5` e `−3/5`. -/
theorem twin_marginals :
    first (1/20) twin = copy ⟨3/5, 0⟩ ∧ second (1/20) twin = copy ⟨3/5, 0⟩ ∧
      first (1/20) anti = copy ⟨-3/5, 0⟩ ∧ second (1/20) anti = copy ⟨-3/5, 0⟩ ∧
      first (1/20) flip = copy ⟨-3/5, 0⟩ ∧ second (1/20) flip = copy ⟨-3/5, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext s t <;> cases s <;> cases t <;> decide +kernel

/-- Coppia entangled ortogonale: il limite di `pure_joint` è `(1 − W)² ≤ 1` e
il proiettore su `twin` lo raggiunge, `P = 1` e `Q = 0`. Il limite per copie
indipendenti con le stesse marginali, `9/25`, non vale. -/
theorem entangled_orthogonal :
    let E := rank1 (1/20) twin
    Effect 2 E ∧ norm2 2 twin = 20 ∧ norm2 2 anti = 20 ∧ ip 2 twin anti = 0 ∧
      (form 2 E twin twin).re = 20 ∧ (form 2 E anti anti).re = 0 := by
  refine ⟨rank1_effect 2 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel

/-- Coppia entangled con sovrapposizione `⟨x, y⟩ / 20 = 4/5` e le stesse
marginali: ogni effetto ha `(P − Q)² ≤ 9/25`, e `|++⟩⟨++|` lo raggiunge con
`P = 4/5`, `Q = 1/5`. -/
theorem entangled_overlap :
    (∀ E, Effect 2 E →
      let P := (form 2 E twin twin).re / 20
      let Q := (form 2 E flip flip).re / 20
      (P - Q) * (P - Q) ≤ 9/25) ∧
    (let E := flat (survival (1/2) 2)
     Effect 2 E ∧ (form 2 E twin twin).re / 20 = 4/5 ∧ (form 2 E flip flip).re / 20 = 1/5) := by
  refine ⟨fun E hE => ?_, flat_effect 2, ?_⟩
  · have c := pure_joint 2 twin flip (by decide +kernel) (by decide +kernel) E hE
    have n1 : norm2 2 twin = 20 := by decide +kernel
    have n2 : norm2 2 flip = 20 := by decide +kernel
    have g : normSq (ip 2 twin flip) = 256 := by decide +kernel
    simp only [n1, n2, g] at c
    intro P Q
    simp only [P, Q]
    grind
  · decide +kernel

end Universe.CollectiveCorrelated
