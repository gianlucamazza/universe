/-
Due stati misti: un limite necessario in dimensione qualunque, il taglio
esatto per stati che commutano, e un controesempio al verso opposto.

Frammenti. Un vettore di un sistema composto, con il frammento di
dimensione `n`, è dato dalle sue fette: per ogni parola `h` della parte
esclusa, il vettore `u_h` di `ℚ(i)ⁿ`. La matrice ridotta è
`Σ_h |u_h⟩⟨u_h|` e un effetto `E` sul frammento risponde
`Σ_h ⟨u_h, E u_h⟩` (`respU`). È l'ipotesi di rappresentazione: lo stato
ridotto è misto ed è dato da un insieme di vettori. Due stati sono una lista
di coppie di fette (`Slices`). `fragment_upper` dice che ogni effetto del
frammento rispetta il limite di Helstrom dei due stati globali, con il loro
prodotto interno `Σ_h ⟨u_h, v_h⟩`: è l'estensione con l'identità, senza
indici tensoriali. `fragment_necessary` e `fragment_threshold` sono le forme
con il guadagno e con l'errore. Il verso opposto è falso: `blind_pair` dà due
stati globali ortogonali che nessun effetto del frammento distingue.

Stati che commutano. Per due matrici diagonali `diag p`, `diag q` in
dimensione qualunque il taglio è `t ≤ Σ_i (p_i − q_i)⁺` (`diagonal_cut`): il
massimo è razionale ed è sempre raggiunto, dal proiettore diagonale sugli
indici con `p_i ≥ q_i` (`diagonal_maximum`). Vale contro ogni effetto
hermitiano, non solo diagonale.

`mixed_point` mette insieme le due parti in dimensione tre: per
`diag (1, 1, 0)` e `diag (0, 1, 1)` il limite a due stati ammette il guadagno
`3/4`, ma il massimo è `1/2`.
-/
import Universe.RedundancyCount

namespace Universe.MixedCut

open Universe.Ring Universe.RationalRecovery Universe.Recoverability Universe.EffectsDimension
open Universe.VisibilityBounds (Matrix act)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg sq_nonneg le_of_sq)
open Universe.BlockEffects (form2 two_state_bound)
open Universe.RedundancyCount (comb2 norm_comb quad_comb cross)

variable {n : Nat}

/-! Effetti su un frammento di due stati qualunque. -/

/-- Two vectors of a composite system by slices: for each word of the part
outside the fragment, the pair of the two vectors of the fragment. -/
abbrev Slices (n : Nat) := List (Col n × Col n)

/-- Squared norm of the first state. -/
def normU (hs : Slices n) : Rat := sum hs fun p => norm p.1

/-- Squared norm of the second state. -/
def normV (hs : Slices n) : Rat := sum hs fun p => norm p.2

/-- `Tr(E ρ)` for the reduced matrix `ρ = Σ_h |u_h⟩⟨u_h|` of the first state. -/
def respU (E : Matrix n) (hs : Slices n) : Rat := sum hs fun p => quad E p.1

/-- `Tr(E σ)` for the reduced matrix of the second state. -/
def respV (E : Matrix n) (hs : Slices n) : Rat := sum hs fun p => quad E p.2

/-- The inner product `Σ_h ⟨u_h, v_h⟩` of the two global states. -/
def overlap (hs : Slices n) : Gauss :=
  ⟨sum hs fun p => (inner p.1 p.2).re, sum hs fun p => (inner p.1 p.2).im⟩

/-- The off-diagonal entry of the compression of `E ⊗ 1` to the two global
states. -/
def crossS (E : Matrix n) (hs : Slices n) : Gauss :=
  ⟨sum hs fun p => (cross E p.1 p.2).re, sum hs fun p => (cross E p.1 p.2).im⟩

/-- `ν ν'` times the difference of the two normalized responses. -/
def gainF (E : Matrix n) (hs : Slices n) : Rat :=
  respU E hs * normV hs - respV E hs * normU hs

/-- `ν ν' − |g|²` for the two global states. -/
def gapF (hs : Slices n) : Rat := normU hs * normV hs - normSq (overlap hs)

/-- The form of a sum is the sum of the forms. -/
theorem form2_sum {α : Type} (l : List α) (P Q : α → Rat) (F : α → Gauss) (s t : Gauss) :
    sum l (fun x => form2 (P x) (Q x) (F x) s t) =
      form2 (sum l P) (sum l Q) ⟨sum l fun x => (F x).re, sum l fun x => (F x).im⟩ s t := by
  induction l with
  | nil =>
    show (0 : Rat) = form2 0 0 ⟨0, 0⟩ s t
    simp [form2, Gauss.normSq, Gauss.conj]
    grind
  | cons x l ih =>
    rw [sum_cons, ih]
    simp only [sum_cons, form2, Gauss.normSq, Gauss.conj, Gauss.re_mul, Gauss.im_mul]
    grind

/-- Every effect on the fragment obeys the squared Helstrom bound of the two
global states: `(p ν' − q ν)² ≤ ν ν' (ν ν' − |g|²)`. The reduced states are
mixed; the bound uses the global overlap `g`. -/
theorem fragment_upper (E : Matrix n) (hE : Valid E) (hs : Slices n) :
    gainF E hs * gainF E hs ≤ normU hs * normV hs * gapF hs := by
  unfold gainF gapF
  apply two_state_bound (normU hs) (normV hs) (respU E hs) (respV E hs) (crossS E hs)
    (overlap hs)
  intro s t
  unfold respU respV crossS normU normV overlap
  rw [← form2_sum, ← form2_sum]
  constructor
  · apply sum_nonneg
    intro p _
    rw [← quad_comb]
    exact (hE.2 _).1
  · apply sum_le
    intro p _
    rw [← quad_comb, ← norm_comb]
    exact (hE.2 _).2

/-- The necessary condition in the gain: a rational `t ≥ 0` reached by an
effect on the fragment has `t² ≤ 1 − V²`, with `V` the global visibility. -/
theorem fragment_necessary (E : Matrix n) (hE : Valid E) (hs : Slices n) (t : Rat)
    (ht : 0 ≤ t) (pos : 0 < normU hs * normV hs)
    (le : t * (normU hs * normV hs) ≤ gainF E hs) :
    t * t * (normU hs * normV hs) ≤ gapF hs := by
  have up := fragment_upper E hE hs
  have m := Rat.mul_nonneg (show 0 ≤ gainF E hs - t * (normU hs * normV hs) by grind)
    (show 0 ≤ gainF E hs + t * (normU hs * normV hs) by
      have := Rat.mul_nonneg ht (Rat.le_of_lt pos)
      grind)
  apply Rat.not_lt.mp
  intro lt
  have := Rat.mul_pos pos (show 0 < t * t * (normU hs * normV hs) - gapF hs by grind)
  grind

/-- The necessary condition in the error: an error `ε ≤ 1/2` reached by an
effect on the fragment has `V² ≤ 4 ε (1 − ε)`. -/
theorem fragment_threshold (E : Matrix n) (hE : Valid E) (hs : Slices n) (ε : Rat)
    (half : 2 * ε ≤ 1) (pos : 0 < normU hs * normV hs)
    (le : (1 - 2 * ε) * (normU hs * normV hs) ≤ gainF E hs) :
    normSq (overlap hs) ≤ 4 * ε * (1 - ε) * (normU hs * normV hs) := by
  have h := fragment_necessary E hE hs (1 - 2 * ε) (by grind) pos le
  unfold gapF at h
  grind

theorem quad_basis (E : Matrix n) (k : Fin n) : quad E (basis k) = (E k k).re :=
  (tr_proj E (basis k)).symm.trans (tr_P E k)

/-- The converse fails. One visible qubit and one hidden qubit: the two
global states `|00⟩ + |11⟩` and `|10⟩ + |01⟩` are orthogonal, so the bound
allows a perfect reading, but the reduced matrices coincide and no effect on
the visible qubit gains anything. -/
theorem blind_pair (E : Matrix 2) :
    let hs : Slices 2 := [(basis 0, basis 1), (basis 1, basis 0)]
    normU hs = 2 ∧ normV hs = 2 ∧ gapF hs = 4 ∧ gainF E hs = 0 := by
  intro hs
  have nu : normU hs = 2 := by decide +kernel
  have nv : normV hs = 2 := by decide +kernel
  have g : gapF hs = 4 := by decide +kernel
  refine ⟨nu, nv, g, ?_⟩
  unfold gainF
  rw [nu, nv]
  show (quad E (basis 0) + (quad E (basis 1) + 0)) * 2 -
    (quad E (basis 1) + (quad E (basis 0) + 0)) * 2 = 0
  grind

/-! Stati che commutano. -/

/-- The diagonal matrix with real diagonal `d`. -/
def diag (d : Fin n → Rat) : Matrix n := fun i j => if i = j then real (d i) else 0

theorem herm_diag (d : Fin n → Rat) : Herm (diag d) := by
  intro i j
  unfold diag
  by_cases h : i = j
  · subst h
    ext <;> simp [real, Gauss.conj]
  · have h' : ¬j = i := fun t => h t.symm
    ext <;> simp [h, h', Gauss.conj]

theorem act_diag (d : Fin n → Rat) (v : Col n) (i : Fin n) :
    act (diag d) v i = real (d i) * v i := by
  rw [act_eq]
  refine Eq.trans (total_congr _ _ _ fun j _ => ?_) (pick i fun j => real (d i) * v j)
  unfold diag
  split <;> ext <;> simp <;> grind

theorem quad_diag (d : Fin n → Rat) (v : Col n) :
    quad (diag d) v = sum (List.finRange n) fun i => d i * normSq (v i) := by
  unfold quad
  rw [inner_eq, re_total]
  apply sum_congr
  intro i _
  rw [act_diag]
  simp [real, normSq, Gauss.conj]
  grind

theorem norm_eq (v : Col n) : norm v = sum (List.finRange n) fun i => normSq (v i) := by
  unfold norm
  rw [inner_eq, re_total]
  apply sum_congr
  intro i _
  simp [normSq, Gauss.conj]
  grind

/-- A diagonal matrix with entries between zero and one is an effect. -/
theorem diag_valid (d : Fin n → Rat) (h : ∀ i, 0 ≤ d i ∧ d i ≤ 1) : Valid (diag d) := by
  refine ⟨herm_diag d, fun v => ?_⟩
  rw [quad_diag, norm_eq]
  constructor
  · apply sum_nonneg
    intro i _
    exact Rat.mul_nonneg (h i).1 (normSq_nonneg _)
  · apply sum_le
    intro i _
    have := Rat.mul_nonneg (show 0 ≤ 1 - d i by have := (h i).2; grind) (normSq_nonneg (v i))
    grind

/-- The response of an effect on a diagonal state sees only its diagonal. -/
theorem tr_diag (d : Fin n → Rat) (E : Matrix n) :
    tr (diag d) E = sum (List.finRange n) fun k => d k * (E k k).re := by
  unfold tr
  apply sum_congr
  intro k _
  rw [← re_total]
  have e : total (List.finRange n) (fun l => diag d k l * E l k) = real (d k) * E k k := by
    refine Eq.trans (total_congr _ _ _ fun l _ => ?_) (pick k fun l => real (d k) * E l k)
    unfold diag
    split <;> ext <;> simp <;> grind
  rw [e]
  simp [real]
  grind

/-- The diagonal of an effect lies between zero and one. -/
theorem diag_entry (E : Matrix n) (hE : Valid E) (k : Fin n) :
    0 ≤ (E k k).re ∧ (E k k).re ≤ 1 := by
  have h := hE.2 (basis k)
  rw [norm_basis, quad_basis] at h
  exact h

/-- `Σ_i (p_i − q_i)⁺`: for normalized states, the total variation. -/
def tv (p q : Fin n → Rat) : Rat := sum (List.finRange n) fun i => pos (p i - q i)

/-- The difference of the two responses. -/
def gainD (p q : Fin n → Rat) (E : Matrix n) : Rat := tr (diag p) E - tr (diag q) E

/-- Accept the indices where the first state weighs at least as much. -/
def accept (p q : Fin n → Rat) : Fin n → Rat := fun i => if 0 ≤ p i - q i then 1 else 0

/-- Every effect, Hermitian and not only diagonal, gains at most the total
variation. -/
theorem diagonal_upper (p q : Fin n → Rat) (E : Matrix n) (hE : Valid E) :
    gainD p q E ≤ tv p q := by
  unfold gainD tv
  rw [tr_diag, tr_diag]
  have h : sum (List.finRange n) (fun k => p k * (E k k).re) ≤
      sum (List.finRange n) (fun k => pos (p k - q k) + q k * (E k k).re) := by
    apply sum_le
    intro k _
    obtain ⟨x0, x1⟩ := diag_entry E hE k
    by_cases c : 0 ≤ p k - q k
    · have := Rat.mul_nonneg c (show 0 ≤ 1 - (E k k).re by grind)
      simp only [pos, c, ↓reduceIte]
      grind
    · have := Rat.mul_nonneg (show 0 ≤ q k - p k by grind) x0
      simp only [pos, c, ↓reduceIte]
      grind
  rw [EffectsDimension.sum_add] at h
  grind

/-- The diagonal projector is an effect and reaches the total variation. -/
theorem diagonal_attained (p q : Fin n → Rat) :
    Valid (diag (accept p q)) ∧ gainD p q (diag (accept p q)) = tv p q := by
  constructor
  · apply diag_valid
    intro i
    unfold accept
    split <;> exact ⟨by decide +kernel, by decide +kernel⟩
  · unfold gainD tv
    rw [tr_diag, tr_diag]
    have h : sum (List.finRange n) (fun k => p k * (diag (accept p q) k k).re) =
        sum (List.finRange n)
          (fun k => pos (p k - q k) + q k * (diag (accept p q) k k).re) := by
      apply sum_congr
      intro k _
      by_cases c : 0 ≤ p k - q k
      · simp [diag, real, accept, pos, c]
        grind
      · simp [diag, real, accept, pos, c]
        grind
    rw [EffectsDimension.sum_add] at h
    grind

/-- The cut for two commuting mixed states in any dimension: a rational `t`
is a reachable difference of the responses exactly when it is at most the
total variation. -/
theorem diagonal_cut (p q : Fin n → Rat) (t : Rat) :
    (∃ E : Matrix n, Valid E ∧ t ≤ gainD p q E) ↔ t ≤ tv p q := by
  constructor
  · rintro ⟨E, hE, le⟩
    exact Rat.le_trans le (diagonal_upper p q E hE)
  · intro le
    obtain ⟨v, g⟩ := diagonal_attained p q
    exact ⟨_, v, by rw [g]; exact le⟩

/-- The cut of two commuting states always has a greatest element, and it is
rational: unlike two pure states, no square is needed. -/
theorem diagonal_maximum (p q : Fin n → Rat) :
    ∃ E : Matrix n, Valid E ∧ gainD p q E = tv p q ∧
      ∀ E' : Matrix n, Valid E' → gainD p q E' ≤ gainD p q E := by
  obtain ⟨v, g⟩ := diagonal_attained p q
  exact ⟨_, v, g, fun E' hE' => by rw [g]; exact diagonal_upper p q E' hE'⟩

/-- The same cut in the error, for two states of equal mass `m = Σ p`: the
sum of the two errors is at most `2 ε m` for some effect exactly when
`(1 − 2 ε) m` is at most the total variation. -/
theorem diagonal_threshold (p q : Fin n → Rat) (ε : Rat) :
    (∃ E : Matrix n, Valid E ∧
      (sum (List.finRange n) p - tr (diag p) E) + tr (diag q) E ≤
        2 * ε * sum (List.finRange n) p) ↔
      (1 - 2 * ε) * sum (List.finRange n) p ≤ tv p q := by
  rw [← diagonal_cut p q]
  unfold gainD
  constructor <;> rintro ⟨E, hE, le⟩ <;> exact ⟨E, hE, by grind⟩

/-! Il limite a due stati non è il taglio degli stati misti. -/

/-- Dimension three, `ρ = diag (1, 1, 0)` and `σ = diag (0, 1, 1)`, of mass
two. The slices `(e₀, e₂)`, `(e₁, e₁)` are two global states with these
reduced matrices and overlap `1`. The two-state bound allows the normalized
gain `3/4`, since `(3/4)² ≤ 1 − 1/4`. No effect reaches it: the cut is the
total variation, the maximum is `1/2` and it is attained. -/
theorem mixed_point :
    let p : Fin 3 → Rat := vec3 1 1 0
    let q : Fin 3 → Rat := vec3 0 1 1
    let hs : Slices 3 := [(basis 0, basis 2), (basis 1, basis 1)]
    (∀ E : Matrix 3, respU E hs = tr (diag p) E ∧ respV E hs = tr (diag q) E) ∧
    (3/4 : Rat) * (3/4) * (normU hs * normV hs) ≤ gapF hs ∧
    (¬ ∃ E : Matrix 3, Valid E ∧ (3/4) * (normU hs * normV hs) ≤ gainF E hs) ∧
    ∃ E : Matrix 3, Valid E ∧ gainF E hs = (1/2) * (normU hs * normV hs) ∧
      ∀ E' : Matrix 3, Valid E' → gainF E' hs ≤ gainF E hs := by
  intro p q hs
  have nu : normU hs = 2 := by decide +kernel
  have nv : normV hs = 2 := by decide +kernel
  have g : gapF hs = 3 := by decide +kernel
  have t : tv p q = 1 := by decide +kernel
  have link : ∀ E : Matrix 3, respU E hs = tr (diag p) E ∧ respV E hs = tr (diag q) E := by
    intro E
    rw [tr_diag, tr_diag]
    constructor
    · show quad E (basis 0) + (quad E (basis 1) + 0) =
        p 0 * (E 0 0).re + (p 1 * (E 1 1).re + (p 2 * (E 2 2).re + 0))
      rw [quad_basis, quad_basis]
      show _ = (1 : Rat) * (E 0 0).re + (1 * (E 1 1).re + (0 * (E 2 2).re + 0))
      grind
    · show quad E (basis 2) + (quad E (basis 1) + 0) =
        q 0 * (E 0 0).re + (q 1 * (E 1 1).re + (q 2 * (E 2 2).re + 0))
      rw [quad_basis, quad_basis]
      show _ = (0 : Rat) * (E 0 0).re + (1 * (E 1 1).re + (1 * (E 2 2).re + 0))
      grind
  have gain : ∀ E : Matrix 3, gainF E hs = 2 * gainD p q E := by
    intro E
    unfold gainF gainD
    rw [(link E).1, (link E).2, nu, nv]
    grind
  refine ⟨link, ?_, ?_, ?_⟩
  · rw [nu, nv, g]
    decide +kernel
  · rintro ⟨E, hE, le⟩
    have up := diagonal_upper p q E hE
    rw [gain, nu, nv] at le
    rw [t] at up
    grind
  · obtain ⟨v, a⟩ := diagonal_attained p q
    refine ⟨_, v, ?_, ?_⟩
    · rw [gain, a, t, nu, nv]
      decide +kernel
    · intro E' hE'
      have up := diagonal_upper p q E' hE'
      rw [gain, gain, a]
      grind

end Universe.MixedCut
