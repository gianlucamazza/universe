/-
Due stati misti che non commutano: il taglio esatto con una decomposizione
spettrale razionale, e limiti razionali certificati senza di essa.

Un operatore hermitiano è dato come lista di pesi reali e vettori di `ℚ(i)ⁿ`
(`Ens`): `Σ c |u⟩⟨u|`, senza normalizzare i vettori. `resp l E` è
`Tr(E Σ c |u⟩⟨u|)` (`resp_tr`). Una lista rappresenta la differenza delle
risposte di due stati quando `g E = resp l E` per ogni `E` (`Splits`): vale
per due matrici con `ρ = σ + Σ c |u⟩⟨u|` (`splits_matrix`), per le fette di
un frammento (`slices_splits`) e per due stati diagonali (`diag_splits`).

Limite superiore. Ogni lista è un certificato duale: `Σ c⁺ |u⟩⟨u|` domina la
differenza ed è positivo, quindi ogni effetto guadagna al più
`bound l = Σ c⁺ ⟨u, u⟩` (`certificate_upper`). Non serve ortogonalità. Ogni
effetto dà un limite inferiore, e i due limiti racchiudono il taglio
(`cut_bracket`).

Taglio esatto. Se i vettori sono a due a due ortogonali e non nulli
(`Orth`), la lista è una decomposizione spettrale razionale con autovalori
`c ⟨u, u⟩`. Il proiettore razionale sugli autovettori di autovalore non
negativo (`accept`) è un effetto, per la disuguaglianza di Bessel
(`bessel`, `accept_valid`), e raggiunge il limite (`accept_resp`). Quindi il
taglio è `t ≤ Σ λ⁺`, con massimo razionale raggiunto (`spectral_cut`,
`spectral_maximum`): i due limiti coincidono. Il caso che commuta è un
corollario (`commuting_cut`), e lo stesso vale per un frammento
(`fragment_spectral_cut`).

Senza decomposizione razionale. In dimensione tre, `ρ = |e₀+e₁⟩⟨e₀+e₁| +
|e₀⟩⟨e₀| + |e₂⟩⟨e₂|` e `σ = 2|e₁⟩⟨e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂|` hanno rango
pieno, traccia 4 e non commutano. La differenza ha autovalori `±√2` e `0`.
Il taglio è `t ≤ 0` oppure `t² ≤ 2` (`root_two_cut`), non ha massimo
(`root_two_no_maximum`), nessuna lista ortogonale razionale rappresenta la
differenza (`root_two_no_spectral`), e i certificati razionali `cert`
scendono a ogni razionale `t > 0` con `t² ≥ 2` (`root_two_certificates`)
senza incontrare gli effetti (`root_two_never_meet`).
-/
import Universe.MixedCut
import Universe.ShapleyReaders

namespace Universe.SpectralCut

open Universe.Ring Universe.RationalRecovery Universe.Recoverability Universe.EffectsDimension
open Universe.VisibilityBounds (Matrix act)
open Universe.LocalRecovery (normSq normSq_nonneg)
open Universe.JointReaders (sum sum_cons sum_congr sum_mul sum_le sum_nonneg cauchy)
open Universe.BlockEffects (form2)
open Universe.RedundancyCount (comb2 norm_comb quad_comb cross inner_comb_right gap gain2
  two_state_cut)

variable {n : Nat}

/-! Operatori hermitiani come liste di pesi e vettori. -/

/-- The Hermitian operator `Σ c |u⟩⟨u|`: real weights and vectors, not
normalized. A state when the weights are nonnegative. -/
abbrev Ens (n : Nat) := List (Rat × Col n)

/-- `Tr(E Σ c |u⟩⟨u|) = Σ c ⟨u, E u⟩`. -/
def resp (l : Ens n) (E : Matrix n) : Rat := sum l fun p => p.1 * quad E p.2

/-- The trace of the dual certificate `Σ c⁺ |u⟩⟨u|`. For orthogonal vectors,
the sum of the positive eigenvalues. -/
def bound (l : Ens n) : Rat := sum l fun p => pos p.1 * norm p.2

/-- The matrix `Σ c |u⟩⟨u|`. -/
def op (l : Ens n) : Matrix n := comb (l.map fun p => (p.1, proj p.2))

theorem op_cons (p : Rat × Col n) (l : Ens n) :
    op (p :: l) = add (smul p.1 (proj p.2)) (op l) := rfl

theorem resp_cons (p : Rat × Col n) (l : Ens n) (E : Matrix n) :
    resp (p :: l) E = p.1 * quad E p.2 + resp l E := rfl

theorem resp_tr (l : Ens n) (E : Matrix n) : resp l E = tr E (op l) := by
  induction l with
  | nil => exact (map_zero (tr_additive E)).symm
  | cons p l ih => rw [resp_cons, op_cons, tr_add, tr_smul, tr_proj, ih]

theorem herm_op (l : Ens n) : Herm (op l) := by
  induction l with
  | nil => exact herm_zero
  | cons p l ih =>
    rw [op_cons]
    exact herm_add (herm_smul _ (herm_proj _)) ih

theorem quad_op (l : Ens n) (v : Col n) :
    quad (op l) v = sum l fun p => p.1 * normSq (inner p.2 v) := by
  induction l with
  | nil => exact quad_zero v
  | cons p l ih => rw [op_cons, quad_add, quad_smul, quad_proj, ih, sum_cons]

theorem tr_comm (A B : Matrix n) : tr A B = tr B A := by
  unfold tr
  rw [ShapleyReaders.sum_swap]
  apply sum_congr
  intro k _
  apply sum_congr
  intro l _
  rw [Gauss.mul_comm]

/-! Rappresentare la differenza di due risposte. -/

/-- The list `l` represents the gain `g`: `g E = Tr(E Σ c |u⟩⟨u|)` for every
matrix `E`. -/
def Splits (g : Matrix n → Rat) (l : Ens n) : Prop := ∀ E : Matrix n, g E = resp l E

/-- Two lists with the same matrix represent the same gain. -/
theorem splits_of_op (g : Matrix n → Rat) (a b : Ens n) (h : Splits g a)
    (e : ∀ i j, op a i j = op b i j) : Splits g b := by
  intro E
  have m : op a = op b := by
    funext i j
    exact e i j
  rw [h E, resp_tr, resp_tr, m]

/-- Two Hermitian matrices with `ρ = σ + Σ c |u⟩⟨u|`. -/
theorem splits_matrix (ρ σ : Matrix n) (l : Ens n) (h : ∀ i j, ρ i j = σ i j + op l i j) :
    Splits (fun E => tr ρ E - tr σ E) l := by
  intro E
  have e : ρ = add σ (op l) := by
    funext i j
    exact h i j
  show tr ρ E - tr σ E = resp l E
  rw [resp_tr, tr_comm ρ E, tr_comm σ E, e, tr_add]
  grind

/-- Two states given as lists. -/
theorem splits_pair (ρ σ : Ens n) :
    Splits (fun E => resp ρ E - resp σ E) (ρ ++ σ.map fun p => (-p.1, p.2)) := by
  intro E
  show resp ρ E - resp σ E = sum _ _
  rw [sum_append, BlockEffects.sum_map]
  have e : sum σ (fun p => -p.1 * quad E p.2) = -1 * resp σ E := by
    rw [resp, ← sum_mul]
    apply sum_congr
    intro p _
    grind
  rw [e]
  show resp ρ E - resp σ E = resp ρ E + -1 * resp σ E
  grind

/-- The reduced states of a fragment, as a signed list. -/
def signed (hs : MixedCut.Slices n) : Ens n :=
  (hs.map fun p => ((1 : Rat), p.1)) ++ hs.map fun p => ((-1 : Rat), p.2)

/-- The slices of a fragment: the difference of the two responses. -/
theorem slices_splits (hs : MixedCut.Slices n) :
    Splits (fun E => MixedCut.respU E hs - MixedCut.respV E hs) (signed hs) := by
  intro E
  show MixedCut.respU E hs - MixedCut.respV E hs = sum (signed hs) _
  unfold signed MixedCut.respU MixedCut.respV
  rw [sum_append, BlockEffects.sum_map, BlockEffects.sum_map]
  have a : sum hs (fun p => (1 : Rat) * quad E p.1) = sum hs (fun p => quad E p.1) :=
    sum_congr _ _ _ fun p _ => by grind
  have b : sum hs (fun p => (-1 : Rat) * quad E p.2) = -1 * sum hs (fun p => quad E p.2) :=
    sum_mul _ _ _
  rw [a, b]
  grind

/-! Il limite superiore: ogni lista è un certificato duale. -/

/-- Every effect gains at most `Σ c⁺ ⟨u, u⟩`, for any vectors. -/
theorem certificate_upper (l : Ens n) (E : Matrix n) (hE : Valid E) : resp l E ≤ bound l := by
  apply sum_le
  intro p _
  obtain ⟨q0, q1⟩ := hE.2 p.2
  unfold pos
  by_cases c : 0 ≤ p.1
  · have := Rat.mul_nonneg c (show 0 ≤ norm p.2 - quad E p.2 by grind)
    simp only [c, ↓reduceIte]
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -p.1 by grind) q0
    simp only [c, ↓reduceIte]
    grind

/-- An effect below, a certificate above: the cut lies between the two. -/
theorem cut_bracket (g : Matrix n → Rat) (l : Ens n) (h : Splits g l) (E₀ : Matrix n)
    (h₀ : Valid E₀) (t : Rat) :
    (t ≤ g E₀ → ∃ E : Matrix n, Valid E ∧ t ≤ g E) ∧
    ((∃ E : Matrix n, Valid E ∧ t ≤ g E) → t ≤ bound l) ∧ g E₀ ≤ bound l := by
  refine ⟨fun le => ⟨E₀, h₀, le⟩, ?_, ?_⟩
  · rintro ⟨E, hE, le⟩
    rw [h E] at le
    exact Rat.le_trans le (certificate_upper l E hE)
  · rw [h E₀]
    exact certificate_upper l E₀ h₀

/-! Decomposizioni spettrali razionali. -/

/-- Nonzero vectors, orthogonal in pairs: a rational spectral decomposition
with eigenvalues `c ⟨u, u⟩`. -/
def Orth (l : Ens n) : Prop :=
  (∀ p ∈ l, 0 < norm p.2) ∧ l.Pairwise fun p q => inner p.2 q.2 = 0

theorem inner_flip {x y : Col n} (h : inner x y = 0) : inner y x = 0 := by
  rw [symm, h]
  rfl

/-- Remove from `v` its component along `u`: the norm drops by
`|⟨u, v⟩|² / ⟨u, u⟩`. -/
theorem residual_norm (u v : Col n) (t : Rat) (ht : t * norm u = 1) :
    norm (comb2 1 (-(real t * inner u v)) v u) = norm v - t * normSq (inner u v) := by
  have e : norm (comb2 1 (-(real t * inner u v)) v u) =
      norm v + (t * norm u) * (t * normSq (inner u v)) - 2 * (t * normSq (inner u v)) := by
    rw [norm_comb, symm v u]
    simp [form2, Gauss.normSq, Gauss.conj, real, normSq]
    grind
  rw [e, ht]
  grind

/-- Bessel's inequality for orthogonal rational vectors, with weights at
most the inverse norms. -/
theorem bessel : ∀ l : Ens n, (∀ p ∈ l, 0 < norm p.2) →
    l.Pairwise (fun p q => inner p.2 q.2 = 0) →
    (∀ p ∈ l, 0 ≤ p.1 ∧ p.1 * norm p.2 ≤ 1) → ∀ v : Col n,
    sum l (fun p => p.1 * normSq (inner p.2 v)) ≤ norm v
  | [], _, _, _, v => norm_nonneg v
  | p :: l, hn, ho, hw, v => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.mp ho
    have N := hn p (List.mem_cons_self ..)
    obtain ⟨w0, w1⟩ := hw p (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ : ∃ t : Rat, t * norm p.2 = 1 :=
      ⟨1 / norm p.2, Rat.div_mul_cancel (by grind)⟩
    have ih := bessel l (fun q hq => hn q (List.mem_cons_of_mem _ hq)) o2
      (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      (comb2 1 (-(real t * inner p.2 v)) v p.2)
    rw [residual_norm p.2 v t ht,
      sum_congr l _ (fun q => q.1 * normSq (inner q.2 v)) (fun q hq => by
        rw [inner_comb_right, inner_flip (o1 q hq)]
        congr 2
        ext <;> simp <;> grind)] at ih
    rw [sum_cons]
    have g0 := normSq_nonneg (inner p.2 v)
    have tw : p.1 ≤ t := by
      apply Rat.not_lt.mp
      intro lt
      have := Rat.mul_pos (show 0 < p.1 - t by grind) N
      grind
    have := Rat.mul_nonneg (show 0 ≤ t - p.1 by grind) g0
    grind

/-- Weight `1 / ⟨u, u⟩` on the vectors of nonnegative weight, zero on the
others. -/
def keep (l : Ens n) : Ens n :=
  l.map fun p => ((if 0 ≤ p.1 then (norm p.2)⁻¹ else 0), p.2)

/-- The rational projector on the eigenvectors of nonnegative eigenvalue. -/
def accept (l : Ens n) : Matrix n := op (keep l)

theorem keep_weight (p : Rat × Col n) (N : 0 < norm p.2) :
    0 ≤ (if 0 ≤ p.1 then (norm p.2)⁻¹ else 0) ∧
      (if 0 ≤ p.1 then (norm p.2)⁻¹ else 0) * norm p.2 ≤ 1 := by
  have i := Rat.inv_mul_cancel (norm p.2) (by grind)
  have i0 : 0 ≤ (norm p.2)⁻¹ := by
    apply Rat.not_lt.mp
    intro neg
    have := Rat.mul_pos (show 0 < -(norm p.2)⁻¹ by grind) N
    grind
  split <;> constructor <;> grind

/-- The projector is an effect. -/
theorem accept_valid (l : Ens n) (o : Orth l) : Valid (accept l) := by
  refine ⟨herm_op _, fun v => ?_⟩
  unfold accept
  rw [quad_op]
  constructor
  · apply sum_nonneg
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact Rat.mul_nonneg (keep_weight p (o.1 p hp)).1 (normSq_nonneg _)
  · apply bessel
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact o.1 p hp
    · exact List.pairwise_map.mpr o.2
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact keep_weight p (o.1 p hp)

theorem normSq_self (u : Col n) : normSq (inner u u) = norm u * norm u := by
  have := RedundancyCount.inner_self_im u
  simp [normSq, norm, this]
  grind

/-- The projector reaches the certificate. -/
theorem accept_resp : ∀ l : Ens n, Orth l → resp l (accept l) = bound l
  | [], _ => rfl
  | p :: l, o => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.mp o.2
    have N := o.1 p (List.mem_cons_self ..)
    have ih := accept_resp l ⟨fun q hq => o.1 q (List.mem_cons_of_mem _ hq), o2⟩
    have step : ∀ v : Col n, quad (accept (p :: l)) v =
        (if 0 ≤ p.1 then (norm p.2)⁻¹ else 0) * normSq (inner p.2 v) + quad (accept l) v := by
      intro v
      unfold accept
      rw [quad_op, quad_op]
      rfl
    have head : quad (accept l) p.2 = 0 := by
      unfold accept
      rw [quad_op, keep, BlockEffects.sum_map,
        sum_congr l _ (fun _ => (0 : Rat)) (fun q hq => by
          rw [inner_flip (o1 q hq)]
          simp [normSq]
          grind), BlockEffects.sum_zero]
    have tail : resp l (accept (p :: l)) = resp l (accept l) := by
      apply sum_congr
      intro q hq
      rw [step, o1 q hq]
      simp [normSq]
      grind
    have i := Rat.inv_mul_cancel (norm p.2) (by grind)
    rw [resp_cons, tail, ih, step, head, normSq_self]
    show _ = pos p.1 * norm p.2 + bound l
    unfold pos
    by_cases c : 0 ≤ p.1
    · simp only [c, ↓reduceIte]
      have e : p.1 * ((norm p.2)⁻¹ * (norm p.2 * norm p.2) + 0) =
          p.1 * ((norm p.2)⁻¹ * norm p.2) * norm p.2 := by grind
      rw [e, i]
      grind
    · simp only [c, ↓reduceIte]
      grind

/-- The exact cut with a rational spectral decomposition: a rational `t` is
a reachable gain exactly when it is at most the sum of the positive
eigenvalues. -/
theorem spectral_cut (g : Matrix n → Rat) (l : Ens n) (h : Splits g l) (o : Orth l) (t : Rat) :
    (∃ E : Matrix n, Valid E ∧ t ≤ g E) ↔ t ≤ bound l := by
  constructor
  · rintro ⟨E, hE, le⟩
    rw [h E] at le
    exact Rat.le_trans le (certificate_upper l E hE)
  · intro le
    exact ⟨accept l, accept_valid l o, by rw [h, accept_resp l o]; exact le⟩

/-- The cut then has a rational maximum, reached by a rational projector:
the lower bound of this effect and the upper bound of the certificate
coincide. -/
theorem spectral_maximum (g : Matrix n → Rat) (l : Ens n) (h : Splits g l) (o : Orth l) :
    ∃ E : Matrix n, Valid E ∧ g E = bound l ∧ ∀ E' : Matrix n, Valid E' → g E' ≤ g E := by
  have a : g (accept l) = bound l := by rw [h, accept_resp l o]
  refine ⟨accept l, accept_valid l o, a, fun E' hE' => ?_⟩
  rw [a, h E']
  exact certificate_upper l E' hE'

/-- The same for a fragment: if an orthogonal list has the matrix of the
difference of the two reduced states, the cut of the fragment is the sum of
its positive eigenvalues. -/
theorem fragment_spectral_cut (hs : MixedCut.Slices n) (l : Ens n) (o : Orth l)
    (e : ∀ i j, op (signed hs) i j = op l i j) (t : Rat) :
    (∃ E : Matrix n, Valid E ∧ t ≤ MixedCut.respU E hs - MixedCut.respV E hs) ↔
      t ≤ bound l :=
  spectral_cut _ l (splits_of_op _ _ _ (slices_splits hs) e) o t

/-! Il caso che commuta come corollario. -/

/-- The levels of two diagonal states: eigenvalue `p_i − q_i` on `e_i`. -/
def levels (p q : Fin n → Rat) : Ens n := (List.finRange n).map fun i => (p i - q i, basis i)

theorem diag_splits (p q : Fin n → Rat) : Splits (MixedCut.gainD p q) (levels p q) := by
  intro E
  unfold MixedCut.gainD levels resp
  rw [MixedCut.tr_diag, MixedCut.tr_diag, BlockEffects.sum_map]
  have e : sum (List.finRange n) (fun k => p k * (E k k).re) =
      sum (List.finRange n) (fun k => (p k - q k) * quad E (basis k) + q k * (E k k).re) := by
    apply sum_congr
    intro k _
    rw [MixedCut.quad_basis]
    grind
  rw [e, sum_add]
  grind

theorem levels_orth (p q : Fin n → Rat) : Orth (levels p q) := by
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    show 0 < norm (basis i)
    rw [norm_basis]
    decide +kernel
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange n)
    intro i j ne
    show inner (basis i) (basis j) = 0
    rw [basis_inner]
    simp [basis, ne]

theorem levels_bound (p q : Fin n → Rat) : bound (levels p q) = MixedCut.tv p q := by
  unfold bound levels MixedCut.tv
  rw [BlockEffects.sum_map]
  apply sum_congr
  intro i _
  show pos (p i - q i) * norm (basis i) = _
  rw [norm_basis]
  grind

/-- `Universe.MixedCut.diagonal_cut` as a corollary of the spectral cut. -/
theorem commuting_cut (p q : Fin n → Rat) (t : Rat) :
    (∃ E : Matrix n, Valid E ∧ t ≤ MixedCut.gainD p q E) ↔ t ≤ MixedCut.tv p q := by
  rw [← levels_bound]
  exact spectral_cut _ _ (diag_splits p q) (levels_orth p q) t

/-! Una coppia senza decomposizione spettrale razionale. -/

/-- `e₀ + e₁`. -/
def plus : Col 3 := comb2 1 1 (basis 0) (basis 1)

/-- `|e₀+e₁⟩⟨e₀+e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂|`: full rank, trace 4. -/
def rho : Ens 3 := [(1, plus), (1, basis 0), (1, basis 2)]

/-- `2|e₁⟩⟨e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂|`: diagonal, trace 4. -/
def sigma : Ens 3 := [(2, basis 1), (1, basis 0), (1, basis 2)]

/-- The gain of an effect on the pair. -/
def gainRS (E : Matrix 3) : Rat := resp rho E - resp sigma E

theorem gain_pair (E : Matrix 3) : gainRS E = quad E plus - 2 * quad E (basis 1) := by
  simp [gainRS, resp, rho, sigma, sum]
  grind

/-- The gain is the two-state gain of `e₀ + e₁` against `e₁`, with norms
two and one. -/
theorem gain_two_state (E : Matrix 3) : gainRS E = gain2 E plus (basis 1) := by
  have np : norm plus = 2 := by decide +kernel
  rw [gain_pair, gain2, np, norm_basis]
  grind

/-- The cut of the pair: a rational `t` is a reachable gain exactly when
`t ≤ 0` or `t² ≤ 2`. The supremum is `√2`. -/
theorem root_two_cut (t : Rat) :
    (∃ E : Matrix 3, Valid E ∧ t ≤ gainRS E) ↔ (t ≤ 0 ∨ t * t ≤ 2) := by
  have np : norm plus = 2 := by decide +kernel
  have gp : gap plus (basis 1) = 1 := by decide +kernel
  rcases Classical.em (t ≤ 0) with neg | pos
  · refine ⟨fun _ => .inl neg, fun _ => ⟨zero, zero_valid, ?_⟩⟩
    rw [gain_pair, quad_zero, quad_zero]
    grind
  · have key := two_state_cut plus (basis (1 : Fin 3)) (t / 2) (by grind)
      (by rw [np]; decide +kernel) (by rw [norm_basis]; decide +kernel)
    rw [np, norm_basis, gp] at key
    constructor
    · rintro ⟨E, hE, le⟩
      have := key.mp ⟨E, hE, by rw [← gain_two_state]; grind⟩
      exact .inr (by grind)
    · rintro (h | h)
      · exact absurd h pos
      · obtain ⟨E, hE, le⟩ := key.mpr (by grind)
        exact ⟨E, hE, by rw [gain_two_state]; grind⟩

/-- The cut has no greatest element: every effect can be improved. -/
theorem root_two_no_maximum :
    ¬ ∃ E : Matrix 3, Valid E ∧ ∀ E' : Matrix 3, Valid E' → gainRS E' ≤ gainRS E := by
  rintro ⟨E, hE, mx⟩
  have g0 : 0 ≤ gainRS E := by
    have := mx zero zero_valid
    rw [gain_pair zero, quad_zero, quad_zero] at this
    grind
  have sq : gainRS E * gainRS E ≤ 2 := by
    rcases (root_two_cut (gainRS E)).mp ⟨E, hE, Rat.le_refl⟩ with h | h
    · have : gainRS E = 0 := by grind
      rw [this]
      decide +kernel
    · exact h
  have ne := VisibilityCut.irrational (gainRS E)
  obtain ⟨t, ht⟩ : ∃ t : Rat, t * (gainRS E + 2) = 2 * gainRS E + 2 :=
    ⟨(2 * gainRS E + 2) / (gainRS E + 2), Rat.div_mul_cancel (by grind)⟩
  have e1 : (t - gainRS E) * (gainRS E + 2) = 2 - gainRS E * gainRS E := by
    have : (t - gainRS E) * (gainRS E + 2) =
        t * (gainRS E + 2) - gainRS E * (gainRS E + 2) := by grind
    rw [ht] at this
    grind
  have e2 : (t * t - 2) * ((gainRS E + 2) * (gainRS E + 2)) =
      2 * (gainRS E * gainRS E - 2) := by
    have : (t * t - 2) * ((gainRS E + 2) * (gainRS E + 2)) =
        (t * (gainRS E + 2)) * (t * (gainRS E + 2)) -
          2 * ((gainRS E + 2) * (gainRS E + 2)) := by grind
    rw [ht] at this
    grind
  have up : gainRS E < t := by
    apply Rat.not_le.mp
    intro le
    have := Rat.mul_nonneg (show 0 ≤ gainRS E - t by grind) (show 0 ≤ gainRS E + 2 by grind)
    grind
  have tt : t * t ≤ 2 := by
    apply Rat.not_lt.mp
    intro big
    have := Rat.mul_pos (show 0 < t * t - 2 by grind)
      (Rat.mul_pos (show 0 < gainRS E + 2 by grind) (show 0 < gainRS E + 2 by grind))
    grind
  obtain ⟨E', hE', le⟩ := (root_two_cut t).mpr (.inr tt)
  have := mx E' hE'
  grind

/-- No rational orthogonal list represents the difference of the pair: the
eigenvectors are not rational. -/
theorem root_two_no_spectral : ¬ ∃ l : Ens 3, Orth l ∧ Splits gainRS l := by
  rintro ⟨l, o, h⟩
  obtain ⟨E, hE, _, mx⟩ := spectral_maximum gainRS l h o
  exact root_two_no_maximum ⟨E, hE, mx⟩

/-- The certificate of parameter `c`, with `k = 1/(4c)`: the columns of
`D + c` with weight `k` and those of `D − c` with weight `−k`, in the plane
`e₀, e₁` (the third columns cancel in the matrix and are left out), where `D` is
the difference of the pair. It is `((D + c)² − (D − c)²)/(4c) = D`. -/
def cert (k c : Rat) : Ens 3 :=
  [(k, comb2 (real (1 + c)) 1 (basis 0) (basis 1)),
   (k, comb2 1 (real (c - 1)) (basis 0) (basis 1)),
   (-k, comb2 (real (1 - c)) 1 (basis 0) (basis 1)),
   (-k, comb2 1 (real (-1 - c)) (basis 0) (basis 1))]

theorem cert_splits (k c : Rat) (hk : k * (4 * c) = 1) : Splits gainRS (cert k c) := by
  intro E
  have e : resp (cert k c) E = k * (4 * c) *
      (quad E (basis 0) - quad E (basis 1) + 2 * (cross E (basis 0) (basis 1)).re) := by
    simp [cert, resp, sum, quad_comb, form2, real, Gauss.normSq, Gauss.conj]
    grind
  rw [e, hk, gain_pair, plus, quad_comb]
  simp [form2, Gauss.normSq, Gauss.conj]
  grind

/-- Its bound is `1/c + c/2`. -/
theorem cert_bound (k c : Rat) (hk : k * (4 * c) = 1) (c0 : 0 < c) :
    2 * c * bound (cert k c) = 2 + c * c := by
  have k0 : 0 ≤ k := by
    apply Rat.not_lt.mp
    intro neg
    have := Rat.mul_pos (show 0 < -k by grind) (show 0 < 4 * c by grind)
    grind
  have kn : k ≠ 0 := by
    intro z
    rw [z] at hk
    grind
  have n0 : norm (basis (0 : Fin 3)) = 1 := norm_basis 0
  have n1 : norm (basis (1 : Fin 3)) = 1 := norm_basis 1
  have g : inner (basis (0 : Fin 3)) (basis 1) = 0 := by decide +kernel
  have p1 : pos k = k := by simp [pos, k0]
  have p2 : pos (-k) = 0 := by
    have : ¬ 0 ≤ -k := by grind
    simp [pos, this]
  have e : bound (cert k c) = k * (4 + 2 * (c * c)) := by
    simp [cert, bound, sum, norm_comb, n0, n1, g, p1, p2, form2, real, Gauss.normSq,
      Gauss.conj]
    grind
  have f : 2 * c * (k * (4 + 2 * (c * c))) = k * (4 * c) * (2 + c * c) := by grind
  rw [e, f, hk]
  grind

/-- Rational certificates come down to every rational `t > 0` with
`t² ≥ 2`, and rational effects go up to every rational `t` with `t² ≤ 2`:
the two certified bounds close on `√2`. They never meet
(`root_two_never_meet`). -/
theorem root_two_certificates (t : Rat) (t0 : 0 < t) :
    (2 ≤ t * t → ∃ l : Ens 3, Splits gainRS l ∧ bound l ≤ t) ∧
    (t * t ≤ 2 → ∃ E : Matrix 3, Valid E ∧ t ≤ gainRS E) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ : ∃ k : Rat, k * (4 * t) = 1 := ⟨1 / (4 * t), Rat.div_mul_cancel (by grind)⟩
    refine ⟨cert k t, cert_splits k t hk, ?_⟩
    have b := cert_bound k t hk t0
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_pos (show 0 < bound (cert k t) - t by grind) t0
    grind
  · intro h
    exact (root_two_cut t).mpr (.inr h)

/-- The two certified bounds never meet: no rational certificate has a bound
reached by a rational effect, since that effect would be a maximum. -/
theorem root_two_never_meet :
    ¬ ∃ (l : Ens 3) (E : Matrix 3), Splits gainRS l ∧ Valid E ∧ bound l ≤ gainRS E := by
  rintro ⟨l, E, h, hE, le⟩
  refine root_two_no_maximum ⟨E, hE, fun E' hE' => ?_⟩
  rw [h E']
  exact Rat.le_trans (certificate_upper l E' hE') le

/-! Una coppia che non commuta con decomposizione spettrale razionale. -/

/-- `e₀ − e₁`. -/
def minus : Col 3 := comb2 1 (-1) (basis 0) (basis 1)

/-- `|e₀−e₁⟩⟨e₀−e₁| + |e₀⟩⟨e₀| + |e₂⟩⟨e₂|`: full rank, trace 4. -/
def tau : Ens 3 := [(1, minus), (1, basis 0), (1, basis 2)]

/-- The spectral list of `rho − tau`: eigenvalue `2` on `e₀ + e₁` and `−2`
on `e₀ − e₁`. -/
def axes : Ens 3 := [(1, plus), (-1, minus)]

/-- Dimension three, `rho` against `tau`: two states of full rank that do
not commute, whose difference has the rational orthogonal eigenvectors
`e₀ ± e₁`. The cut is `t ≤ 2`, and the maximum is reached by a rational
projector. -/
theorem rational_point :
    Orth axes ∧ Splits (fun E => resp rho E - resp tau E) axes ∧ bound axes = 2 ∧
    (∀ t : Rat, (∃ E : Matrix 3, Valid E ∧ t ≤ resp rho E - resp tau E) ↔ t ≤ 2) ∧
    ∃ E : Matrix 3, Valid E ∧ resp rho E - resp tau E = 2 ∧
      ∀ E' : Matrix 3, Valid E' → resp rho E' - resp tau E' ≤ 2 := by
  have o : Orth axes := by
    constructor
    · intro p hp
      simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide +kernel
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel
  have h : Splits (fun E => resp rho E - resp tau E) axes := by
    intro E
    simp [resp, rho, tau, axes, sum]
    grind
  have b : bound axes = 2 := by decide +kernel
  refine ⟨o, h, b, fun t => ?_, ?_⟩
  · rw [← b]
    exact spectral_cut _ axes h o t
  · obtain ⟨E, hE, e, mx⟩ := spectral_maximum _ axes h o
    rw [b] at e
    exact ⟨E, hE, e, fun E' hE' => by rw [← e]; exact mx E' hE'⟩

end Universe.SpectralCut
