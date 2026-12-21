/-
Registri freschi e indipendenti. Il ramo 0 lascia ogni apparato in |0⟩.
Sul ramo 1 ogni apparato risponde con una coppia (u,v), la prima colonna
della sua porta. Le coerenze dipendono dal prodotto degli u, anche
complessi. La normalizzazione serve soltanto per la diagonale.
-/
import Universe.Interaction

namespace Universe.Records

open Universe.Composition Universe.Dynamics Universe.Epistemology Universe.Qubit
open Universe.Quotient Universe.Qubits Universe.Interaction

/-- Albero delle ampiezze del ramo 1, con un livello per apparato. -/
def branch : (rs : List Pair) → Poly → QState rs.length
  | [], β => .leaf β
  | r :: rs, β => .node (branch rs (pmul r.a0 β)) (branch rs (pmul r.a1 β))

def joint (ψ : Pair) (rs : List Pair) : QState (rs.length + 1) :=
  .node (onZero ψ.a0) (branch rs ψ.a1)

def reduced (ψ : Pair) (rs : List Pair) : Mat :=
  reduceAt ⟨0, Nat.succ_pos _⟩ (joint ψ rs)

/-- Il caso singolo coincide con l'interazione hamiltoniana già presente. -/
theorem one_record (ψ : Pair) :
    joint ψ [⟨evolution.a00, evolution.a10⟩] = ofQuad (partialState ψ) := by
  rw [partial_state_cells]
  rfl

/-- Prodotto degli overlap, con identità per la lista vuota. -/
def overlap : List Pair → Poly
  | [] => single 1 Mono.one
  | r :: rs => pmul (overlap rs) r.a0

private theorem cross (α : Poly) (rs : List Pair) (β : Poly) :
    zipCoh (onZero α) (branch rs β) = pmul α (conjP (pmul (overlap rs) β)) ∧
    zipCoh (branch rs β) (onZero α) = pmul (pmul (overlap rs) β) (conjP α) := by
  induction rs generalizing β with
  | nil => simp only [overlap, one_pmul, branch, onZero, zipCoh, and_self]
  | cons r rs ih =>
    simp only [branch, List.length_cons, onZero, zipCoh, zipCoh_zero_left,
      zipCoh_zero_right, List.append_nil, overlap, pmul_assoc]
    simpa only [pmul_assoc] using ih (pmul r.a0 β)

/-- Entrambe le coerenze per una lista arbitraria di risposte. -/
theorem coherence (ψ : Pair) (rs : List Pair) :
    polySame (reduced ψ rs).a01 (pmul (pmul ψ.a0 (conjP ψ.a1)) (conjP (overlap rs))) ∧
    polySame (reduced ψ rs).a10 (pmul (pmul ψ.a1 (conjP ψ.a0)) (overlap rs)) := by
  simp only [reduced, reduceAt, joint, reduceNat]
  have h := cross ψ.a0 rs ψ.a1
  rw [h.1, h.2, conj_pmul, pmul_assoc ψ.a0, pmul_assoc (overlap rs)]
  exact ⟨polySame_pmul_right (polySame_mul_comm _ _) _, polySame_mul_comm _ _⟩

def Normal (r : Pair) : Prop :=
  inIdeal (psub (normPair r) (single 1 Mono.one))

theorem evolution_normal : Normal ⟨evolution.a00, evolution.a10⟩ := ground_prob_sum

private theorem split (r : Pair) (h : Normal r) (β : Poly) :
    inIdeal (psub (columnBorn (pmul r.a0 β) ++ columnBorn (pmul r.a1 β)) (columnBorn β)) := by
  have step := inIdeal_polySame
    (polySame.symm (polySame_mul_psub_right (columnBorn β) (normPair r) (single 1 Mono.one)))
    (inIdeal_mul_left (columnBorn β) h)
  rw [pmul_one] at step
  exact inIdeal_polySame (polySame_psub (marginal_scale_col β r.a0 r.a1) (polySame_refl _)) step

private theorem mass (rs : List Pair) (β : Poly) (h : ∀ r ∈ rs, Normal r) :
    inIdeal (psub (normQ (branch rs β)) (columnBorn β)) := by
  induction rs generalizing β with
  | nil => exact inIdeal_of_polySame (polySame_refl _)
  | cons r rs ih =>
    have tail : ∀ p ∈ rs, Normal p := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have halves := inIdeal_polySame (polySame_psub_append _ _ _ _)
      (inIdeal_append (ih (pmul r.a0 β) tail) (ih (pmul r.a1 β) tail))
    exact inIdeal_polySame (polySame_psub_trans _ _ _)
      (inIdeal_append halves (split r (h r (List.mem_cons_self ..)) β))

theorem diagonal (ψ : Pair) (rs : List Pair) (h : ∀ r ∈ rs, Normal r) :
    (reduced ψ rs).a00 = columnBorn ψ.a0 ∧
    inIdeal (psub (reduced ψ rs).a11 (columnBorn ψ.a1)) :=
  ⟨norm_onZero ψ.a0, mass rs ψ.a1 h⟩

def power (z : Poly) : Nat → Poly
  | 0 => single 1 Mono.one
  | n + 1 => pmul (power z n) z

theorem repeated_overlap (r : Pair) (n : Nat) :
    overlap (List.replicate n r) = power r.a0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, overlap, ih, power]

/-- Risposte identiche con overlap reale c, inclusi n = 0 e c = 0. -/
theorem repeated_coherence (ψ r : Pair) (n : Nat) (real : conjP r.a0 = r.a0) :
    polySame (reduced ψ (List.replicate n r)).a01
      (pmul (pmul ψ.a0 (conjP ψ.a1)) (power r.a0 n)) := by
  have hp : conjP (power r.a0 n) = power r.a0 n := by
    induction n with
    | zero => rfl
    | succ k ih => rw [power, conj_pmul, ih, real]
  have h := (coherence ψ (List.replicate n r)).1
  rw [repeated_overlap, hp] at h
  exact h

end Universe.Records
