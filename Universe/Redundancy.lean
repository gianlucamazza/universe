/-
Accesso parziale ai registri perfetti. Una maschera specifica quali
CNOT del fan-out vengono invertiti. La conclusione riguarda questo
circuito di recupero, senza ottimizzazione su tutti i canali possibili.
-/
import Universe.Observer

namespace Universe.Redundancy

open Universe.Composition Universe.Dynamics Universe.Epistemology Universe.Qubit
open Universe.Quotient Universe.Qubits Universe.Observer

/-- Sul ramo 1 del sistema, si scambiano solo i figli dei livelli accessibili. -/
def flips : (mask : List Bool) → QState mask.length → QState mask.length
  | [], v => v
  | true :: ms, .node l r => .node (flips ms r) (flips ms l)
  | false :: ms, .node l r => .node (flips ms l) (flips ms r)

def undo (mask : List Bool) : QState (mask.length + 1) → QState (mask.length + 1)
  | .node l r => .node l (flips mask r)

def remaining (ψ : Pair) (mask : List Bool) : Mat :=
  reduceAt ⟨0, Nat.succ_pos _⟩ (undo mask (fanout ψ))

private theorem zero (ms : List Bool) : flips ms zeroQ = zeroQ := by
  induction ms with
  | nil => rfl
  | cons b ms ih => cases b <;> simp only [List.length_cons, zeroQ, flips, ih]

theorem reversible (ms : List Bool) (v : QState ms.length) :
    flips ms (flips ms v) = v := by
  induction ms with
  | nil => rfl
  | cons b ms ih =>
    cases v with
    | node l r => cases b <;> simp only [flips, ih]

private theorem all (β : Poly) (ms : List Bool) (h : false ∉ ms) :
    flips ms (onOne β) = onZero β := by
  induction ms with
  | nil => rfl
  | cons b ms ih =>
    cases b with
    | false => exact absurd (List.mem_cons_self ..) h
    | true =>
      simp only [List.length_cons, onOne, onZero, flips, zero]
      exact congrArg (fun v => QState.node v zeroQ) (ih (fun t => h (List.mem_cons_of_mem _ t)))

/-- Si ripristina lo stato con tutti gli apparati in |0⟩, anche con lista vuota. -/
theorem full_access (ψ : Pair) (ms : List Bool) (h : false ∉ ms) :
    undo ms (fanout ψ) = embedAt ψ ⟨0, Nat.succ_pos _⟩ ket0Q := by
  rw [fanout_ghz]
  simp only [ghz, undo, all ψ.a1 ms h, embedAt, scale_onZero]

private theorem mass (β : Poly) (ms : List Bool) :
    normQ (flips ms (onOne β)) = columnBorn β := by
  induction ms with
  | nil => rfl
  | cons b ms ih =>
    cases b <;> simp only [List.length_cons, onOne, flips, normQ, zero, norm_zero,
      List.append_nil, List.nil_append, ih]

private theorem lost (α β : Poly) (ms : List Bool) (h : false ∈ ms) :
    zipCoh (onZero α) (flips ms (onOne β)) = [] ∧
    zipCoh (flips ms (onOne β)) (onZero α) = [] := by
  induction ms with
  | nil => contradiction
  | cons b ms ih =>
    cases b with
    | false =>
      simp only [List.length_cons, onZero, onOne, flips, zero, zipCoh,
        zipCoh_zero_left, zipCoh_zero_right, List.append_nil, and_self]
    | true =>
      simp only [List.length_cons, onZero, onOne, flips, zero, zipCoh,
        zipCoh_zero_left, List.append_nil]
      exact ih (by simpa using h)

/-- Basta una sola copia perfetta residua per azzerare le coerenze. -/
theorem one_missing (ψ : Pair) (ms : List Bool) (h : false ∈ ms) :
    remaining ψ ms = ⟨columnBorn ψ.a0, [], [], columnBorn ψ.a1⟩ := by
  unfold remaining
  rw [fanout_ghz]
  simp only [ghz, undo, reduceAt, reduceNat]
  have gap := lost ψ.a0 ψ.a1 ms h
  exact Mat.ext (norm_onZero ψ.a0) gap.1 gap.2 (mass ψ.a1 ms)

/-- Sulla sfera delle ampiezze, l'entropia lineare è 2|α|²|β|²
per qualsiasi insieme non vuoto di copie residue. -/
theorem linear_entropy (ms : List Bool) (h : false ∈ ms) :
    inIdeal3 (psub (single 1 Mono.one)
      (purity (remaining genericPair ms) ++
        (pmul (columnBorn genericPair.a0) (columnBorn genericPair.a1) ++
          pmul (columnBorn genericPair.a0) (columnBorn genericPair.a1)))) := by
  rw [one_missing genericPair ms h]
  exact inIdeal3_polySame
    (polySame_psub (polySame_refl _)
      (polySame_append (polySame.symm (purity_matSame (decohered_diag genericPair)))
        (polySame_refl _))) purity_sphere

end Universe.Redundancy
