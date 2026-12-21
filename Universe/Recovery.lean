/- Confini delle stime finite e circuiti di ripristino. -/
import Universe.Angle
import Universe.Interaction

namespace Universe.Recovery

open Universe.Angle Universe.Composition Universe.Dynamics Universe.Ring
open Universe.Interaction Universe.Observer

/-- La condizione di remainder_small vale a N = 1 e φ = 3/4.
Il rapporto fra le due somme successive è 11/16, maggiore di 1/2.
La stima sui singoli termini di una stessa coda rimane valida. -/
theorem remainder_counterexample :
    (2 : Rat) * ((3 : Rat) / 4).abs ≤ ((1 + 2 : Nat) : Rat) / 2 ∧
    remainder 1 (3 / 4) = (9 : Rat) / 8 ∧
    remainder 2 (3 / 4) = (99 : Rat) / 128 ∧
    remainder 2 (3 / 4) > remainder 1 (3 / 4) / 2 := by
  decide_cbv

/-- Ripristino globale con accesso all'amico e alla copia di Wigner.
Le due porte vengono invertite in ordine inverso, per ogni stato di tre qubit. -/
theorem restore_all_records (v : Oct) :
    cnot01 (cnot12 (cnot12 (cnot01 v))) = v := by
  rw [cnot12_involutive]
  rfl

/-- Porta con fase sul controllo. È la forma a destra di cnot_point
prima della specializzazione dei coefficienti. -/
def phasedCNOT (v : Quad) : Quad :=
  phaseControl (-Gauss.i) (applyCNOT v)

/-- Ripetere la porta introduce il segno meno nel solo settore di controllo 1. -/
theorem phased_twice (v : Quad) :
    phasedCNOT (phasedCNOT v) = phaseControl (-1) v := by
  have h : (-Gauss.i) * (-Gauss.i) = (-1 : Gauss) := by
    ext <;> simp [Gauss.i] <;> grind
  simp only [phasedCNOT, phaseControl, applyCNOT, ← scale_mul_gauss, h]

/-- Compensare la fase relativa con +i restituisce la CNOT ordinaria. -/
theorem compensate_control (v : Quad) :
    phaseControl Gauss.i (phasedCNOT v) = applyCNOT v := by
  simp only [phasedCNOT, phaseControl, applyCNOT, ← scale_mul_gauss,
    i_mul_minus_i, scale_one]

/-- Dall'identità precedente segue un circuito di ripristino esplicito. -/
theorem restore_phased (v : Quad) :
    applyCNOT (phaseControl Gauss.i (phasedCNOT v)) = v := by
  rw [compensate_control, cnot_involutive]

end Universe.Recovery
