/-
Il controllo è il sistema. Si agisce su un solo registro, a scelta.
La correzione di segno richiede che la convenzione di scrittura sia nota.
-/
import Universe.Objectivity

namespace Universe.RecordReversal

open Universe.Composition Universe.Dynamics Universe.Epistemology Universe.Observer
open Universe.Objectivity Universe.Quotient Universe.Qubit

def undo (right : Bool) (v : Oct) := if right then cnot02 v else cnot01 v

/-- Sul ramo 1, cambia segno a sinistra su 1 o a destra su 0. -/
def correct (right : Bool) (v : Oct) : Oct :=
  if right then { v with a4 := pneg v.a4, a6 := pneg v.a6 }
  else { v with a6 := pneg v.a6, a7 := pneg v.a7 }

def signed (ψ : Pair) : Oct := correct false (encode .parity ψ)

theorem copies (ψ : Pair) (r : Bool) :
    matSame (reduceSystem (undo r (encode .copies ψ)))
      ⟨columnBorn ψ.a0, [], [], columnBorn ψ.a1⟩ := by
  cases r <;>
    simp only [undo, cnot01, cnot02, Bool.false_eq_true, ite_false, ite_true, encode,
      code, pmul_nil, pmul_one, reduceSystem, columnBorn_nil, show conjP [] = [] by rfl,
      pmul_nil_left, List.nil_append, List.append_nil] <;> exact matSame_refl _

private theorem duplicate (x y : Poly) :
    let z := pmul (pmul x halfAmp) (conjP (pmul y halfAmp))
    polySame (z ++ z) (pmul x (conjP y)) := by
  have hh := normalized .parity false
  simp only [quadNorm, code, columnBorn_nil, List.append_nil] at hh
  have h := coherence_scale x y halfAmp
  apply (polySame_append h h).trans
  rw [← pmul_append_left]
  simpa only [one_pmul] using polySame_pmul_left hh (pmul x (conjP y))

theorem parity (ψ : Pair) (r : Bool) :
    matSame (reduceSystem (undo r (encode .parity ψ))) (outer ψ) := by
  cases r <;>
    simp only [undo, cnot01, cnot02, Bool.false_eq_true, ite_false, ite_true, encode,
      code, pmul_nil, reduceSystem, columnBorn_nil, show conjP [] = [] by rfl,
      List.append_nil] <;>
    exact ⟨duplicate _ _, duplicate _ _, duplicate _ _, duplicate _ _⟩

private theorem neg_weight (x : Poly) : columnBorn (pneg x) = columnBorn x := by
  rw [columnBorn, conj_pneg, pmul_pneg_pneg, columnBorn]

def weights (v : Oct) : List Poly :=
  [v.a0,v.a1,v.a2,v.a3,v.a4,v.a5,v.a6,v.a7].map columnBorn

theorem same_weights (ψ : Pair) :
    weights (signed ψ) = weights (encode .parity ψ) := by
  simp only [signed, correct, Bool.false_eq_true, ite_false, weights,
    List.map_cons, neg_weight]

theorem same_input_reduction (ψ : Pair) :
    reduceSystem (signed ψ) = reduceSystem (encode .parity ψ) := by
  simp only [signed, correct, Bool.false_eq_true, ite_false, encode, code,
    reduceSystem, pmul_nil, pmul_nil_left, show conjP [] = [] by rfl, neg_weight, show pneg [] = [] by rfl]

private theorem cancel (x : Poly) : polySame (pneg x ++ x) [] := by
  intro t
  rw [coeffOf_append, coeff_pneg, Universe.Ring.Gauss.neg_add_cancel, coeffOf_nil]

theorem signed_loss (ψ : Pair) (r : Bool) :
    matSame (reduceSystem (undo r (signed ψ)))
      ⟨columnBorn ψ.a0, [], [], columnBorn ψ.a1⟩ := by
  cases r <;>
    simp only [signed, correct, Bool.false_eq_true, ite_false, ite_true, undo,
      cnot01, cnot02, encode, code, pmul_nil, reduceSystem, columnBorn_nil,
      show conjP [] = [] by rfl, show pneg [] = [] by rfl,
      List.append_nil, neg_weight, conj_pneg, pmul_pneg_right, ← pneg_pmul]
  · exact ⟨duplicate _ _, cancel _, cancel _, duplicate _ _⟩
  · exact ⟨duplicate _ _, polySame_add_neg _, polySame_add_neg _, duplicate _ _⟩

/-- Anche invertire entrambi i bit lascia i rami su supporti disgiunti. -/
theorem signed_both (ψ : Pair) :
    matSame (reduceSystem (cnot02 (cnot01 (signed ψ))))
      ⟨columnBorn ψ.a0, [], [], columnBorn ψ.a1⟩ := by
  simp only [signed, correct, Bool.false_eq_true, ite_false, cnot01, cnot02,
    encode, code, pmul_nil, reduceSystem, columnBorn_nil, show conjP [] = [] by rfl,
    show pneg [] = [] by rfl, pmul_nil_left, List.nil_append, List.append_nil, neg_weight]
  exact ⟨duplicate _ _, polySame_refl _, polySame_refl _, duplicate _ _⟩

theorem corrected (ψ : Pair) (r : Bool) :
    matSame (reduceSystem (undo r (correct r (signed ψ)))) (outer ψ) := by
  have eq : correct r (signed ψ) = encode .parity ψ := by
    cases r <;> simp only [signed, correct, Bool.false_eq_true, ite_false, ite_true,
      encode, code, pmul_nil, show pneg [] = [] by rfl, pneg_pneg]
  rw [eq]
  exact parity ψ r

end Universe.RecordReversal
