/-
Due registri disgiunti, un bit di puntatore. Una copia locale perfetta
richiede che si possa leggere il bit da quel solo registro, per entrambi
gli ingressi. Il sistema ridotto da solo non determina questa proprietà.
-/
import Universe.Observer

namespace Universe.Objectivity

open Universe.Composition Universe.Dynamics Universe.Epistemology Universe.Observer
open Universe.Quotient Universe.Ring

inductive Encoding where
  | copies
  | parity

/-- (1+i)/2 ha peso 1/2 e non richiede un'estensione di ℚ(i). -/
def halfAmp := single (⟨1/2, 1/2⟩ : Gauss) Mono.one

def code : Encoding → Bool → Quad
  | .copies, false => ⟨single 1 Mono.one, [], [], []⟩
  | .copies, true => ⟨[], [], [], single 1 Mono.one⟩
  | .parity, false => ⟨halfAmp, [], [], halfAmp⟩
  | .parity, true => ⟨[], halfAmp, halfAmp, []⟩

def encode (e : Encoding) (ψ : Pair) : Oct :=
  let u := code e false
  let v := code e true
  ⟨pmul ψ.a0 u.a0, pmul ψ.a0 u.a1, pmul ψ.a0 u.a2, pmul ψ.a0 u.a3,
   pmul ψ.a1 v.a0, pmul ψ.a1 v.a1, pmul ψ.a1 v.a2, pmul ψ.a1 v.a3⟩

private theorem halves :
    polySame (columnBorn halfAmp ++ columnBorn halfAmp) (single 1 Mono.one) := by
  intro t
  simp only [halfAmp, columnBorn, conjP_single, pmul_single_single, mono_one_mul,
    coeffOf_append, coeff_single_eq, coeffOf_nil]
  split <;> decide +kernel

theorem normalized (e : Encoding) (b : Bool) :
    polySame (quadNorm (code e b)) (single 1 Mono.one) := by
  cases e <;> cases b <;>
    simp only [quadNorm, code, columnBorn_nil, List.nil_append, List.append_nil]
  · rw [columnBorn, Universe.Qubit.conjP_real, pmul_one]; exact polySame_refl _
  · rw [columnBorn, Universe.Qubit.conjP_real, pmul_one]; exact polySame_refl _
  · exact halves
  · exact halves

private theorem split_mass (x : Poly) :
    polySame (columnBorn (pmul x halfAmp) ++ columnBorn (pmul x halfAmp))
      (columnBorn x) := by
  have h := columnBorn_pmul x halfAmp
  apply (polySame_append h h).trans
  rw [← pmul_append_left]
  simpa only [one_pmul] using polySame_pmul_left halves (columnBorn x)

/-- Entrambe le codifiche danno lo stesso stato ridotto per ogni coppia di ampiezze. -/
theorem system (e : Encoding) (ψ : Pair) :
    matSame (reduceSystem (encode e ψ)) ⟨columnBorn ψ.a0, [], [], columnBorn ψ.a1⟩ := by
  cases e <;> simp only [encode, code, reduceSystem, pmul_nil, pmul_one,
    show conjP [] = [] by rfl, pmul_nil_left, columnBorn_nil,
    List.nil_append, List.append_nil]
  · exact matSame_refl _
  · exact ⟨split_mass _, polySame_refl _, polySame_refl _, split_mass _⟩

def fragment (right : Bool) (v : Quad) : Mat :=
  if right then reduceRight v else reduceLeft v

def cell (v : Quad) (x y : Bool) : Poly :=
  if x then (if y then v.a3 else v.a2) else (if y then v.a1 else v.a0)

/-- I due osservatori leggono lo stesso bit senza scambiarsi dati. -/
theorem copies_agree (b x y : Bool) (h : cell (code .copies b) x y ≠ []) :
    x = b ∧ y = b := by
  cases b <;> cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl h

/-- Lettura congiunta esatta dei due esiti nella base del puntatore. -/
theorem joint_parity (b x y : Bool) (h : cell (code .parity b) x y ≠ []) :
    xor x y = b := by
  cases b <;> cases x <;> cases y <;> first | rfl | exact absurd rfl h

/-- Sul singolo registro coincidono anche le entrate fuori diagonale. -/
theorem same_fragment (right : Bool) :
    fragment right (code .parity false) = fragment right (code .parity true) := by
  cases right <;> rfl

theorem no_local_decoder (right : Bool) :
    ¬ ∃ decode : Mat → Bool, ∀ b, decode (fragment right (code .parity b)) = b := by
  rintro ⟨decode, h⟩
  have eq := congrArg decode (same_fragment right)
  rw [h, h] at eq
  contradiction

end Universe.Objectivity
