/-
Sonde fresche, condizionate dal valore del sistema. Sul ramo 0 restano in
|0⟩. Sul ramo 1 applichiamo U, poi U† solo dove abbiamo accesso. La lista
delle risposte conserva anche i posti ripristinati. Solo nella formula
chiusa della coerenza si possono omettere questi posti.
-/
import Universe.Records
import Universe.Symmetry

namespace Universe.PartialRecovery

open Universe.Composition Universe.Dynamics Universe.Epistemology Universe.Observer
open Universe.Quotient Universe.Qubit Universe.Symmetry

structure Probe where
  gate : Mat
  isometry : matRel (matMul (matDagger gate) gate) matOne
  access : Bool

def response (p : Probe) : Pair :=
  let written := applyMat p.gate ket0
  if p.access then applyMat (matDagger p.gate) written else written

def residual : List Probe → Poly
  | [] => single 1 Mono.one
  | p :: ps => if p.access then residual ps else pmul (residual ps) p.gate.a00

def system (ψ : Pair) (ps : List Probe) := Records.reduced ψ (ps.map response)

def offDiag (ψ : Pair) (ps : List Probe) :=
  pmul (pmul ψ.a0 (conjP ψ.a1)) (conjP (residual ps))

private def EqMod (x y : Poly) := inIdeal (psub x y)

private theorem refl (x : Poly) : EqMod x x := inIdeal_of_polySame (polySame_refl _)

private theorem trans {a b c : Poly} (h : EqMod a b) (k : EqMod b c) : EqMod a c :=
  inIdeal_polySame (polySame_psub_trans a b c) (inIdeal_append h k)

private theorem mul {a b c d : Poly} (h : EqMod a b) (k : EqMod c d) :
    EqMod (pmul a c) (pmul b d) :=
  trans (b := pmul b c)
    (inIdeal_polySame (polySame_mul_psub_left _ _ _).symm (inIdeal_mul_right c h))
    (inIdeal_polySame (polySame_mul_psub_right _ _ _).symm (inIdeal_mul_left b k))

private theorem star {a b : Poly} (h : EqMod a b) : EqMod (conjP a) (conjP b) := by
  obtain ⟨f, g, h⟩ := h
  refine ⟨conjP f, conjP g, ?_⟩
  have hc := polySame_conj (p := psub a b) (q := pmul f gC ++ pmul g gN) h
  rw [psub, conj_append, conj_pneg, conj_append, conj_pmul, conj_pmul,
    show conjP gC = gC by decide, show conjP gN = gN by decide] at hc
  exact hc

theorem accessible (p : Probe) (h : p.access = true) : pairRel (response p) ket0 := by
  simp only [response, h, ite_true]
  exact apply_cancel_rel _ _ _ p.isometry

private theorem normal (p : Probe) : Records.Normal (response p) := by
  cases h : p.access with
  | false =>
    simp only [response, h, Bool.false_eq_true, ite_false, apply_ket0]
    exact inIdeal_polySame (polySame_psub
      (polySame_append (polySame_mul_comm _ _) (polySame_mul_comm _ _))
      (polySame_refl _)) p.isometry.1
  | true =>
    have k := accessible p h
    have ha := mul k.1 (star k.1)
    have hb := mul k.2 (star k.2)
    have hn : EqMod (normPair (response p)) (normPair ket0) :=
      inIdeal_polySame (polySame_psub_append _ _ _ _) (inIdeal_append ha hb)
    exact trans hn (inIdeal_of_polySame (by
      simp only [normPair, ket0, columnBorn,
        conjP_real, pmul_one]
      exact polySame_refl _))

theorem overlap (ps : List Probe) :
    inIdeal (psub (Records.overlap (ps.map response)) (residual ps)) := by
  induction ps with
  | nil => exact refl _
  | cons p ps ih =>
    rw [List.map_cons, Records.overlap, residual]
    cases h : p.access with
    | false =>
      simp only [response, h, Bool.false_eq_true, ite_false, apply_ket0]
      exact mul ih (refl _)
    | true =>
      rw [ite_eq_left rfl]
      have k := mul ih (accessible p h).1
      simp only [ket0, pmul_one] at k
      exact k

/-- Matrice completa modulo (gC,gN), per ogni lista e maschera di accesso. -/
theorem reduced_formula (ψ : Pair) (ps : List Probe) :
    matRel (system ψ ps)
      ⟨columnBorn ψ.a0, offDiag ψ ps, conjP (offDiag ψ ps), columnBorn ψ.a1⟩ := by
  have hd := Records.diagonal ψ (ps.map response) (by
    intro r hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact normal p)
  have hc := Records.coherence ψ (ps.map response)
  refine ⟨inIdeal_of_polySame (by rw [system, hd.1]; exact polySame_refl _),
    trans (inIdeal_of_polySame hc.1) (mul (refl _) (star (overlap ps))), ?_, hd.2⟩
  change EqMod _ (conjP (offDiag ψ ps))
  rw [offDiag, conj_pmul, conj_pmul, conjP_conjP, conjP_conjP]
  exact trans (inIdeal_of_polySame hc.2)
    (mul (inIdeal_of_polySame (polySame_mul_comm _ _)) (overlap ps))

/-- Tr(ρ²) = p² + |z|² + |z|² + q². Nessuna normalizzazione di ψ richiesta. -/
theorem purity_formula (ψ : Pair) (ps : List Probe) :
    let p := columnBorn ψ.a0
    let q := columnBorn ψ.a1
    let z := columnBorn (offDiag ψ ps)
    inIdeal (psub (purity (system ψ ps)) ((pmul p p ++ z) ++ (z ++ pmul q q))) := by
  have h := reduced_formula ψ ps
  have hh := matRel_trans (matMul_left_rel h _) (matMul_right_rel _ h)
  exact inIdeal_polySame (polySame_psub_append _ _ _ _)
    (inIdeal_append hh.1 (trans hh.2.2.2 (inIdeal_of_polySame
      (polySame_append (polySame_mul_comm _ _) (polySame_refl _)))))

theorem no_access (ps : List Probe) (h : ∀ p ∈ ps, p.access = false) :
    residual ps = Records.overlap (ps.map response) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    rw [residual, List.map_cons, Records.overlap,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [hp, Bool.false_eq_true, ite_false, response, apply_ket0]

theorem full_access (ψ : Pair) (ps : List Probe) (h : ∀ p ∈ ps, p.access = true) :
    offDiag ψ ps = pmul ψ.a0 (conjP ψ.a1) := by
  have hr : residual ps = single 1 Mono.one := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [residual, ite_eq_left (h p (List.mem_cons_self ..))]
      exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  rw [offDiag, hr, conjP_real, pmul_one]

theorem perfect_left (ψ : Pair) (ps : List Probe)
    (h : ∃ p ∈ ps, p.access = false ∧ p.gate.a00 = []) : offDiag ψ ps = [] := by
  have hr : residual ps = [] := by
    induction ps with
    | nil => simp at h
    | cons p ps ih =>
      obtain ⟨q, hq, ha, hz⟩ := h
      rw [residual]
      rcases List.mem_cons.mp hq with rfl | hm
      · simp only [ha, Bool.false_eq_true, ite_false, hz, pmul_nil]
      · rw [ih ⟨q, hm, ha, hz⟩, pmul_nil_left, ite_self]
  rw [offDiag, hr, show conjP [] = [] by rfl, pmul_nil]

end Universe.PartialRecovery
