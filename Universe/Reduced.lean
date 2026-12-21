/-
Invarianza della matrice ridotta, incluse le coerenze. Una porta locale
soddisfa U†U = I modulo (gC, gN). Non occorre normalizzare lo stato.
-/
import Universe.Qubits
import Universe.Symmetry

namespace Universe.Reduced

open Universe.Composition Universe.Dynamics Universe.Epistemology Universe.Qubit
open Universe.Qubits Universe.Quotient Universe.Symmetry

private def Rel (x y : Poly) := inIdeal (psub x y)

private theorem add {a b c d : Poly} (h : Rel a c) (k : Rel b d) :
    Rel (a ++ b) (c ++ d) :=
  inIdeal_polySame (polySame_psub_append a b c d) (inIdeal_append h k)

private theorem shuffle {a b c d e f g h : Poly}
    (l : Rel (a ++ c) (e ++ g)) (r : Rel (b ++ d) (f ++ h)) :
    Rel ((a ++ b) ++ (c ++ d)) ((e ++ f) ++ (g ++ h)) :=
  inIdeal_polySame (polySame_psub (polySame_append4_mid a b c d)
    (polySame_append4_mid e f g h)) (add l r)

private theorem swapBra (x y : Pair) :
    polySame (pmul x.a0 (conjP y.a0) ++ pmul x.a1 (conjP y.a1)) (braket y x) :=
  polySame_append (coeff_mul_comm _ _) (coeff_mul_comm _ _)

variable (U : Mat) (hu : matRel (matMul (matDagger U) U) matOne)
include hu

/-- Il prodotto sesquilineare di due coppie arbitrarie è conservato. -/
theorem preserve_braket (x y : Pair) :
    inIdeal (psub (braket (applyMat U y) (applyMat U x)) (braket y x)) := by
  have back := apply_cancel_rel (matDagger U) U x hu
  have pull : polySame (braket (applyMat U y) (applyMat U x))
      (braket y (applyMat (matDagger U) (applyMat U x))) :=
    bra_pull U.a00 U.a01 U.a10 U.a11 y.a0 y.a1 (applyMat U x).a0 (applyMat U x).a1
  exact inIdeal_polySame (polySame_psub pull (polySame_refl _))
    (inIdeal_dot_right (conjP y.a0) (conjP y.a1) _ _ _ _ back.1 back.2)

private theorem mixCoh : {n : Nat} → (a b c d : QState n) →
    Rel (zipCoh (mixRoot U a b).lo (mixRoot U c d).lo ++
         zipCoh (mixRoot U a b).hi (mixRoot U c d).hi)
        (zipCoh a c ++ zipCoh b d)
  | _, .leaf a, .leaf b, .leaf c, .leaf d =>
    inIdeal_polySame (polySame_psub
      (swapBra (applyMat U ⟨a,b⟩) (applyMat U ⟨c,d⟩)) (swapBra ⟨a,b⟩ ⟨c,d⟩))
      (preserve_braket U hu ⟨a,b⟩ ⟨c,d⟩)
  | _, .node a b, .node c d, .node e f, .node g h =>
    shuffle (mixCoh a c e g) (mixCoh b d f h)

private theorem applyCoh (j : Nat) : {n : Nat} → (x y : QState n) →
    Rel (zipCoh (applyNat j U x) (applyNat j U y)) (zipCoh x y)
  | 0, x, y => by
    simp only [applyNat]
    exact inIdeal_of_polySame (polySame_refl _)
  | _ + 1, .node a b, .node c d =>
    match j with
    | 0 => mixCoh U hu a b c d
    | j + 1 => add (applyCoh j a c) (applyCoh j b d)

omit hu in
private theorem selfCoh : {n : Nat} → (x : QState n) → zipCoh x x = normQ x
  | _, .leaf _ => rfl
  | _, .node l r => by rw [zipCoh, normQ, selfCoh l, selfCoh r]

private theorem mixNorm {n : Nat} (a b : QState n) :
    Rel (normQ (mixRoot U a b).lo ++ normQ (mixRoot U a b).hi) (normQ a ++ normQ b) := by
  simpa only [selfCoh] using mixCoh U hu a b a b

private theorem mixReduced (k : Nat) : {n : Nat} → (x y : QState n) →
    matRel (matAdd (reduceNat k (mixRoot U x y).lo) (reduceNat k (mixRoot U x y).hi))
      (matAdd (reduceNat k x) (reduceNat k y))
  | _, .leaf _, .leaf _ => by
    simp only [mixRoot, reduceNat]
    exact matRel_of_matSame (matSame_refl _)
  | _, .node a b, .node c d =>
    match k with
    | 0 => ⟨mixNorm U hu a c, mixCoh U hu a c b d,
            mixCoh U hu b d a c, mixNorm U hu b d⟩
    | k + 1 => by
      have l := mixReduced k a c
      have r := mixReduced k b d
      exact ⟨shuffle l.1 r.1, shuffle l.2.1 r.2.1,
        shuffle l.2.2.1 r.2.2.1, shuffle l.2.2.2 r.2.2.2⟩

private theorem localNorm {n : Nat} (j : Nat) (x : QState n) :
    Rel (normQ (applyNat j U x)) (normQ x) := by
  simpa only [selfCoh] using applyCoh U hu j x x

private theorem invariant (a b : Nat) (h : a ≠ b) : {n : Nat} → (v : QState n) →
    matRel (reduceNat a (applyNat b U v)) (reduceNat a v)
  | _, .leaf _ => by
    simp only [applyNat, reduceNat]
    exact matRel_of_matSame (matSame_refl _)
  | _, .node l r =>
    match b, a with
    | 0, 0 => absurd rfl h
    | 0, i + 1 => mixReduced U hu i l r
    | j + 1, 0 => ⟨localNorm U hu j l, applyCoh U hu j l r,
                    applyCoh U hu j r l, localNorm U hu j r⟩
    | j + 1, i + 1 => by
      have hl := invariant i j (fun eq => h (congrArg Nat.succ eq)) l
      have hr := invariant i j (fun eq => h (congrArg Nat.succ eq)) r
      exact ⟨add hl.1 hr.1, add hl.2.1 hr.2.1,
        add hl.2.2.1 hr.2.2.1, add hl.2.2.2 hr.2.2.2⟩

/-- Per ogni n e ogni porta locale con U†U = I, tutte e quattro le entrate
dello stato ridotto di un altro qubit sono invarianti modulo (gC, gN). -/
theorem no_signalling_full {n : Nat} (a b : Fin n) (h : a ≠ b) (v : QState n) :
    matRel (reduceAt a (applyAt b U v)) (reduceAt a v) :=
  invariant U hu a.val b.val (Fin.val_ne_of_ne h) v

omit hu in
theorem no_signalling_evolution {n : Nat} (a b : Fin n) (h : a ≠ b) (v : QState n) :
    matRel (reduceAt a (applyAt b evolution v)) (reduceAt a v) :=
  no_signalling_full evolution evolution_unitary a b h v

end Universe.Reduced
