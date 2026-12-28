/-
Tabella dei punti razionali.

Ogni voce è il membro sinistro del teorema che la dimostra.
Un `example` la lega al valore dimostrato: il numero stampato e il
numero dimostrato sono lo stesso termine. `lake exe points` stampa
`chiave re im`.
-/
import Universe.Angle
import Universe.Epistemology
import Universe.Interaction
import Universe.Symmetry
import Universe.ResearchPoints
import Universe.BatchPoints

namespace Universe.Points

open Universe.Ring
open Universe.Epistemology
open Universe.Qubit
open Universe.Composition
open Universe.Dynamics
open Universe.Evaluation
open Universe.Observer
open Universe.Interaction
open Universe.Symmetry
open Universe.Angle

/-- P(0) nel punto. `Universe.Epistemology.point_prob0`. -/
def p0 : Gauss :=
  evalAt pointC pointS 1 0 0 (columnBorn (specPoly keepX evolution.a00))

example : p0 = ⟨(9 : Rat) / 25, 0⟩ := point_prob0

/-- P(1) nel punto. `Universe.Epistemology.point_prob1`. -/
def p1 : Gauss :=
  evalAt pointC pointS 1 0 0 (columnBorn (specPoly keepX evolution.a10))

example : p1 = ⟨(16 : Rat) / 25, 0⟩ := point_prob1

/-- `U₀₀` nel punto. `Universe.Symmetry.point_u_row0`. -/
def u00 : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS evolution.a00

example : u00 = basisReal := point_u_row0.1

/-- `U₀₁` nel punto. `Universe.Symmetry.point_u_row0`. -/
def u01 : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS evolution.a01

example : u01 = basisImag := point_u_row0.2

/-- `U₁₀` nel punto. `Universe.Symmetry.point_u_row1`. -/
def u10 : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS evolution.a10

example : u10 = basisImag := point_u_row1.1

/-- `U₁₁` nel punto. `Universe.Symmetry.point_u_row1`. -/
def u11 : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS evolution.a11

example : u11 = basisReal := point_u_row1.2

/-- Cella `|00⟩` di Bell. `Universe.Observer.point_bell`. -/
def bell00 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (applyCNOT (tensorPair (applyMat evolution ket0) ket0)).a0)

example : bell00 = pointAlpha := point_bell.1

/-- Cella `|01⟩` di Bell. `Universe.Observer.point_bell`. -/
def bell01 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (applyCNOT (tensorPair (applyMat evolution ket0) ket0)).a1)

example : bell01 = 0 := point_bell.2.1

/-- Cella `|10⟩` di Bell. `Universe.Observer.point_bell`. -/
def bell10 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (applyCNOT (tensorPair (applyMat evolution ket0) ket0)).a2)

example : bell10 = 0 := point_bell.2.2.1

/-- Cella `|11⟩` di Bell. `Universe.Observer.point_bell`. -/
def bell11 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (applyCNOT (tensorPair (applyMat evolution ket0) ket0)).a3)

example : bell11 = pointBeta := point_bell.2.2.2

/-- Determinante di Bell. `Universe.Observer.point_entangled`. -/
def bellDet : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (quadDet (applyCNOT (tensorPair (applyMat evolution ket0) ket0))))

example : bellDet = ⟨0, -((12 : Rat) / 25)⟩ := point_entangled

/-- Purezza dopo `CNOT`. `Universe.Observer.point_purity`. -/
def purityAt : Gauss :=
  evalAt pointC pointS 1 0 0
    (purity (reduceLeft (applyCNOT (tensorPair (applyMat evolution ket0) ket0))))

example : purityAt = ⟨(337 : Rat) / 625, 0⟩ := point_purity.1

/-- Coerenza, amico disfatto. `Universe.Observer.point_undone`. -/
def undoneCoh : Gauss :=
  evalAt pointC pointS 1 0 0
    (reduceSystem (cnot01 (cnot01
      (tensorLeft (tensorPair (applyMat evolution ket0) ket0) ket0)))).a01

example : undoneCoh = ⟨0, (12 : Rat) / 25⟩ := point_undone.1

/-- Purezza, amico disfatto. `Universe.Observer.point_undone`. -/
def undonePur : Gauss :=
  evalAt pointC pointS 1 0 0
    (purity (reduceSystem (cnot01 (cnot01
      (tensorLeft (tensorPair (applyMat evolution ket0) ket0) ket0)))))

example : undonePur = ⟨1, 0⟩ := point_undone.2

/-- Coerenza dopo la copia. `Universe.Observer.point_copied`. -/
def copiedCoh : Gauss :=
  evalAt pointC pointS 1 0 0
    (reduceSystem (cnot01 (cnot12 (cnot01
      (tensorLeft (tensorPair (applyMat evolution ket0) ket0) ket0))))).a01

example : copiedCoh = 0 := point_copied.1

/-- Purezza dopo la copia. `Universe.Observer.point_copied`. -/
def copiedPur : Gauss :=
  evalAt pointC pointS 1 0 0
    (purity (reduceSystem (cnot01 (cnot12 (cnot01
      (tensorLeft (tensorPair (applyMat evolution ket0) ket0) ket0))))))

example : copiedPur = ⟨(337 : Rat) / 625, 0⟩ := point_copied.2.1

/-- Peso `0` di Wigner dopo la copia. `Universe.Observer.point_copied`. -/
def copiedW0 : Gauss :=
  evalAt pointC pointS 1 0 0
    (marginalWigner (cnot01 (cnot12 (cnot01
      (tensorLeft (tensorPair (applyMat evolution ket0) ket0) ket0))))).a0

example : copiedW0 = ⟨(9 : Rat) / 25, 0⟩ := point_copied.2.2.1

/-- Peso `1` di Wigner dopo la copia. `Universe.Observer.point_copied`. -/
def copiedW1 : Gauss :=
  evalAt pointC pointS 1 0 0
    (marginalWigner (cnot01 (cnot12 (cnot01
      (tensorLeft (tensorPair (applyMat evolution ket0) ket0) ket0))))).a1

example : copiedW1 = ⟨(16 : Rat) / 25, 0⟩ := point_copied.2.2.2

/-- Coerenza, coupling `(1, 0)`. `Universe.Interaction.point_partial_idle`. -/
def idleCoh : Gauss :=
  evalAt 1 0 1 0 0 (reduceLeft (partialState probePair)).a01

example : idleCoh = ⟨0, (12 : Rat) / 25⟩ := point_partial_idle.1

/-- Purezza, coupling `(1, 0)`. `Universe.Interaction.point_partial_idle`. -/
def idlePur : Gauss :=
  evalAt 1 0 1 0 0 (purity (reduceLeft (partialState probePair)))

example : idlePur = ⟨1, 0⟩ := point_partial_idle.2

/-- Coerenza, coupling `(3/5, 4/5)`. `Universe.Interaction.point_partial_mid`. -/
def midCoh : Gauss :=
  evalAt pointC pointS 1 0 0 (reduceLeft (partialState probePair)).a01

example : midCoh = ⟨0, (36 : Rat) / 125⟩ := point_partial_mid.1

/-- Purezza, coupling `(3/5, 4/5)`. `Universe.Interaction.point_partial_mid`. -/
def midPur : Gauss :=
  evalAt pointC pointS 1 0 0 (purity (reduceLeft (partialState probePair)))

example : midPur = ⟨(11017 : Rat) / 15625, 0⟩ := point_partial_mid.2

/-- Coerenza, coupling `(0, 1)`. `Universe.Interaction.point_partial_flip`. -/
def flipCoh : Gauss :=
  evalAt 0 1 1 0 0 (reduceLeft (partialState probePair)).a01

example : flipCoh = 0 := point_partial_flip.1

/-- Purezza, coupling `(0, 1)`. `Universe.Interaction.point_partial_flip`. -/
def flipPur : Gauss :=
  evalAt 0 1 1 0 0 (purity (reduceLeft (partialState probePair)))

example : flipPur = ⟨(337 : Rat) / 625, 0⟩ := point_partial_flip.2

/-- Lüders, lettura `0`, ampiezza `|0⟩`. `Universe.Interaction.point_luders`. -/
def luders00 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX
      (condition 0 (applyCNOT (tensorPair (applyMat evolution ket0) ket0))).a0)

example : luders00 = pointAlpha := point_luders.1

/-- Lüders, lettura `0`, ampiezza `|1⟩`. `Universe.Interaction.point_luders`. -/
def luders01 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX
      (condition 0 (applyCNOT (tensorPair (applyMat evolution ket0) ket0))).a1)

example : luders01 = 0 := point_luders.2.1

/-- Lüders, lettura `1`, ampiezza `|0⟩`. `Universe.Interaction.point_luders`. -/
def luders10 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX
      (condition 1 (applyCNOT (tensorPair (applyMat evolution ket0) ket0))).a0)

example : luders10 = 0 := point_luders.2.2.1

/-- Lüders, lettura `1`, ampiezza `|1⟩`. `Universe.Interaction.point_luders`. -/
def luders11 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX
      (condition 1 (applyCNOT (tensorPair (applyMat evolution ket0) ket0))).a1)

example : luders11 = pointBeta := point_luders.2.2.2.1

/-- Norma della lettura `0`. `Universe.Interaction.point_luders`. -/
def ludersN0 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX
      (normPair (condition 0 (applyCNOT (tensorPair (applyMat evolution ket0) ket0)))))

example : ludersN0 = ⟨(9 : Rat) / 25, 0⟩ := point_luders.2.2.2.2.1

/-- Norma della lettura `1`. `Universe.Interaction.point_luders`. -/
def ludersN1 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX
      (normPair
        (condition 1 (applyCNOT (tensorPair (applyMat evolution ket0) ket0)))))

example : ludersN1 = ⟨(16 : Rat) / 25, 0⟩ := point_luders.2.2.2.2.2

/-- Seconda lettura `0`, esito `0`. `Universe.Interaction.point_repeatable`. -/
def repeat00 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (marginalRight (reread 0 (applyMat evolution ket0))).a0)

example : repeat00 = ⟨(9 : Rat) / 25, 0⟩ := point_repeatable.1

/-- Seconda lettura `0`, esito `1`. `Universe.Interaction.point_repeatable`. -/
def repeat01 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (marginalRight (reread 0 (applyMat evolution ket0))).a1)

example : repeat01 = 0 := point_repeatable.2.1

/-- Seconda lettura `1`, esito `0`. `Universe.Interaction.point_repeatable`. -/
def repeat10 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (marginalRight (reread 1 (applyMat evolution ket0))).a0)

example : repeat10 = 0 := point_repeatable.2.2.1

/-- Seconda lettura `1`, esito `1`. `Universe.Interaction.point_repeatable`. -/
def repeat11 : Gauss :=
  evalAt pointC pointS 1 0 0
    (specPoly keepX (marginalRight (reread 1 (applyMat evolution ket0))).a1)

example : repeat11 = ⟨(16 : Rat) / 25, 0⟩ := point_repeatable.2.2.2

/-- `V(U|0⟩)`, ampiezza `|0⟩`. `Universe.Symmetry.point_conj_evolution`. -/
def v0 : Gauss :=
  evalAt pointC pointS 1 0 0 (applyMat pointBasis (applyMat evolution ket0)).a0

example : v0 = ⟨-(7 : Rat) / 25, 0⟩ := point_conj_evolution.1

/-- `V(U|0⟩)`, ampiezza `|1⟩`. `Universe.Symmetry.point_conj_evolution`. -/
def v1 : Gauss :=
  evalAt pointC pointS 1 0 0 (applyMat pointBasis (applyMat evolution ket0)).a1

example : v1 = ⟨0, -(24 : Rat) / 25⟩ := point_conj_evolution.2.1

/-- `(V U V†)(V|0⟩)`, ampiezza `|0⟩`. `Universe.Symmetry.point_conj_evolution`. -/
def vConj0 : Gauss :=
  evalAt pointC pointS 1 0 0
    (applyMat (matMul (matMul pointBasis evolution) (matDagger pointBasis))
      (applyMat pointBasis ket0)).a0

example : vConj0 = ⟨-(7 : Rat) / 25, 0⟩ := point_conj_evolution.2.2.1

/-- `(V U V†)(V|0⟩)`, ampiezza `|1⟩`. `Universe.Symmetry.point_conj_evolution`. -/
def vConj1 : Gauss :=
  evalAt pointC pointS 1 0 0
    (applyMat (matMul (matMul pointBasis evolution) (matDagger pointBasis))
      (applyMat pointBasis ket0)).a1

example : vConj1 = ⟨0, -(24 : Rat) / 25⟩ := point_conj_evolution.2.2.2

/-- Peso di `V|0⟩` sulla base `V|0⟩`. `Universe.Symmetry.point_conj_born`. -/
def vW0 : Gauss :=
  evalAt pointC pointS 1 0 0
    (columnBorn (braket (matColumn pointBasis 0) (applyMat pointBasis ket0)))

example : vW0 = 1 := point_conj_born.1

/-- Peso di `V|0⟩` sulla base `V|1⟩`. `Universe.Symmetry.point_conj_born`. -/
def vW1 : Gauss :=
  evalAt pointC pointS 1 0 0
    (columnBorn (braket (matColumn pointBasis 1) (applyMat pointBasis ket0)))

example : vW1 = 0 := point_conj_born.2

/-- Angolo composto, coseno. `Universe.Symmetry.point_compose`. -/
def composeC : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS angleC

example : composeC = ⟨-(7 : Rat) / 25, 0⟩ := point_compose.1

/-- Angolo composto, seno. `Universe.Symmetry.point_compose`. -/
def composeS : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS angleS

example : composeS = ⟨(24 : Rat) / 25, 0⟩ := point_compose.2.1

/-- `U U₂|0⟩`, ampiezza `|0⟩`. `Universe.Symmetry.point_compose`. -/
def compose0 : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS
    (applyMat (matMul evolution evolution2) ket0).a0

example : compose0 = ⟨-(7 : Rat) / 25, 0⟩ := point_compose.2.2.1

/-- `U U₂|0⟩`, ampiezza `|1⟩`. `Universe.Symmetry.point_compose`. -/
def compose1 : Gauss :=
  evalAt2 pointC pointS 1 0 0 pointC pointS
    (applyMat (matMul evolution evolution2) ket0).a1

example : compose1 = ⟨0, -(24 : Rat) / 25⟩ := point_compose.2.2.2

/-- `a` sui due assi. `Universe.Symmetry.point_axes`. -/
def axesAmp : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1 axesA

example : axesAmp = ⟨(9 : Rat) / 25, 0⟩ := point_axes.1

/-- `bₓ` sui due assi. `Universe.Symmetry.point_axes`. -/
def axesBx : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1 axesB.x

example : axesBx = ⟨(12 : Rat) / 25, 0⟩ := point_axes.2.1

/-- `bᵧ` sui due assi. `Universe.Symmetry.point_axes`. -/
def axesBy : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1 axesB.y

example : axesBy = ⟨-(16 : Rat) / 25, 0⟩ := point_axes.2.2.1

/-- `b_z` sui due assi. `Universe.Symmetry.point_axes`. -/
def axesBz : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1 axesB.z

example : axesBz = ⟨(12 : Rat) / 25, 0⟩ := point_axes.2.2.2.1

/-- `Uₙ Uₘ|0⟩`, ampiezza `|0⟩`. `Universe.Symmetry.point_axes`. -/
def axesNm0 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (applyMat (matMul evolution evolutionM) ket0).a0

example : axesNm0 = ⟨(9 : Rat) / 25, -(12 : Rat) / 25⟩ := point_axes.2.2.2.2.1

/-- `Uₙ Uₘ|0⟩`, ampiezza `|1⟩`. `Universe.Symmetry.point_axes`. -/
def axesNm1 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (applyMat (matMul evolution evolutionM) ket0).a1

example : axesNm1 = ⟨-(16 : Rat) / 25, -(12 : Rat) / 25⟩ := point_axes.2.2.2.2.2

/-- `Uₘ Uₙ|0⟩`, ampiezza `|0⟩`. `Universe.Symmetry.rotations_noncommute`. -/
def axesMn0 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (applyMat (matMul evolutionM evolution) ket0).a0

example : axesMn0 = ⟨(9 : Rat) / 25, -(12 : Rat) / 25⟩ := rotations_noncommute.1

/-- `Uₘ Uₙ|0⟩`, ampiezza `|1⟩`. `Universe.Symmetry.rotations_noncommute`. -/
def axesMn1 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (applyMat (matMul evolutionM evolution) ket0).a1

example : axesMn1 = ⟨(16 : Rat) / 25, -(12 : Rat) / 25⟩ := rotations_noncommute.2.1

/-- Peso `0` di `Uₙ Uₘ|0⟩`. `Universe.Symmetry.rotations_noncommute`. -/
def axesNmP0 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (columnBorn (applyMat (matMul evolution evolutionM) ket0).a0)

example : axesNmP0 = ⟨(9 : Rat) / 25, 0⟩ := rotations_noncommute.2.2.2.1

/-- Peso `1` di `Uₙ Uₘ|0⟩`. `Universe.Symmetry.rotations_noncommute`. -/
def axesNmP1 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (columnBorn (applyMat (matMul evolution evolutionM) ket0).a1)

example : axesNmP1 = ⟨(16 : Rat) / 25, 0⟩ := rotations_noncommute.2.2.2.2.1

/-- Peso `0` di `Uₘ Uₙ|0⟩`. `Universe.Symmetry.rotations_noncommute`. -/
def axesMnP0 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (columnBorn (applyMat (matMul evolutionM evolution) ket0).a0)

example : axesMnP0 = ⟨(9 : Rat) / 25, 0⟩ := rotations_noncommute.2.2.2.2.2.1

/-- Peso `1` di `Uₘ Uₙ|0⟩`. `Universe.Symmetry.rotations_noncommute`. -/
def axesMnP1 : Gauss :=
  evalAt3 pointC pointS 1 0 0 pointC pointS 0 0 1
    (columnBorn (applyMat (matMul evolutionM evolution) ket0).a1)

example : axesMnP1 = ⟨(16 : Rat) / 25, 0⟩ := rotations_noncommute.2.2.2.2.2.2

/-- `C₈(1)`. `Universe.Angle.circle_eight`. -/
def tempoC8 : Rat :=
  cosSum 8 1

example : tempoC8 = (4357 : Rat) / 8064 := circle_eight.1

/-- `S₈(1)`. `Universe.Angle.circle_eight`. -/
def tempoS8 : Rat :=
  sinSum 8 1

example : tempoS8 = (4241 : Rat) / 5040 := circle_eight.2.1

/-- Scarto `C₈² + S₈² − 1`. `Universe.Angle.circle_eight`. -/
def tempoGap8 : Rat :=
  cosSum 8 1 * cosSum 8 1 + sinSum 8 1 * sinSum 8 1 - 1

example : tempoGap8 = -(6991 : Rat) / 1625702400 := circle_eight.2.2.1

/-- Resto a `φ = 1`, `N = 8`. `Universe.Angle.circle_eight`. -/
def tempoRem8 : Rat :=
  remainder 8 1

example : tempoRem8 = (373426 : Rat) / 212837625 := circle_eight.2.2.2

/-- Scarto coseno, `N = 4`, `x = y = 1/2`. `Universe.Angle.group_half`. -/
def tempoGCos : Rat :=
  cosSum 4 ((1 : Rat) / 2 + 1 / 2) -
    (cosSum 4 (1 / 2) * cosSum 4 (1 / 2) -
      sinSum 4 (1 / 2) * sinSum 4 (1 / 2))

example : tempoGCos = (53 : Rat) / 49152 := group_half.1

/-- Scarto seno, `N = 4`, `x = y = 1/2`. `Universe.Angle.group_half`. -/
def tempoGSin : Rat :=
  sinSum 4 ((1 : Rat) / 2 + 1 / 2) -
    (sinSum 4 (1 / 2) * cosSum 4 (1 / 2) +
      cosSum 4 (1 / 2) * sinSum 4 (1 / 2))

example : tempoGSin = -(71 : Rat) / 9216 := group_half.2.1

/-- Coda di `exp(1)`, `N = 4`. `Universe.Angle.group_half`. -/
def tempoGRem : Rat :=
  sumRange (4 + 1) (2 * 4) (fun m =>
    expTerm m (((1 : Rat) / 2).abs + ((1 : Rat) / 2).abs))

example : tempoGRem = (401 : Rat) / 40320 := group_half.2.2

/-- Resto a `N = 4`, `x = 1/2`. `Universe.Angle.remainder_half`. -/
def tempoRem4 : Rat :=
  remainder 4 ((1 : Rat) / 2)

example : tempoRem4 = (401 : Rat) / 40320 := remainder_half.2.1

/-- Doppio del primo termine. `Universe.Angle.remainder_half`. -/
def tempoCap : Rat :=
  2 * expTerm (4 + 1) ((2 : Rat) * ((1 : Rat) / 2).abs)

example : tempoCap = (1 : Rat) / 60 := remainder_half.2.2

/-- `C₄(1/2)`. `Universe.Angle.angle_half`. -/
def tempoHalfC : Rat :=
  cosSum 4 ((1 : Rat) / 2)

example : tempoHalfC = (337 : Rat) / 384 := angle_half.1

/-- `S₄(1/2)`. `Universe.Angle.angle_half`. -/
def tempoHalfS : Rat :=
  sinSum 4 ((1 : Rat) / 2)

example : tempoHalfS = (23 : Rat) / 48 := angle_half.2.1

/-- Ampiezza `|0⟩` a `φ = 1/2`. `Universe.Angle.angle_half`. -/
def tempoHalf0 : Gauss :=
  evalAt (cosSum 4 ((1 : Rat) / 2)) (sinSum 4 ((1 : Rat) / 2)) 1 0 0
    (applyMat evolution ket0).a0

example : tempoHalf0 = ⟨(337 : Rat) / 384, 0⟩ := angle_half.2.2.1

/-- Ampiezza `|1⟩` a `φ = 1/2`. `Universe.Angle.angle_half`. -/
def tempoHalf1 : Gauss :=
  evalAt (cosSum 4 ((1 : Rat) / 2)) (sinSum 4 ((1 : Rat) / 2)) 1 0 0
    (applyMat evolution ket0).a1

example : tempoHalf1 = ⟨0, -((23 : Rat) / 48)⟩ := angle_half.2.2.2.1

/-- Peso `0` a `φ = 1/2`. `Universe.Angle.angle_half`. -/
def tempoHalfP0 : Gauss :=
  evalAt (cosSum 4 ((1 : Rat) / 2)) (sinSum 4 ((1 : Rat) / 2)) 1 0 0
    (bornPair (applyMat evolution ket0)).a0

example : tempoHalfP0 = ⟨(113569 : Rat) / 147456, 0⟩ := angle_half.2.2.2.2.1

/-- Peso `1` a `φ = 1/2`. `Universe.Angle.angle_half`. -/
def tempoHalfP1 : Gauss :=
  evalAt (cosSum 4 ((1 : Rat) / 2)) (sinSum 4 ((1 : Rat) / 2)) 1 0 0
    (bornPair (applyMat evolution ket0)).a1

example : tempoHalfP1 = ⟨(529 : Rat) / 2304, 0⟩ := angle_half.2.2.2.2.2.1

/-- Scarto a `φ = 1/2`, `N = 4`. `Universe.Angle.angle_half`. -/
def tempoHalfGap : Rat :=
  cosSum 4 ((1 : Rat) / 2) * cosSum 4 ((1 : Rat) / 2) +
    sinSum 4 ((1 : Rat) / 2) * sinSum 4 ((1 : Rat) / 2) - 1

example : tempoHalfGap = -((31 : Rat) / 147456) := angle_half.2.2.2.2.2.2.1

/-- Resto a `φ = 1/2`, `N = 4`. `Universe.Angle.angle_half`. -/
def tempoHalfRem : Rat :=
  remainder 4 ((1 : Rat) / 2)

example : tempoHalfRem = (401 : Rat) / 40320 := angle_half.2.2.2.2.2.2.2

/-- Testimone coseno, grado 2. `Universe.Angle.angle_add_cos`. -/
def tempoAddCos : Rat :=
  sumTo 2 (fun k =>
    cTerm k ((1 : Rat) / 2) * cTerm (2 - k) ((3 : Rat) / 5) -
      sTerm k ((1 : Rat) / 2) * sTerm (2 - k) ((3 : Rat) / 5))

example : tempoAddCos = cTerm 2 ((1 : Rat) / 2 + (3 : Rat) / 5) :=
  angle_add_cos 2 ((1 : Rat) / 2) ((3 : Rat) / 5)

/-- Testimone seno, grado 3. `Universe.Angle.angle_add_sin`. -/
def tempoAddSin : Rat :=
  sumTo 3 (fun k =>
    sTerm k ((1 : Rat) / 2) * cTerm (3 - k) ((3 : Rat) / 5) +
      cTerm k ((1 : Rat) / 2) * sTerm (3 - k) ((3 : Rat) / 5))

example : tempoAddSin = sTerm 3 ((1 : Rat) / 2 + (3 : Rat) / 5) :=
  angle_add_sin 3 ((1 : Rat) / 2) ((3 : Rat) / 5)

/-- Cella `000`. `Universe.Observer.point_cells`. -/
def cell0 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a0

example : cell0 = ⟨(729 : Rat) / 15625, 0⟩ := point_cells.1

/-- Cella `001`. `Universe.Observer.point_cells`. -/
def cell1 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a1

example : cell1 = ⟨(1296 : Rat) / 15625, 0⟩ := point_cells.2.1

/-- Cella `010`. `Universe.Observer.point_cells`. -/
def cell2 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a2

example : cell2 = ⟨(1296 : Rat) / 15625, 0⟩ := point_cells.2.2.1

/-- Cella `011`. `Universe.Observer.point_cells`. -/
def cell3 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a3

example : cell3 = ⟨(2304 : Rat) / 15625, 0⟩ := point_cells.2.2.2.1

/-- Cella `100`. `Universe.Observer.point_cells`. -/
def cell4 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a4

example : cell4 = ⟨(1296 : Rat) / 15625, 0⟩ := point_cells.2.2.2.2.1

/-- Cella `101`. `Universe.Observer.point_cells`. -/
def cell5 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a5

example : cell5 = ⟨(2304 : Rat) / 15625, 0⟩ := point_cells.2.2.2.2.2.1

/-- Cella `110`. `Universe.Observer.point_cells`. -/
def cell6 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a6

example : cell6 = ⟨(2304 : Rat) / 15625, 0⟩ := point_cells.2.2.2.2.2.2.1

/-- Cella `111`. `Universe.Observer.point_cells`. -/
def cell7 : Gauss :=
  evalAt pointC pointS 1 0 0 (bornOct threeCopies).a7

example : cell7 = ⟨(4096 : Rat) / 15625, 0⟩ := point_cells.2.2.2.2.2.2.2

/-- ⟨H⟩ prima di `Φ`, lungo `e_x`. `Universe.Symmetry.point_energy_x`. -/
def energyXBefore : Gauss :=
  evalAt pointC pointS 1 0 0 (sandwich hamiltonian ket0.a0 ket0.a1)

example : energyXBefore = 0 := point_energy_x.1

/-- ⟨H⟩ dopo `Φ`, lungo `e_x`. `Universe.Symmetry.point_energy_x`. -/
def energyXAfter : Gauss :=
  evalAt pointC pointS 1 0 0
    (sandwich hamiltonian (applyMat evolution ket0).a0 (applyMat evolution ket0).a1)

example : energyXAfter = 0 := point_energy_x.2

/-- ⟨H⟩ prima di `Φ`, lungo `e_z`. `Universe.Symmetry.point_energy_z`. -/
def energyZBefore : Gauss :=
  evalAt pointC pointS 0 0 1 (sandwich hamiltonian ket0.a0 ket0.a1)

example : energyZBefore = 1 := point_energy_z.1

/-- ⟨H⟩ dopo `Φ`, lungo `e_z`. `Universe.Symmetry.point_energy_z`. -/
def energyZAfter : Gauss :=
  evalAt pointC pointS 0 0 1
    (sandwich hamiltonian (applyMat evolution ket0).a0 (applyMat evolution ket0).a1)

example : energyZAfter = 1 := point_energy_z.2

/-- Ampiezza `|00⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sample00 : Gauss :=
  evalAt 0 1 1 0 0 (applyCtrl evolution (tensorPair probePair ket0)).a0

example : sample00 = ⟨(3 : Rat) / 5, 0⟩ := point_cnot_sample.1

/-- Ampiezza `|01⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sample01 : Gauss :=
  evalAt 0 1 1 0 0 (applyCtrl evolution (tensorPair probePair ket0)).a1

example : sample01 = 0 := point_cnot_sample.2.1

/-- Ampiezza `|10⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sample10 : Gauss :=
  evalAt 0 1 1 0 0 (applyCtrl evolution (tensorPair probePair ket0)).a2

example : sample10 = 0 := point_cnot_sample.2.2.1

/-- Ampiezza `|11⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sample11 : Gauss :=
  evalAt 0 1 1 0 0 (applyCtrl evolution (tensorPair probePair ket0)).a3

example : sample11 = ⟨-((4 : Rat) / 5), 0⟩ := point_cnot_sample.2.2.2.1

/-- Peso `|00⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sampleW0 : Gauss :=
  evalAt 0 1 1 0 0 (columnBorn (applyCtrl evolution (tensorPair probePair ket0)).a0)

example : sampleW0 = ⟨(9 : Rat) / 25, 0⟩ := point_cnot_sample.2.2.2.2.1

/-- Peso `|01⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sampleW1 : Gauss :=
  evalAt 0 1 1 0 0 (columnBorn (applyCtrl evolution (tensorPair probePair ket0)).a1)

example : sampleW1 = 0 := point_cnot_sample.2.2.2.2.2.1

/-- Peso `|10⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sampleW2 : Gauss :=
  evalAt 0 1 1 0 0 (columnBorn (applyCtrl evolution (tensorPair probePair ket0)).a2)

example : sampleW2 = 0 := point_cnot_sample.2.2.2.2.2.2.1

/-- Peso `|11⟩` del campione. `Universe.Interaction.point_cnot_sample`. -/
def sampleW3 : Gauss :=
  evalAt 0 1 1 0 0 (columnBorn (applyCtrl evolution (tensorPair probePair ket0)).a3)

example : sampleW3 = ⟨(16 : Rat) / 25, 0⟩ := point_cnot_sample.2.2.2.2.2.2.2

/-- The research values directly use the point-theorem left-hand sides. -/
def researchVisibility : Gauss := ⟨ResearchPoints.visibility, 0⟩
example : researchVisibility = ⟨576/625, 0⟩ := by
  unfold researchVisibility
  rw [ResearchPoints.visibility_point.1]

def researchCopiesLeft : Gauss := ⟨ResearchPoints.copiesLeft, 0⟩
example : researchCopiesLeft = 0 := by
  unfold researchCopiesLeft
  rw [ResearchPoints.readers_point.1]
  rfl

def researchParityLeft : Gauss := ⟨ResearchPoints.parityLeft, 0⟩
example : researchParityLeft = ⟨1/2, 0⟩ := by
  unfold researchParityLeft
  rw [ResearchPoints.readers_point.2.1]

def researchParityXor : Gauss := ⟨ResearchPoints.parityXor, 0⟩
example : researchParityXor = 0 := by
  unfold researchParityXor
  rw [ResearchPoints.readers_point.2.2]
  rfl

def researchPhasePlus : Gauss := ResearchPoints.phasePlus
example : researchPhasePlus = Gauss.i := ResearchPoints.phase_point.1

def researchPhaseMinus : Gauss := ResearchPoints.phaseMinus
example : researchPhaseMinus = -Gauss.i := ResearchPoints.phase_point.2

def researchSampleError : Gauss := ⟨ResearchPoints.sampleError, 0⟩
example : researchSampleError = ⟨2/5, 0⟩ := by
  unfold researchSampleError
  rw [ResearchPoints.sample_point.1]

/-- Second research batch: each value is a definition named by its point theorem. -/
def researchJointLeast : Gauss := ⟨ResearchPoints.jointLeast, 0⟩
example : researchJointLeast = ⟨63/625, 0⟩ := by
  unfold researchJointLeast
  rw [ResearchPoints.joint_point.1]

def researchJointNear : Gauss := ⟨ResearchPoints.jointNear, 0⟩
example : researchJointNear = ⟨63/625 - 18/600625, 0⟩ := by
  unfold researchJointNear
  rw [ResearchPoints.joint_point.2.2.2.2.2.1]

def researchEffectsResponse : Gauss := ⟨ResearchPoints.effectsResponse, 0⟩
example : researchEffectsResponse = ⟨11/125, 0⟩ := by
  unfold researchEffectsResponse
  rw [ResearchPoints.effects_point.2.1]

def researchEffectsYZero : Gauss := ⟨ResearchPoints.effectsYZero, 0⟩
example : researchEffectsYZero = ⟨1/2, 0⟩ := by
  unfold researchEffectsYZero
  rw [ResearchPoints.effects_point.2.2.2.2.2.2.1]

def researchEffectsYOne : Gauss := ⟨ResearchPoints.effectsYOne, 0⟩
example : researchEffectsYOne = ⟨1, 0⟩ := by
  unfold researchEffectsYOne
  rw [ResearchPoints.effects_point.2.2.2.2.2.2.2]

def researchOptimumValue : Gauss := ⟨ResearchPoints.optimumValue, 0⟩
example : researchOptimumValue = ⟨576/625, 0⟩ := by
  unfold researchOptimumValue
  rw [ResearchPoints.optimum_point.2.2.2.1]

def researchObstructedValue : Gauss := ⟨ResearchPoints.obstructedValue, 0⟩
example : researchObstructedValue = ⟨121/162, 0⟩ := by
  unfold researchObstructedValue
  rw [ResearchPoints.obstructed_point.2.2.2.1]

def researchTripleOverlap : Gauss := ResearchPoints.tripleOverlap
example : researchTripleOverlap = 0 := ResearchPoints.triple_point.2.1

def researchTripleError : Gauss := ⟨ResearchPoints.tripleError, 0⟩
example : researchTripleError = ⟨9/25, 0⟩ := by
  unfold researchTripleError
  rw [ResearchPoints.triple_point.2.2.2.1]

def researchTripleInformation : Gauss := ⟨ResearchPoints.tripleInformation, 0⟩
example : researchTripleInformation = ⟨1, 0⟩ := by
  unfold researchTripleInformation
  rw [ResearchPoints.triple_point.2.2.2.2.2.2.1]

def researchDecoderError : Gauss := ⟨ResearchPoints.decoderError, 0⟩
example : researchDecoderError = ⟨1/5, 0⟩ := by
  unfold researchDecoderError
  rw [ResearchPoints.decoder_point.1]

def researchDecoderInformation : Gauss := ⟨ResearchPoints.decoderInformation, 0⟩
example : researchDecoderInformation = ⟨9/25, 0⟩ := by
  unfold researchDecoderInformation
  rw [ResearchPoints.decoder_point.2.1]

def researchDecoderVisibility : Gauss := ⟨ResearchPoints.decoderVisibility, 0⟩
example : researchDecoderVisibility = ⟨16/25, 0⟩ := by
  unfold researchDecoderVisibility
  rw [ResearchPoints.decoder_point.2.2.1]

/-- Third research batch: the same convention. -/
def researchTwoMixed : Gauss := ⟨ResearchPoints.twoMixed, 0⟩
example : researchTwoMixed = ⟨16/81, 0⟩ := by
  unfold researchTwoMixed
  rw [ResearchPoints.two_unequal_point.1]

def researchTwoSpecular : Gauss := ⟨ResearchPoints.twoSpecular, 0⟩
example : researchTwoSpecular = ⟨16/125, 0⟩ := by
  unfold researchTwoSpecular
  rw [ResearchPoints.two_unequal_point.2.2.1]

def researchThreeInformation : Gauss := ⟨ResearchPoints.threeInformation, 0⟩
example : researchThreeInformation = ⟨1, 0⟩ := by
  unfold researchThreeInformation
  rw [ResearchPoints.three_unequal_point.2.2.1]

def researchThreeError : Gauss := ⟨ResearchPoints.threeError, 0⟩
example : researchThreeError = ⟨1/10, 0⟩ := by
  unfold researchThreeError
  rw [ResearchPoints.three_unequal_point.2.2.2.2.2.2.1]

def researchThreeAffinity : Gauss := ⟨ResearchPoints.threeAffinity, 0⟩
example : researchThreeAffinity = ⟨9/25, 0⟩ := by
  unfold researchThreeAffinity
  rw [ResearchPoints.three_unequal_point.2.2.2.2.2.2.2.2.1]

def researchShapleyShare : Gauss := ⟨ResearchPoints.shapleyShare, 0⟩
example : researchShapleyShare = ⟨49/1250, 0⟩ := by
  unfold researchShapleyShare
  rw [ResearchPoints.shapley_point.2.2.1]

def researchShapleyRedundancy : Gauss := ⟨ResearchPoints.shapleyRedundancy, 0⟩
example : researchShapleyRedundancy = ⟨-49/625, 0⟩ := by
  unfold researchShapleyRedundancy
  rw [ResearchPoints.shapley_point.2.2.2.2.2.2.1]

def researchShapleySynergy : Gauss := ⟨ResearchPoints.shapleySynergy, 0⟩
example : researchShapleySynergy = ⟨49/625, 0⟩ := by
  unfold researchShapleySynergy
  rw [ResearchPoints.shapley_point.2.2.2.2.2.2.2.1]

def researchShapleyTriple : Gauss := ⟨ResearchPoints.shapleyTripleDividend, 0⟩
example : researchShapleyTriple = ⟨8677/10000, 0⟩ := by
  unfold researchShapleyTriple
  rw [ResearchPoints.shapley_point.2.2.2.2.2.2.2.2.2.2.1]

def researchGainRiskOne : Gauss := ⟨ResearchPoints.gainRiskOne, 0⟩
example : researchGainRiskOne = ⟨41/25, 0⟩ := by
  unfold researchGainRiskOne
  rw [ResearchPoints.gain_point.1]

def researchGainRiskTwo : Gauss := ⟨ResearchPoints.gainRiskTwo, 0⟩
example : researchGainRiskTwo = ⟨41/50, 0⟩ := by
  unfold researchGainRiskTwo
  rw [ResearchPoints.gain_point.2.1]

def researchGainSecond : Gauss := ⟨ResearchPoints.gainSecond, 0⟩
example : researchGainSecond = ⟨59/50, 0⟩ := by
  unfold researchGainSecond
  rw [ResearchPoints.gain_point.2.2.2.2.2.2.2.1]

def researchGainVisibility : Gauss := ⟨ResearchPoints.gainVisibility, 0⟩
example : researchGainVisibility = ⟨9/25, 0⟩ := by
  unfold researchGainVisibility
  rw [ResearchPoints.gain_point.2.2.2.2.2.2.2.2.2.1]

def researchNoisePhase : Gauss := ⟨ResearchPoints.noisePhase, 0⟩
example : researchNoisePhase = ⟨9/25, 0⟩ := by
  unfold researchNoisePhase
  rw [ResearchPoints.noise_point.1]

def researchNoiseDepolarize : Gauss := ⟨ResearchPoints.noiseDepolarize, 0⟩
example : researchNoiseDepolarize = ⟨16/25, 0⟩ := by
  unfold researchNoiseDepolarize
  rw [ResearchPoints.noise_point.2.1]

def researchNoisePurified : Gauss := ⟨ResearchPoints.noisePurified, 0⟩
example : researchNoisePurified = ⟨576/625, 0⟩ := by
  unfold researchNoisePurified
  rw [ResearchPoints.noise_point.2.2.2.2.1]

def researchNoiseMajority : Gauss := ⟨ResearchPoints.noiseMajority, 0⟩
example : researchNoiseMajority = ⟨7/250, 0⟩ := by
  unfold researchNoiseMajority
  rw [ResearchPoints.noise_point.2.2.2.2.2.2.2.1]

def researchQutritResponse : Gauss := ⟨ResearchPoints.qutritResponse, 0⟩
example : researchQutritResponse = ⟨13/81, 0⟩ := by
  unfold researchQutritResponse
  rw [ResearchPoints.qutrit_point.2.1]

def researchQutritMixed : Gauss := ⟨ResearchPoints.qutritMixed, 0⟩
example : researchQutritMixed = ⟨1/3, 0⟩ := by
  unfold researchQutritMixed
  rw [ResearchPoints.qutrit_point.2.2.2.2.2.2.2.2.2.2.2.1]

def researchQutritTilted : Gauss := ⟨ResearchPoints.qutritTilted, 0⟩
example : researchQutritTilted = ⟨0, 0⟩ := by
  unfold researchQutritTilted
  rw [ResearchPoints.qutrit_point.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Fourth research batch: the same convention. Counts are cast to rationals. -/
def researchMaximumGain : Gauss := ResearchPoints.maximumGain
example : researchMaximumGain = ⟨24/25, 0⟩ := ResearchPoints.maximum_point.1

def researchMaximumValue : Gauss := ⟨ResearchPoints.maximumValue, 0⟩
example : researchMaximumValue = ⟨576/625, 0⟩ := by
  unfold researchMaximumValue
  rw [ResearchPoints.maximum_point.2.1]

def researchPolarUpper : Gauss := ⟨ResearchPoints.polarUpper, 0⟩
example : researchPolarUpper = ⟨576/625, 0⟩ := by
  unfold researchPolarUpper
  rw [ResearchPoints.polar_point.2.2.2.1]

def researchPolarObstructed : Gauss := ⟨ResearchPoints.polarObstructed, 0⟩
example : researchPolarObstructed = ⟨3/4, 0⟩ := by
  unfold researchPolarObstructed
  rw [ResearchPoints.polar_point.2.2.2.2.2.2.1]

def researchCollectiveError : Gauss := ⟨ResearchPoints.collectiveError, 0⟩
example : researchCollectiveError = ⟨11/16, 0⟩ := by
  unfold researchCollectiveError
  rw [ResearchPoints.collective_point.2.1]

def researchCollectiveGain : Gauss := ⟨ResearchPoints.collectiveGain, 0⟩
example : researchCollectiveGain = ⟨25/256, 0⟩ := by
  unfold researchCollectiveGain
  rw [ResearchPoints.collective_point.2.2.1]

def researchCollectiveAntipodal : Gauss := ⟨ResearchPoints.collectiveAntipodal, 0⟩
example : researchCollectiveAntipodal = ⟨2/5, 0⟩ := by
  unfold researchCollectiveAntipodal
  rw [ResearchPoints.collective_point.2.2.2.2.2.1]

def researchJointCopiesVote : Gauss := ⟨ResearchPoints.jointCopiesVote, 0⟩
example : researchJointCopiesVote = ⟨26/125, 0⟩ := by
  unfold researchJointCopiesVote
  rw [ResearchPoints.joint_copies_point.2.1]

def researchJointCopiesBound : Gauss := ⟨ResearchPoints.jointCopiesBound, 0⟩
example : researchJointCopiesBound = ⟨11529/15625, 0⟩ := by
  unfold researchJointCopiesBound
  rw [ResearchPoints.joint_copies_point.2.2.1]

def researchJointCopiesFour : Gauss := ⟨ResearchPoints.jointCopiesFour, 0⟩
example : researchJointCopiesFour = ⟨7/8, 0⟩ := by
  unfold researchJointCopiesFour
  rw [ResearchPoints.joint_copies_point.2.2.2.2.2.2.1]

def researchTightInfidelity : Gauss := ⟨ResearchPoints.tightInfidelity, 0⟩
example : researchTightInfidelity = ⟨1/10, 0⟩ := by
  unfold researchTightInfidelity
  rw [ResearchPoints.tightness_point.1]

def researchTightLoose : Gauss := ⟨ResearchPoints.tightLoose, 0⟩
example : researchTightLoose = ⟨9/50, 0⟩ := by
  unfold researchTightLoose
  rw [ResearchPoints.tightness_point.2.2.1]

def researchTightGain : Gauss := ⟨ResearchPoints.tightGain, 0⟩
example : researchTightGain = ⟨9/16, 0⟩ := by
  unfold researchTightGain
  rw [ResearchPoints.tightness_point.2.2.2.1]

def researchTightBound : Gauss := ⟨ResearchPoints.tightBound, 0⟩
example : researchTightBound = ⟨3/4, 0⟩ := by
  unfold researchTightBound
  rw [ResearchPoints.tightness_point.2.2.2.2.1]

def researchRecordsFlip : Gauss := ⟨ResearchPoints.recordsFlip, 0⟩
example : researchRecordsFlip = ⟨9/100, 0⟩ := by
  unfold researchRecordsFlip
  rw [ResearchPoints.records_point.1]

def researchRecordsDamp : Gauss := ⟨ResearchPoints.recordsDamp, 0⟩
example : researchRecordsDamp = ⟨144/625, 0⟩ := by
  unfold researchRecordsDamp
  rw [ResearchPoints.records_point.2.1]

def researchRecordsPurified : Gauss := ⟨ResearchPoints.recordsPurified, 0⟩
example : researchRecordsPurified = ⟨16/25, 0⟩ := by
  unfold researchRecordsPurified
  rw [ResearchPoints.records_point.2.2.1]

def researchRecordsDuring : Gauss := ResearchPoints.recordsDuring
example : researchRecordsDuring = ⟨1/10, 0⟩ := ResearchPoints.records_point.2.2.2.2.2.2.1

def researchKrausCorrelated : Gauss := ⟨ResearchPoints.krausCorrelated, 0⟩
example : researchKrausCorrelated = ⟨16/25, 0⟩ := by
  unfold researchKrausCorrelated
  rw [ResearchPoints.kraus_point.2.1]

def researchKrausPlus : Gauss := ⟨ResearchPoints.krausPlus, 0⟩
example : researchKrausPlus = ⟨49/50, 0⟩ := by
  unfold researchKrausPlus
  rw [ResearchPoints.kraus_point.2.2.2.2.2.2.1]

def researchKrausMixed : Gauss := ⟨ResearchPoints.krausMixed, 0⟩
example : researchKrausMixed = ⟨1/2, 0⟩ := by
  unfold researchKrausMixed
  rw [ResearchPoints.kraus_point.2.2.2.2.2.2.2.1]

def researchKrausDamp : Gauss := ⟨ResearchPoints.krausDamp, 0⟩
example : researchKrausDamp = ⟨9/25, 0⟩ := by
  unfold researchKrausDamp
  rw [ResearchPoints.kraus_point.2.2.2.2.2.2.2.2.1]

def researchAdaptiveRiskOne : Gauss := ⟨ResearchPoints.adaptiveRiskOne, 0⟩
example : researchAdaptiveRiskOne = ⟨9/5, 0⟩ := by
  unfold researchAdaptiveRiskOne
  rw [ResearchPoints.adaptive_point.1]

def researchAdaptiveRiskBest : Gauss := ⟨ResearchPoints.adaptiveRiskBest, 0⟩
example : researchAdaptiveRiskBest = ⟨41/50, 0⟩ := by
  unfold researchAdaptiveRiskBest
  rw [ResearchPoints.adaptive_point.2.1]

def researchBlocksTrace : Gauss := ⟨ResearchPoints.blocksTrace, 0⟩
example : researchBlocksTrace = ⟨4, 0⟩ := by
  unfold researchBlocksTrace
  rw [ResearchPoints.blocks_point.2.1]

def researchBlocksError : Gauss := ⟨ResearchPoints.blocksError, 0⟩
example : researchBlocksError = ⟨72/25, 0⟩ := by
  unfold researchBlocksError
  rw [ResearchPoints.blocks_point.2.2.1]

def researchBlocksBlind : Gauss := ⟨ResearchPoints.blocksBlind, 0⟩
example : researchBlocksBlind = ⟨4, 0⟩ := by
  unfold researchBlocksBlind
  rw [ResearchPoints.blocks_point.2.2.2.2.1]

def researchRedundancyThreshold : Gauss := ⟨ResearchPoints.redundancyThreshold, 0⟩
example : researchRedundancyThreshold = ⟨9/25, 0⟩ := by
  unfold researchRedundancyThreshold
  rw [ResearchPoints.redundancy_point.1]

def researchRedundancyBlocks : Gauss := ⟨(ResearchPoints.redundancyBlocks : Nat), 0⟩
example : researchRedundancyBlocks = ⟨3, 0⟩ := by
  unfold researchRedundancyBlocks
  rw [ResearchPoints.redundancy_point.2.1]
  rfl

def researchRedundancyBits : Gauss := ⟨(ResearchPoints.redundancyBits : Nat), 0⟩
example : researchRedundancyBits = ⟨5, 0⟩ := by
  unfold researchRedundancyBits
  rw [ResearchPoints.redundancy_point.2.2.1]
  rfl

def researchDimensionResponse : Gauss := ⟨ResearchPoints.dimensionResponse, 0⟩
example : researchDimensionResponse = ⟨1/2, 0⟩ := by
  unfold researchDimensionResponse
  rw [ResearchPoints.dimension_point.2.1]

def researchDimensionX : Gauss := ⟨ResearchPoints.dimensionX, 0⟩
example : researchDimensionX = ⟨2/5, 0⟩ := by
  unfold researchDimensionX
  rw [ResearchPoints.dimension_point.2.2.1]

def researchDimensionY : Gauss := ⟨ResearchPoints.dimensionY, 0⟩
example : researchDimensionY = ⟨7/10, 0⟩ := by
  unfold researchDimensionY
  rw [ResearchPoints.dimension_point.2.2.2.1]

def researchStateTrace : Gauss := ⟨ResearchPoints.stateTrace, 0⟩
example : researchStateTrace = ⟨1, 0⟩ := by
  unfold researchStateTrace
  rw [ResearchPoints.state_point.2.1]

def researchStateDiagonal : Gauss := ⟨ResearchPoints.stateDiagonal, 0⟩
example : researchStateDiagonal = ⟨2/5, 0⟩ := by
  unfold researchStateDiagonal
  rw [ResearchPoints.state_point.2.2.1]

def researchMinimalBumped : Gauss := ⟨ResearchPoints.minimalBumped, 0⟩
example : researchMinimalBumped = ⟨11/20, 0⟩ := by
  unfold researchMinimalBumped
  rw [ResearchPoints.minimal_point.2.2.2.2.2.1]

def researchMinimalFlat : Gauss := ⟨ResearchPoints.minimalFlat, 0⟩
example : researchMinimalFlat = ⟨1/2, 0⟩ := by
  unfold researchMinimalFlat
  rw [ResearchPoints.minimal_point.2.2.2.2.2.2.1]

def researchMinimalCount : Gauss := ⟨(ResearchPoints.minimalCount : Nat), 0⟩
example : researchMinimalCount = ⟨3, 0⟩ := by
  unfold researchMinimalCount
  rw [ResearchPoints.minimal_point.2.2.2.2.2.2.2.1]
  rfl

def researchPsdPivot : Gauss := ⟨ResearchPoints.psdPivot, 0⟩
example : researchPsdPivot = ⟨-3, 0⟩ := by
  unfold researchPsdPivot
  rw [ResearchPoints.psd_point.2.2.1]

def researchPsdSingularPivot : Gauss := ⟨ResearchPoints.psdSingularPivot, 0⟩
example : researchPsdSingularPivot = ⟨0, 0⟩ := by
  unfold researchPsdSingularPivot
  rw [ResearchPoints.psd_point.2.2.2.2.2.1]

def researchRealizationZero : Gauss := ⟨ResearchPoints.realizationZero, 0⟩
example : researchRealizationZero = ⟨1/4, 0⟩ := by
  unfold researchRealizationZero
  rw [ResearchPoints.realization_point.1]

def researchRealizationOne : Gauss := ⟨ResearchPoints.realizationOne, 0⟩
example : researchRealizationOne = ⟨3/4, 0⟩ := by
  unfold researchRealizationOne
  rw [ResearchPoints.realization_point.2.1]

/- Ogni punto con la sua chiave, in ordine di chiave. -/
def table : List (String × Gauss) :=
  [
    ("research.batch.minor", ⟨BatchPoints.minorValue, 0⟩),
    ("research.batch.shrink", ⟨BatchPoints.shrinkValue, 0⟩),
    ("research.batch.parity", ⟨BatchPoints.parityValue, 0⟩),
    ("research.batch.redundancy", ⟨BatchPoints.redundancyValue, 0⟩),
    ("research.batch.mixed", ⟨BatchPoints.mixedValue, 0⟩),
    ("research.batch.four", ⟨BatchPoints.fourValue, 0⟩),
    ("research.batch.scale", ⟨BatchPoints.scaleValue, 0⟩),
    ("research.batch.fidelity", ⟨BatchPoints.fidelityValue, 0⟩),
    ("research.batch.majority", ⟨BatchPoints.majorityValue, 0⟩),
    ("research.batch.overlap", ⟨BatchPoints.overlapValue, 0⟩),
    ("research.batch.bell", ⟨BatchPoints.bellValue, 0⟩),
    ("research.batch.flip", ⟨BatchPoints.flipValue, 0⟩),
    ("research.batch.channel", ⟨BatchPoints.channelValue, 0⟩),
    ("research.batch.risk", ⟨BatchPoints.riskValue, 0⟩),
    ("research.batch.even", ⟨BatchPoints.evenValue, 0⟩),
    ("research.batch.spectral", ⟨BatchPoints.spectralValue, 0⟩),
    ("research.batch.witness", ⟨BatchPoints.witnessValue, 0⟩),
    ("research.batch.diagonal", ⟨BatchPoints.diagonalValue, 0⟩),
    ("research.batch.rank", ⟨BatchPoints.rankValue, 0⟩),
    ("research.batch.separation", ⟨BatchPoints.separationValue, 0⟩),
    ("research.batch.harmonic", ⟨BatchPoints.harmonicValue, 0⟩),
    ("research.batch.choi", ⟨BatchPoints.choiValue, 0⟩),
    ("research.batch.product", ⟨BatchPoints.productValue, 0⟩),
    ("research.batch.gain", ⟨BatchPoints.gainValue, 0⟩),
    ("research.visibility", researchVisibility),
    ("research.copies.left", researchCopiesLeft),
    ("research.parity.left", researchParityLeft),
    ("research.parity.xor", researchParityXor),
    ("research.phase.plus", researchPhasePlus),
    ("research.phase.minus", researchPhaseMinus),
    ("research.samples.error", researchSampleError),
    ("research.joint.least", researchJointLeast),
    ("research.joint.near", researchJointNear),
    ("research.effects.response", researchEffectsResponse),
    ("research.effects.y.zero", researchEffectsYZero),
    ("research.effects.y.one", researchEffectsYOne),
    ("research.optimum.value", researchOptimumValue),
    ("research.obstructed.value", researchObstructedValue),
    ("research.triple.overlap", researchTripleOverlap),
    ("research.triple.error", researchTripleError),
    ("research.triple.information", researchTripleInformation),
    ("research.decoder.error", researchDecoderError),
    ("research.decoder.information", researchDecoderInformation),
    ("research.decoder.visibility", researchDecoderVisibility),
    ("research.unequal.two.mixed", researchTwoMixed),
    ("research.unequal.two.specular", researchTwoSpecular),
    ("research.unequal.three.information", researchThreeInformation),
    ("research.unequal.three.error", researchThreeError),
    ("research.unequal.three.affinity", researchThreeAffinity),
    ("research.shapley.share", researchShapleyShare),
    ("research.shapley.redundancy", researchShapleyRedundancy),
    ("research.shapley.synergy", researchShapleySynergy),
    ("research.shapley.triple", researchShapleyTriple),
    ("research.gain.risk.one", researchGainRiskOne),
    ("research.gain.risk.two", researchGainRiskTwo),
    ("research.gain.second", researchGainSecond),
    ("research.gain.visibility", researchGainVisibility),
    ("research.noise.phase", researchNoisePhase),
    ("research.noise.depolarize", researchNoiseDepolarize),
    ("research.noise.purified", researchNoisePurified),
    ("research.noise.majority", researchNoiseMajority),
    ("research.qutrit.response", researchQutritResponse),
    ("research.qutrit.y.mixed", researchQutritMixed),
    ("research.qutrit.y.tilted", researchQutritTilted),
    ("research.maximum.gain", researchMaximumGain),
    ("research.maximum.value", researchMaximumValue),
    ("research.polar.upper", researchPolarUpper),
    ("research.polar.obstructed", researchPolarObstructed),
    ("research.collective.error", researchCollectiveError),
    ("research.collective.gain", researchCollectiveGain),
    ("research.collective.antipodal", researchCollectiveAntipodal),
    ("research.ncopies.vote", researchJointCopiesVote),
    ("research.ncopies.bound", researchJointCopiesBound),
    ("research.ncopies.four", researchJointCopiesFour),
    ("research.tightness.infidelity", researchTightInfidelity),
    ("research.tightness.loose", researchTightLoose),
    ("research.tightness.gain", researchTightGain),
    ("research.tightness.bound", researchTightBound),
    ("research.records.flip", researchRecordsFlip),
    ("research.records.damp", researchRecordsDamp),
    ("research.records.purified", researchRecordsPurified),
    ("research.records.during", researchRecordsDuring),
    ("research.kraus.correlated", researchKrausCorrelated),
    ("research.kraus.rotation.plus", researchKrausPlus),
    ("research.kraus.rotation.mixed", researchKrausMixed),
    ("research.kraus.damp", researchKrausDamp),
    ("research.adaptive.risk.one", researchAdaptiveRiskOne),
    ("research.adaptive.risk.best", researchAdaptiveRiskBest),
    ("research.blocks.trace", researchBlocksTrace),
    ("research.blocks.error", researchBlocksError),
    ("research.blocks.blind", researchBlocksBlind),
    ("research.redundancy.threshold", researchRedundancyThreshold),
    ("research.redundancy.blocks", researchRedundancyBlocks),
    ("research.redundancy.bits", researchRedundancyBits),
    ("research.dimension.response", researchDimensionResponse),
    ("research.dimension.x", researchDimensionX),
    ("research.dimension.y", researchDimensionY),
    ("research.state.trace", researchStateTrace),
    ("research.state.diagonal", researchStateDiagonal),
    ("research.minimal.bumped", researchMinimalBumped),
    ("research.minimal.flat", researchMinimalFlat),
    ("research.minimal.count", researchMinimalCount),
    ("research.psd.pivot.indefinite", researchPsdPivot),
    ("research.psd.pivot.singular", researchPsdSingularPivot),
    ("research.realization.mass.zero", researchRealizationZero),
    ("research.realization.mass.one", researchRealizationOne),
    ("axes.a", axesAmp),
    ("axes.bx", axesBx),
    ("axes.by", axesBy),
    ("axes.bz", axesBz),
    ("axes.mn.0", axesMn0),
    ("axes.mn.1", axesMn1),
    ("axes.mn.p0", axesMnP0),
    ("axes.mn.p1", axesMnP1),
    ("axes.nm.0", axesNm0),
    ("axes.nm.1", axesNm1),
    ("axes.nm.p0", axesNmP0),
    ("axes.nm.p1", axesNmP1),
    ("bell.00", bell00),
    ("bell.01", bell01),
    ("bell.10", bell10),
    ("bell.11", bell11),
    ("cell.0", cell0),
    ("cell.1", cell1),
    ("cell.2", cell2),
    ("cell.3", cell3),
    ("cell.4", cell4),
    ("cell.5", cell5),
    ("cell.6", cell6),
    ("cell.7", cell7),
    ("compose.0", compose0),
    ("compose.1", compose1),
    ("compose.c", composeC),
    ("compose.s", composeS),
    ("copied.coh", copiedCoh),
    ("copied.purity", copiedPur),
    ("copied.w0", copiedW0),
    ("copied.w1", copiedW1),
    ("det", bellDet),
    ("energy.x.after", energyXAfter),
    ("energy.x.before", energyXBefore),
    ("energy.z.after", energyZAfter),
    ("energy.z.before", energyZBefore),
    ("flip.coh", flipCoh),
    ("flip.purity", flipPur),
    ("idle.coh", idleCoh),
    ("idle.purity", idlePur),
    ("luders.0.0", luders00),
    ("luders.0.1", luders01),
    ("luders.1.0", luders10),
    ("luders.1.1", luders11),
    ("luders.n0", ludersN0),
    ("luders.n1", ludersN1),
    ("mid.coh", midCoh),
    ("mid.purity", midPur),
    ("p0", p0),
    ("p1", p1),
    ("purity", purityAt),
    ("repeat.0.0", repeat00),
    ("repeat.0.1", repeat01),
    ("repeat.1.0", repeat10),
    ("repeat.1.1", repeat11),
    ("sample.00", sample00),
    ("sample.01", sample01),
    ("sample.10", sample10),
    ("sample.11", sample11),
    ("sample.w0", sampleW0),
    ("sample.w1", sampleW1),
    ("sample.w2", sampleW2),
    ("sample.w3", sampleW3),
    ("tempo.add.cos", ⟨tempoAddCos, 0⟩),
    ("tempo.add.sin", ⟨tempoAddSin, 0⟩),
    ("tempo.c8", ⟨tempoC8, 0⟩),
    ("tempo.cap", ⟨tempoCap, 0⟩),
    ("tempo.gap8", ⟨tempoGap8, 0⟩),
    ("tempo.gcos", ⟨tempoGCos, 0⟩),
    ("tempo.grem", ⟨tempoGRem, 0⟩),
    ("tempo.gsin", ⟨tempoGSin, 0⟩),
    ("tempo.half.0", tempoHalf0),
    ("tempo.half.1", tempoHalf1),
    ("tempo.half.c", ⟨tempoHalfC, 0⟩),
    ("tempo.half.gap", ⟨tempoHalfGap, 0⟩),
    ("tempo.half.p0", tempoHalfP0),
    ("tempo.half.p1", tempoHalfP1),
    ("tempo.half.rem", ⟨tempoHalfRem, 0⟩),
    ("tempo.half.s", ⟨tempoHalfS, 0⟩),
    ("tempo.rem4", ⟨tempoRem4, 0⟩),
    ("tempo.rem8", ⟨tempoRem8, 0⟩),
    ("tempo.s8", ⟨tempoS8, 0⟩),
    ("u.00", u00),
    ("u.01", u01),
    ("u.10", u10),
    ("u.11", u11),
    ("undone.coh", undoneCoh),
    ("undone.purity", undonePur),
    ("v.0", v0),
    ("v.1", v1),
    ("v.conj.0", vConj0),
    ("v.conj.1", vConj1),
    ("v.w0", vW0),
    ("v.w1", vW1) ].mergeSort fun a b => decide (a.1 ≤ b.1)

end Universe.Points
