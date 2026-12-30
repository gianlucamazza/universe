/- Controllo degli assiomi di ogni teorema del sottoprogetto, anche transitivi. -/
import Lean
import Descent
open Lean Elab Command
elab "auditDescent" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `Descent then
      if let .thmInfo _ := info then
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
  if count == 0 then throwError "no Descent theorem found"
  logInfo m!"Audited {count} Descent theorems; no nonstandard transitive axioms."
auditDescent
#print axioms Descent.criterion
#print axioms Descent.maximum_iff
#print axioms Descent.rational_supremum
#print axioms Descent.odd_maximum_iff
#print axioms Descent.zero_attained
#print axioms Descent.obstruction_singular
#print axioms Descent.strict_approximation
#print axioms Descent.trace_square_enclosure
#print axioms Descent.rational_optimum_grid
#print axioms Descent.irrational_of_grid_exclusion
#print axioms Descent.nonattainment_of_checked_enclosure
#print axioms Descent.balanced_factors
#print axioms Descent.rational_factor_above
#print axioms Descent.Line.root_mem
