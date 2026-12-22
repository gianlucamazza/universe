/- Release audit: inspect every theorem declaration rooted at Universe.
   Private lemmas are checked transitively through their public dependents. -/
import Lean
import Universe
open Lean Elab Command
elab "auditUniverse" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `Universe then
      if let .thmInfo _ := info then
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
  logInfo m!"Audited {count} Universe theorems; no nonstandard transitive axioms."
auditUniverse
