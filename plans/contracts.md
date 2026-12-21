# Reviewing the certificate

The Python certificate and the Lean library have independent implementations. The default Lake build checks the propositions used as evidence in addition to building the library.

1. For each changed certificate line, compare the Python computation and its assumptions with the named Lean theorems. Distinguish a finite sample from a universal result.
2. Update the reviewed claim and its references in `Contracts.lean` and the mapping in `universe/lean_map.py`. Keep one contract per distinct theorem. Inspect changes to definitions used by the statement even if the statement itself is unchanged.
3. Write the expected proposition explicitly. The Lean command checks the declaration kind, rejects unexpected transitive axioms and asks the kernel to typecheck the theorem at the stated type. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. The contracts are a separate default target so importing the physics library does not import the elaborator.
4. Run `python -m pytest -q tests`, `lake build --wfail` and `lake exe points | diff - points.txt`. A renamed claim, a changed mapping, a changed theorem type or an unexpected axiom should trigger review.

These checks detect drift in the reviewed mapping and types. They cannot establish semantic equivalence with Python source or detect all changes inside definitions. Review the physical interpretation separately.
