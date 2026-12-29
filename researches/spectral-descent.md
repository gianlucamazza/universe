# Which leading eigenspaces are defined over the input field?

For a diagonalizable matrix A over a subfield F of the complex numbers, assume all eigenvalues are real. Choose a real separator c outside the spectrum. Select **all** eigenvalues above c with multiplicities. Their sum lies in F exactly when the selected subspace has a basis over F. This includes the empty and full selections. No orthogonality or closure under complex conjugation is needed.

[Formal statement](../descent/Descent/Spectral.lean) · Descent.Spectral.top_iff · [Boundary tests](../tests/test_spectral_descent.py)

## How the statement is encoded

U is a complex eigenbasis and V its inverse. P is U diag(1 on selected coordinates, 0 elsewhere) V. The predicate DefinedOver asks for a matrix Q over F satisfying PQ = Q and QP = P. These equations make Q idempotent and identify its image with that of P. Its columns contain an F-defined basis for the image. Conversely, extend any such basis to a basis of the ambient F-vector space, and project along the added vectors. This basis interpretation is the linear algebra justification for the definition. The Lean theorem uses the two matrix equations directly.

## Why the trace works

The implication from the subspace follows from tr(AQ) = tr(AP), using cyclicity and AP = PA. For the converse use labels 0 and 1 on eigenvalues. The selected labels uniquely maximize the sum of (eigenvalue − c) times label, term by term. An automorphism over F permutes the nodes with multiplicities. The score is preserved because the selected sum is fixed and the number of labels is constant. We never apply an automorphism to the real separator. Each transported label is therefore the original label at the new node. Interpolation on the distinct nodes descends to F. Evaluating the resulting polynomial at A produces P itself over F.

## What breaks

For the identity in two dimensions an arbitrary leading line could have slope √2. Its eigenvalue sum is 1, but there is no nonzero rational vector on it. Selecting the entire repeated block is valid. Even with distinct eigenvalues, a nonextremal selection can fail. For H with rows (0,2) and (1,0), take the direct sum of H+5I and H. Its largest and smallest eigenvalues add to 5, but the selected projector has an off-diagonal entry √2/2.

This is a consequence of classical Galois descent and spectral separation. No priority claim is made.
