# Positive roots from two spectral cuts

[Lean proof](../descent/Descent/RootFromCut.lean) · [Exact block tests](../tests/test_root_from_cut.py) · [General theorem](spectral-descent.md)

Let B be Hermitian positive semidefinite. Assume its square A and its trace are defined over F. We recover B using the projector direction of the spectral theorem twice.

1. Select the zero eigenspace at the top of −A with a strictly negative separator between zero and the remaining spectrum. Its eigenvalue sum is zero. Its projector K is over F. For A = 0 choose any negative separator. If A is invertible the selection is empty.
2. Put X = B + K. This changes every zero eigenvalue to one. Then X is positive definite, X² = A + K and tr X = tr B + dim ker A. Both data remain over F.
3. Form T with block rows (0, I) and (X², 0). Its eigenvalues are the eigenvalues of X and their negatives. The sum above the cut at zero is tr X. The spectral projector onto the positive graph is therefore over F. Its block rows are (I, X⁻¹)/2 and (X, I)/2.
4. Twice the lower left corner minus K recovers B over F.

The formal theorem Descent.Spectral.root_from_cut reuses the new spectral projector theorem. It does not invoke Descent.root_mem or assume the existence of an F-valued eigenbasis. The algebra of the doubled matrix is classical. See [Higham on the matrix sign](https://nhigham.com/2020/12/15/what-is-the-matrix-sign-function/). The first cut avoids applying an inverse formula to a singular matrix.
