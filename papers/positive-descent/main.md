# When the square and trace determine the field of a positive matrix

Gianluca Mazza · Universe research note · Working draft, 30 December 2026

**Abstract.** Knowing a matrix square over a field need not put its positive square root in that field. We show that the trace is the only further obstruction. We give a proof by comparing the determinant lines of two scalar extensions. It works at arbitrary rank, even when the field is not closed under complex conjugation. We also explain the connection to arithmetic attainment. Priority and significance await specialist assessment.

## 1. The question

The real matrix with rows (2,1) and (1,1) has square with rows (5,3) and (3,2). The original matrix has eigenvalues $(3\pm\sqrt{5})/2$. They are irrational, yet its entries are rational. A proof that tries to put each eigenvalue in the base field cannot work.

**Theorem.** Let $F$ be any subfield of $ℂ$ and $B$ a finite Hermitian positive semidefinite matrix. If $B^2$ has entries in $F$, then $B$ has entries in $F$ if and only if $\operatorname{tr} B$ belongs to $F$.

The reverse implication is the substantive one. Over the rationals, dropping positivity permits $\operatorname{diag}(\sqrt{2},-\sqrt{2})$. Dropping the trace condition permits the scalar $\sqrt{2}$. Dropping the square condition permits $\operatorname{diag}(\sqrt{2},2-\sqrt{2})$.

## 2. A determinant-line proof

We compare the same matrix in two copies of the complex numbers. Equality on the square allows signs to differ. Equality on the trace rules out all changes of sign on positive directions. The determinant makes the comparison without pairing eigenvectors in advance.

**Scalar test.** In $R=ℂ\otimes_F ℂ$, write $L(z)=z\otimes 1$ and $P(z)=1\otimes z$. These homomorphisms agree on $F$. Conversely, for $z$ outside $F$ there exists an $F$-linear functional $f:ℂ\to F$ with $f(1)=0$ and $f(z)=1$, by extending a basis. Apply $f\otimes\mathrm{id}$ to separate the two images. Thus it suffices to show $L(B)=P(B)$ entrywise. Although $R$ can have zero divisors, either image of a nonzero complex scalar is a unit.

**Comparison.** Diagonalize $B=UDU^{-1}$ over the complex numbers with nonnegative diagonal entries $b_i$. Put $M=L(U^{-1})P(U)$, an invertible matrix over $R$. Write $x_i=L(b_i)$ and $y_j=P(b_j)$. The square and trace hypotheses give

$$
(x_i^2-y_j^2) M_{ij}=0,\qquad \sum_i x_i=\sum_j y_j.
$$

Fix a permutation $σ$ and put $w=\prod_j M_{σ(j),j}$. Then $(x_{σ(j)}^2-y_j^2)w=0$ for every $j$.

**Sign splitting.** We claim $y_jw=x_{σ(j)}w$ simultaneously for all $j$. For any unresolved pair write $x=x_{σ(j)}$, $y=y_j$. If $x=0$, then $y^2w=0$ implies $yw=0$ because $y$ is zero or a unit. Otherwise split $w$ into the two summands $(x+y)w/(2x)$ and $(x-y)w/(2x)$. On these summands $y$ acts respectively as $x$ and $-x$. Previously resolved equations persist under multiplication. After finitely many splits, each summand $v$ carries a definite sign at each index. Multiplying the trace equation by $v$ gives

$$
L\left(2\sum_{j\,\mathrm{negative}} b_{σ(j)}\right)v=0.
$$

If any changed entry is positive the scalar is a unit, so $v=0$. Otherwise all changes leave the values unchanged. Summing back proves the claim. This step never cancels $w$.

**Recovering the matrix.** Fix arbitrary $i,j$. When $b_i=b_{σ(j)}$, the claim yields $(x_i-y_j)M_{ij}w=0$. Otherwise subtract the two square relations after multiplying by the missing factors. This gives $L(b_i^2-b_{σ(j)}^2)M_{ij}w=0$. Nonnegativity makes the first factor a unit. In both cases the desired relation holds on every determinant term. Summing with permutation signs gives

$$
(x_i-y_j)M_{ij}\det M=0.
$$

Cancel the unit $\det M$. Now $L(D)M=MP(D)$ and conjugating back gives $L(B)=P(B)$. The scalar test proves the theorem. Neither invertibility of $B$ nor simple spectrum entered the argument. ∎

## 3. Two ways to see the same obstruction

The [Galois proof](../../descent/Descent/Root.lean) observes that automorphisms fixing the base field permute the squared roots. Equality of the trace with the sum of absolute values forces each image to be nonnegative. Interpolating on the distinct squared roots recovers the matrix as a polynomial over the base field.

An alternative geometric argument restricts $A=B^2$ to its image, of dimension $r$. Both image and kernel have bases over $F$ by elimination and form a direct sum. The zero case is immediate. Write $X$ for the restriction of $B$. The map $(u,v)\mapsto(v,Au)$ on the doubled image has complementary invariant graphs of $X$ and $-X$. Its eigenvalues are the positive eigenvalues of $X$ and their negatives. The additive action on the $r$-th exterior power has eigenvalues given by sums of $r$ eigenvalues, counting directions. Its greatest eigenvalue is $\operatorname{tr} B$ and is simple because every positive direction must be selected. Elimination gives an eigenvector $w$ over $F$. The graph is the kernel of $z\mapsto z\wedge w$, hence has a basis over $F$. Its first projection is invertible, which recovers $X$ over $F$. Extending by zero proves the claim.

The Lean development in [PR 129](https://github.com/gianlucamazza/universe/pull/129) checks Section 2, using the top exterior power through its determinant. The additive action on the doubled image in this section is a separate argument in prose.

## 4. Why the trace matters for optimization

For $C$ over $ℚ(i)$ let $H=\sqrt{C^*C}$ and $t=(\operatorname{tr}H)^2$. If $t=|c|^2>0$ with $c$ Gaussian rational, apply the theorem to $B=\sqrt{t}H$. Its square is $tC^*C$ and its trace is $t$. Thus $Y=cB/t$ is Gaussian rational, has trace $c$ and satisfies $Y^*Y=C^*C$. Extension of the column isometry yields a Gaussian rational unitary with $UC=Y$. The zero case and the converse follow directly. The [full attainment paper](../arithmetic-attainment/main.tex) treats the supremum and extension.

## 5. Scope and sources

- [Groenewald et al., Galois groups and rational solutions of p(X) = A](https://arxiv.org/abs/2307.06303) studies rational solutions under an irreducibility hypothesis. Our question specifies a positive branch and its trace.
- [Bar-Shalom, Dalin and Margaliot, Compound matrices in systems and control theory](https://arxiv.org/abs/2204.00676) explains the classical additive compound spectrum used in Section 3.
- [Sprehn and Wahl, Forms over fields and Witt’s lemma](https://arxiv.org/abs/1811.12219) supplies context for isometry extension in Section 4.

This AI-assisted draft does not claim that the theorem or proof is new. Reviewers should check whether a general field-of-definition result already implies it, and whether the scalar test and sign splitting remain valid in a ring with zero divisors.
