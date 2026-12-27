# Second check of the two remaining candidates

28 December 2026. Base `34b110d`. Internal replication for #93. Neither candidate has external priority clearance.

## Claim 5

The target is existence of **some** maximizing gate over the Gaussian rationals for a given square matrix, including deficient rank. The complex optimum alone does not settle it. In [Miatto et al.](https://arxiv.org/abs/1410.2313), compare the erasure bound with the scalar value, not with the field of a maximizing gate. [Giles and Selinger](https://arxiv.org/abs/1212.0506) instead start with a prescribed unitary, allow local ancillas and test membership over a different ring. Those problems have different inputs and conclusions.

For two words the extra square condition on the determinant norm is redundant once the squared optimum is a sum of rational squares. Indeed, writing the squared optimum as T and squared Frobenius norm as F, (T − F)/2 is then a nonnegative rational square root of the determinant norm. This explains consistency with the all-dimensional statement. The converse shortcut “T rational suffices” fails for the single nonzero row ((1+i)/2, 1/2), even after padding to dimension three. Its squared trace norm is 3/4, with odd 3-adic valuation. A normalized record law can still realize masses 1/4 and 3/4 using an ancilla. That construction does not produce a maximizing gate.

The step most worth external scrutiny is descent of the scaled positive root followed by a rational isometry extension on singular inputs. See the [earlier comparison](arithmetic-attainment/prior-art.md). The argument gives no denominator or runtime guarantee.

## Claim 17

The [robust aggregation paper](https://arxiv.org/abs/2106.00088) asks for worst-case decision guarantees. Here the objective is the **minimum** Bhattacharyya affinity across two conditional couplings of mirrored binary marginals. The two marginal constraints leave one interval per branch. Joint concavity reduces minimization to four corners. This reduction is standard.

The new test enumerates 625 ordered error pairs including 0, 1/2 and the symmetric crossover 1/6. It computes the surviving products directly at each corner and compares sums of radicals by sign-guarded squaring. It checks both the selected laws and the symmetric specialization. General coverage comes from `Universe.TwoUnequalReaders.least_cut`, not grid density. See the [reader comparison](prior-art-readers.md).

## Search limits and decision

Additional abstract-level searches covered rational polar decomposition and trace-norm maximizers, exact unitary synthesis, and minimum Hellinger affinity for Bernoulli Fréchet classes. No matching full statement surfaced in this pass. This does not exclude equivalent formulations in matrix theory or information economics. Retain both as candidates, keep block parity as a corollary. Ask an independent reviewer to supply a matching theorem or check the two reductions and hypotheses before making any priority claim.
