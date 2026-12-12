# Open Math Agents attribution

The [GLY module](../../SymmetricFour/GLY.lean) adapts lines 4479–6528 of
[`proofs/arxiv-2502.06032.lean`](https://github.com/lefttosolve2/open-math-agents/blob/2b115ae3182763768256eaff166242f366e899b4/proofs/arxiv-2502.06032.lean#L4479-L6528)
from [Open Math Agents](https://github.com/lefttosolve2/open-math-agents).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The [author commit by @PrimordialAA](https://github.com/lefttosolve2/open-math-agents/commit/c1ae94d7c10f5b6f5951098c6e86de7e96e40a42)
and [merge commit](https://github.com/lefttosolve2/open-math-agents/commit/2b115ae3182763768256eaff166242f366e899b4)
have the same source blob `618b089255b5d0ad6da0d4d4d96bdd14c8794434`.
The license is [Apache 2.0](LICENSE). The upstream [NOTICE](NOTICE) accompanies this use.

The upstream formalization addresses Conjecture 1 of
[Gatzweiler and Krattenthaler](https://arxiv.org/abs/2502.06032).
The part used here formalizes the weighted homogeneous complete-intersection criterion of
[Gatzweiler, Levicán-Santibáñez and Yoshida](https://arxiv.org/abs/2603.22226).
Its final lemma `M4C.gly_positivity` takes two equally long indexed lists of positive degrees,
a semigroup cardinality condition for every nonempty subset of denominator indices,
and a polynomial identity over the rationals.

The adaptation extracts the three namespaces `M4A`, `M4B`, and `M4C` from the enclosing
`OMA.P_arxiv_2502_06032` namespace. It imports Mathlib directly, adds an attribution header
and asks Lean to print the axiom dependencies of the criterion.
The source uses Lean and Mathlib v4.33.1. The underlying statements and proofs of these
three namespaces are upstream work.
