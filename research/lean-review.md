# Lean statement and source review

**11 December 2026, Pacific time.** I found no mismatch between the requested proposition and the statement of [`SymmetricFour.symmetric_four`](../SymmetricFour.lean). The proof uses indexed factors throughout and derives the semigroup inequalities from polynomiality. This document records a source review. The project build and final Lean axiom output should be checked separately against the compilation logs.

The reviewer was a second AI agent in this project. I did not author the four-position proof or theorem statement. I located and extracted the upstream regular-sequence module, so my provenance check on that extraction is a self-check. I compared it with independent copies retrieved at the original author and merge commits.

## Statement and boundary tests

The theorem binds \(s,m,a,b\) in \(\mathbb N\), assumes \(0<m\), binds an arbitrary \(F\in\mathbb Z[X]\), and requires one identity
\[
  \operatorname{product4}(s,a,b) F=\operatorname{product4}(m+s,a,b).
\]
Its conclusion quantifies over every \(k\in\mathbb N\) and uses the integer order on \(F.\mathrm{coeff}\ k\). There are no assumptions of distinctness, coprimality, a shift threshold beyond positivity, polynomiality at other shifts, or nonnegativity of coefficients in the premise.

In [Pack.lean](../SymmetricFour/Pack.lean), expanding `product4` gives the ordered factors with degrees \(s+1,s+2,s+3,s+4\) and exponents \(a,b,b,a\). Each subtraction occurs in the integer polynomial ring. All degrees are positive, so both products have constant coefficient one. This proves the denominator is nonzero even when a multiplicity vanishes. Consequently a polynomial value of the original quotient gives precisely such an \(F\), and the displayed identity conversely identifies \(F\) with that quotient in the fraction field.

| Potential failure | Check |
|---|---|
| Counting four positions only once | `blocks` is indexed by `Fin ((a+b)+(b+a))`. The finite-product lemma expands actual copies into the specified powers. |
| Reversing the numerator changes multiplicities | The degrees in the four numerator blocks are \(m+s+4,m+s+3,m+s+2,m+s+1\), with block sizes \(a,b,b,a\). Reordering restores exactly the requested product. |
| A stronger condition on \(m\) enters the proof | Each indexed sum is \(C=m+2s+5\). The helper's lower bound \(C\ge 2s+6\) follows from \(m\ge1\), with equality allowed. In particular \(s=0,m=1\) is included. |
| Empty blocks or the empty list | `Fin 0` contributes an empty product. When \(a=b=0\) the identity gives \(F=1\). When just one exponent vanishes the two remaining blocks are retained. |
| A vacuous polynomiality hypothesis | For any \(s\), a positive shift divisible by all four denominator degrees gives a polynomial by geometric sums. The proof only uses the given fixed shift. |

## Proof obligations examined

1. **Multiplicity counts.** [Counts.lean](../SymmetricFour/Counts.lean) maps the integer identity to \(\mathbb C[X]\). A primitive \(d\)-th root with \(d>0\) is a simple root of \(1-X^n\) exactly when \(d\mid n\), since the derivative is nonzero there for positive \(n\). The product on the right is nonzero, so multiplicities add in the left product. This gives the inequality in the required direction, with each occurrence counted. The argument includes \(d=1\).
2. **Strict coin bound.** [Coins.lean](../SymmetricFour/Coins.lean) takes a positive common multiple \(M\) and the strict hypothesis \(M<t+x+y\). The generalized CRT produces \(r<M\) divisible by \(x\) and congruent to \(t\pmod y\). The positive difference \(M-r\) is at least \(x\), which gives \(r<t+y\). Hence \(r\le t\), validating the subtraction in the representation. No assumption that the common multiple is least is needed.
3. **Collisions and subtraction.** [Window.lean](../SymmetricFour/Window.lean) works with complementary indexed degrees \(A_i+B_i=C\). For missing \(A_i\), a target \(A_h=kB_i\) has \(k\ge1\), and \(A_i=(k-1)B_i+B_h\) forces \(B_h\) outside the selected monoid. If distinct \(x=B_i<y=B_j\) share a target, a gcd of one would represent \(A_i\) by the strict coin bound. Thus \(y-x\ge2\) and \(y\ge4\). The span gives \(A_h\le A_k+3\), so the strict coin inequality holds both at \(A_k\) and at \(A_k-x\) whenever the gcd divides \(A_k\). Here \(x\le s+2\) and \(A_k\ge s+2\), so the natural subtraction is exact, including equality. If \(B_k\) were internal then \(A_i=(A_k-x)+B_k\) would be represented. Finally, three distinct missing values leave just one possible external value. Their targets then have equal degree, forcing pairwise gaps at least two in a span of three, a contradiction.
4. **Labeled counting.** [Hall.lean](../SymmetricFour/Hall.lean) sets \(P=\{i:A_i\in G\}\) for an additive monoid containing all selected weights. It compares \(I\setminus P\) with \(P\setminus I\). Without collisions, different missing values have disjoint target sets and each fiber is bounded by the corresponding divisibility count. With a collision, every missing label has one of the two values, and every numerator multiple of their gcd belongs to \(P\setminus I\). Either case gives \(|I|\le |P|\). Forming a set of generator values discards duplicate generators only after retaining all label counts.
5. **Applying the general criterion.** [SymmetricFour.lean](../SymmetricFour.lean) uses the additive closure of \(I.\mathrm{image}\ B\). The lemma `as_finsupp` converts each membership proof into finitely supported natural coefficients on those generator values. This is precisely `M4A.inSemigroup`. The proof supplies every nonempty index subset, maps the identity to \(\mathbb Q[X]\), and uses `coeff_map` and the order-reflecting cast to recover the integer inequality.
6. **Upstream proof.** [GLY.lean](../SymmetricFour/GLY.lean) proves the general criterion for two positive indexed lists of the same length. Its final lemma has explicit hypotheses for the subset inequalities and the rational polynomial identity. The module constructs weighted homogeneous parameters, establishes regularity and identifies the polynomial's coefficients with dimensions of graded pieces. Its power-series cancellation uses a denominator with constant coefficient one. It imports Mathlib directly and contains no problem-specific positivity assumption.

## Provenance and trust checks

* After normalizing line endings, local GLY lines 10–2059 matched all 2,050 lines of the [upstream excerpt](https://github.com/lefttosolve2/open-math-agents/blob/2b115ae3182763768256eaff166242f366e899b4/proofs/arxiv-2502.06032.lean#L4479-L6528). The [attribution file](../third_party/open-math-agents/README.md) identifies @PrimordialAA and the original and merged commits. The local license and notice had Git blob IDs `d645695673349e3947e8e5ae42332d0ac3164cd7` and `beec8fdffac2c6d8cf70589cb7cd1011a4a9fe2a`, matching the upstream files inspected.
* I inspected imports, declarations and the source for admissions, added axioms, unsafe or opaque replacements, native decision or compiler-trust shortcuts, executable metaprograms, custom syntax, and hidden directional control characters. None appeared in the seven Lean sources. The only direct external module import is Mathlib. The toolchain and manifest specify Lean v4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
* The source calls `#print axioms` for the general criterion, both final theorems and selected helpers. The build output is the evidence for their actual axiom dependencies. No experiment or external arithmetic certificate supplies a proof step here.

## Reviewed files

These SHA-256 hashes identify the exact source snapshot inspected.

| Source | SHA-256 |
|---|---|
| SymmetricFour.lean | `473ae36f0edf9b98e48dd830690d502b255e769bf5eb8250dae5e2d852815a48` |
| SymmetricFour/Coins.lean | `b314d371c1dde78c350df0651eb26bc1edea3c7598628ec9c5bb53c9e6a39aad` |
| SymmetricFour/Counts.lean | `c9a9867791b04aee637f5168eb1003d4c43a06403c859bbc7097dcb446a172f3` |
| SymmetricFour/GLY.lean | `5699d3e4707ed7f321c45554ddbaadc55189d86be6eb93178bd6e6e6e2199b5f` |
| SymmetricFour/Hall.lean | `75766c6c785c88d416b40a09b8324ec4aa071151ac34bf8f4106015ad0d697f9` |
| SymmetricFour/Pack.lean | `ac6f85c3a61d69e35bdb5de2c9d080f851cfa55215df57d0a234bb8774ec0bfa` |
| SymmetricFour/Window.lean | `858f3184162a8e9ac1be0d8f3908098f729e977a81a1abd44bcf46281c53b79d` |
