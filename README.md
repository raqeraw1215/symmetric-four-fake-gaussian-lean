# Symmetric four-term fake Gaussian polynomials

**Result.** Fix $s,a,b\ge 0$ and $m\ge 1$, all integers. For $e=(a,b,b,a)$ set

$$
D_s(q)=\prod_{j=1}^4(1-q^{s+j})^{e_j}.
$$

If $D_{m+s}/D_s$ is an integer polynomial, every coefficient is nonnegative. This proves the four central positions of [Gatzweiler–Krattenthaler, Conjecture 3](https://arxiv.org/abs/2502.06032) with arbitrary padding, including all zero exponents. The full symmetric conjecture for unrestricted supports is outside this result.

[English paper](output/pdf/SymmetricFour.pdf) · [LaTeX](paper/SymmetricFour.tex) · [中文证明](PROOF.zh.md) · [Prior art](PRIOR_ART.md) · [Lean proof](SymmetricFour.lean) · [Axiom output](logs/axioms.log)

## The proof

The main lemma allows any number of labeled weights $B_i$ in $[s+1,s+4]$ with arbitrary repetitions, and degrees $A_i=C-B_i$ for $C\ge 2s+6$. In the shifted family, set $C=m+2s+5$ and reverse the numerator. This pairs every factor with its complement.

Polynomiality supplies inequalities counting multiples of each positive integer. Fix a subset of labels. Call a selected weight missing if its complement cannot be generated additively by the selected weights. If distinct missing weights never divide the same numerator degree, their targets can be counted separately. Otherwise let $x<y$ share a target, and put $g=\gcd(x,y)$. Two applications of a two-generator bound show that every numerator multiple of $g$ is represented at a label outside the subset. The span of three precludes a third distinct missing weight. One count at $g$ therefore suffices. The [weighted complete-intersection criterion](https://arxiv.org/pdf/2603.22226) turns the subset counts into coefficientwise positivity.

## Lean statement

```lean
theorem symmetric_four (s m a b : ℕ) (hm : 0 < m) (F : ℤ[X])
    (hF : product4 s a b * F = product4 (m+s) a b) :
    ∀ k : ℕ, 0 ≤ F.coeff k
```

The namespace is `SymmetricFour`. Each factor in [product4](SymmetricFour/Pack.lean) lies in the integer polynomial ring and has constant coefficient 1. Thus the identity is equivalent to the polynomiality premise with quotient $F$. [Audit.lean](Audit.lean) expands all eight factors without using `product4` in the statement and checks this version as well. The stronger theorem is `SymmetricFour.complementary_four`.

## Reproduction

Lean and Mathlib are pinned to **v4.33.1**. The [manifest](lake-manifest.json) fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and pins the transitive dependencies. Run in the repository root with Git, Lean and Lake available. Elan reads [lean-toolchain](lean-toolchain). The cache command is for a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --verbose SymmetricFour
```

Alternatively, after fetching the cache, run `python scripts/verify.py` with Python 3.10 or later. It checks the versions, scans the proof files for prohibited declarations and proof escapes, runs the build, verifies the printed dependencies and replays the project modules with Lean's kernel. It writes fresh logs to `logs/`. The script defaults to two Lean worker threads. Kernel replay checks each project module against its imports. It does not rebuild all of Mathlib from source.

The recorded build used a Windows x86-64 toolchain with a fresh project build directory and cached Mathlib dependencies. On the original Windows workspace, the local installation can be added to the current PowerShell process with the following command if Elan is unavailable.

```powershell
$env:Path = (Resolve-Path -LiteralPath '.tools/lean-4.33.1-windows/bin').Path + ';' + $env:Path
```

The portable archive omits the local toolchain and dependency cache.

| Evidence | Contents |
|---|---|
| [Build log](logs/build.log) | Versions, source hashes, compilation and exit codes |
| [Axiom audit](logs/axioms.log) | Printed product, both theorem statements and ten dependency checks |
| [Kernel log](logs/kernel.log) | Project declarations replayed by Lean's bundled checker |
| [Mathematical review](research/math-review.md) | Inequalities, repeated labels, boundary cases and independent calculations |
| [Formal review](research/lean-review.md) | Quantifiers, coefficient rings, provenance and source hashes |

The final theorem prints

```text
'SymmetricFour.symmetric_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source map

| File | Role |
|---|---|
| [Pack](SymmetricFour/Pack.lean) | Four blocks of actual labels and the reflected numerator |
| [Counts](SymmetricFour/Counts.lean) | Multiplicity of primitive roots of unity |
| [Coins](SymmetricFour/Coins.lean) | Two-generator bound via the generalized Chinese remainder theorem |
| [Window](SymmetricFour/Window.lean) | Missing complements, shared targets and the width bound |
| [Hall](SymmetricFour/Hall.lean) | The subset inequality with multiplicities |
| [GLY](SymmetricFour/GLY.lean) | Existing formal proof of the general positivity criterion |
| [Main module](SymmetricFour.lean) | Conversion of monoid membership, rational coefficient transfer and both conclusions |

## Experiments and typesetting

```sh
python scripts/check.py
python scripts/review_check.py
tectonic --outdir output/pdf paper/SymmetricFour.tex
```

Both Python programs use only the standard library. The first checks divisibility counts, expands the quotient and reconstructs the numerator. The second uses descending polynomial division, graph reachability and augmenting paths. They agree on 9,739 polynomial cases and 3,660,499 coefficients across 67,200 tuples. Compare the [first output](logs/experiments.txt), [second output](logs/review_check.txt) and [fresh replay](logs/experiment-replay.log). No finite check enters the Lean proof.

The [typesetting log](logs/latex.log) records the exact Tectonic invocation. For Windows installations missing a default Fontconfig file, set `$env:FONTCONFIG_FILE = (Resolve-Path -LiteralPath scripts/windows-fonts.conf).Path` before running Tectonic.

## Portable archive

The distributed ZIP contains a single directory with a SHA256SUMS file. Run `python scripts/package.py` to rebuild it from a verified checkout. The script checks the source hashes in the build log, audit and replay status, and agreement of the coefficient digests. It reads every compressed entry back and compares its bytes to the source. Text-mode Git checkouts can change line endings. Regenerating the audit logs records the exact checkout being packaged.

## Provenance and status

The project includes the M4A–M4C portion of [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/2b115ae3182763768256eaff166242f366e899b4/proofs/arxiv-2502.06032.lean#L4479-L6528), contributed by @PrimordialAA. Its [Apache 2.0 license](third_party/open-math-agents/LICENSE), [NOTICE](third_party/open-math-agents/NOTICE) and [extraction record](third_party/open-math-agents/README.md) accompany the code.

OpenAI Codex agents carried out the literature search, developed the short-interval proof, implemented the project and performed internal checks. [The prior-art report](PRIOR_ART.md) distinguishes the proposed contribution from the existing criterion and related partial results. No directly covering proof was found in the recorded searches. Priority is provisional and no independent human peer review is claimed.


