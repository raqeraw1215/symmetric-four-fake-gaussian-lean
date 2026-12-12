# Adversarial mathematical review

Reviewed on 11 December 2026 (Pacific time) by a separate Codex agent in the same session. I inspected the source of Coins, Counts, Pack, Window, Hall, the GLY interface and the top-level theorem. I reconstructed the argument below from the hypotheses and checked where a false strengthening would break it. I wrote the coins lemma and both experiment implementations, so those parts received a second derivation or a separate algorithm from the same agent. This is internal AI review. The separate project build and axiom logs document Lean verification.

**Finding.** I found no missing hypothesis, counterexample or gap in the mathematical argument. The only novelty assessment justified by the searches is that no directly covering paper or proof was located. The main step is the passage from divisibility counts to all additive subset counts for a short interval of complementary degrees.

## 1. Exact statement and arithmetic checks

* In Pack, the four blocks of denominator indices have lengths $a,b,b,a$. The paired numerator blocks have degrees $m+s+4,m+s+3,m+s+2,m+s+1$ in that order. Reordering by value gives exactly the requested numerator. The common sum is $C=m+2s+5$. Its lower bound $C\ge2s+6$ follows even for $m=1$. Empty blocks do not change either product.
* Each factor $1-X^d$ has constant coefficient one because all degrees are positive. The denominator is nonzero even when every block is empty. Thus an integer polynomial $F$ satisfying $DF=N$ is precisely the rational quotient when that quotient belongs to $\mathbb Z[X]$. There is no universal-polynomiality assumption over other shifts. The hypotheses admit examples, including $F=1$ for $a=b=0$ and the nonconstant examples below.
* For the general complementary statement $s+1\le B_i\le s+4$, $A_i=C-B_i$ gives $A_i\ge s+2>0$. For every $d>0$ a primitive complex $d$th root $\zeta$ vanishes on $1-X^u$ exactly when $d\mid u$. Then the derivative is $-u\zeta^{u-1}\ne0$. This includes $d=1$. The numerator stays nonzero after coefficient extension to $\mathbb C$ by evaluation at zero. The multiplicity of a product is additive here, hence
  $$\#\{i:d\mid B_i\}\le \#\{i:d\mid A_i\}.$$
  Counts uses the whole indexed list on each side, retaining repeated degrees. None of the binomial subtractions takes place in the natural numbers.

## 2. The two-generator bound

Given $x,y>0$, a positive common multiple $M$ and $t\ge0$ divisible by $\gcd(x,y)$, the congruences $r\equiv0\bmod x$ and $r\equiv t\bmod y$ admit a solution with $0\le r<\operatorname{lcm}(x,y)\le M$. Because $M-r$ is a positive multiple of $x$, we have $r\le M-x$. If $M<t+x+y$, this yields $r<t+y$. A value $r>t$ would imply $r-t\ge y$, a contradiction. Thus $t=r+(t-r)$ is a nonnegative combination of $x,y$. Neither relative primality nor minimality of $M$ is required. Strictness matters, for example $x=2,y=3,M=6,t=1$ gives equality at the bound and fails representability.

## 3. Missing complements and collisions

Let $I$ be any subset of indices and let $G$ be an additive submonoid containing $\{B_i:i\in I\}$. Define $P=\{i:A_i\in G\}$ and $D=I\setminus P$. We must find $|D|$ usable indices in $P\setminus I$. The stronger criterion used in Window calls $h$ usable if $A_h\in G$ and $B_h\notin G$. Such an $h$ cannot be in $I$. This distinction is essential when some weight occurs many times.

1. Each missing index $i\in D$ has at least one target $h$ with $x=B_i\mid A_h$ by the count at $x$. Every target is usable. Indeed $A_h=kx$ with $k\ge1$, so $A_h\in G$ and $A_i=(k-1)x+B_h$. Membership of $B_h$ in $G$ would contradict $A_i\notin G$.
2. If the targets for distinct missing **values** are disjoint, the count at each $x$ covers the whole fiber of $D$ over $x$ because every occurrence of $x$ is a multiple of $x$. Summing over distinct values never double-counts a target. Applying this argument to individual occurrences would be invalid.
3. Otherwise let distinct missing weights $x<y$ share $M=A_h$, and put $g=\gcd(x,y)$. If $g=1$, the two-generator bound represents $A_i=C-x$ since $A_i+x+y=C+y>M$. Thus $g\ge2$. As $g$ divides $x$ and $y-x$, one has $x\ge2$, $y-x\ge2$, $y\ge4$ and $x\le s+2$.
4. For any $k$ with $g\mid A_k$, the spread of the four positions gives $M-A_k=B_k-B_h\le3<y$. The two-generator bound first represents $A_k$. To rule out counting an internal occurrence, also apply it to $t=A_k-x$. This difference is nonnegative since $A_k\ge s+2\ge x$, and $g\mid t$. The same strict inequality gives $M<A_k+y=t+x+y$. If $B_k$ belonged to $G$, then $A_i=t+B_k$ would belong to $G$. This checks both the strict bound and the natural subtraction used in the collision step.
5. A third distinct missing weight would leave at most one possible **value** for any external weight in the four-position interval, even though many external indices might share this value. The third weight has a target by step 1. Its external weight must equal $B_h$, hence its target degree equals $M$. All three missing values would then be pairwise separated by at least two by step 3, requiring spread at least four. The available spread is three. Therefore every missing weight is $x$ or $y$.
6. Every index in $D$ now has weight divisible by $g$. The count at $g$ supplies at least $|D|$ numerator occurrences divisible by $g$, all usable by step 4. In either branch $|I\setminus P|\le|P\setminus I|$. Adding $|I\cap P|$ proves $|I|\le|P|$.

The limiting cases $y=4$ and $A_k=x$ are harmless. In the former case the spread bound is still strict. In the latter, zero belongs to every additive submonoid. The argument covers $s=0$, $m=1$, either zero multiplicity, a single missing value, and an empty missing set. It uses four available positions only in the inequalities and the third-value argument. It never bounds the number of occurrences by four.

## 4. From the subset count to coefficient signs

For GLY take $G$ to be the additive closure of the image of $I$ under $B$. Each element has a finitely supported expression as a sum of nonnegative multiples of these weights, by induction from zero, generators and addition. The top-level lemma as_finsupp needs only this direction. Repeated occurrences are preserved in the outer count after applying this implication.

I checked [Gatzweiler, Levicán-Santibáñez and Yoshida, Propositions 3.3 and 3.6](https://arxiv.org/html/2603.22226v1). For equal positive list lengths the subset condition gives a homogeneous regular sequence for the weighted polynomial ring, and its quotient Hilbert series gives nonnegative coefficients. The extra geometric conditions in their Proposition 3.5 concern unequal lengths. They are unnecessary here. Multiplicities are allowed in both lists. The Lean interface M4C.gly_positivity takes positive degrees on the same finite index type, the condition on every nonempty subset and an identity over $\mathbb Q[X]$. The identity follows by extending the integer coefficients to rationals and commuting the factors. Mapping a coefficient into $\mathbb Q$ reflects its sign.

At $r=0$ the theorem statement of M4C.gly_positivity has no nonemptiness premise on the ambient index type. Positivity of the degrees and the conditional subset premises hold vacuously. The input polynomial identity becomes $P\cdot1=1$, which independently forces $P=1$. Thus the empty case is valid even without a geometric interpretation in dimension minus one. This review checks the criterion and its application. The Lean implementation of that criterion is separately subject to the project build and axiom audit.

## 5. Computation and independent replay

The primary implementation counts cyclotomic factors through the largest denominator degree and expands by ascending series division. Larger cyclotomic indices have denominator multiplicity zero. Exact reconstruction checks coefficients through the full numerator degree. Testing all nonempty subsets of the distinct supported values, taking every repetition of each chosen value, suffices because this maximizes demand with fixed generated monoid.

The [second implementation](../scripts/review_check.py) uses a different acceptance test. It rejects a tuple if divisibility already fails at $q=2$, then performs descending sparse integer long division and requires zero remainder. The denominator is monic because there are $2a+2b$ occurrences. The empty product also has leading coefficient one. Graph reachability computes semigroup membership by adding one generator per step. An augmenting-path matching routine, independent of the subset checks, tests ordinary divisibility matching. The checker refuses to run with Python assertions disabled.

Actual commands from the project root, in PowerShell, with Python 3.11.0. Each ran separately and returned exit code 0.

~~~powershell
python scripts/check.py | Tee-Object -FilePath logs/experiments.txt
python scripts/review_check.py | Tee-Object -FilePath logs/review_check.txt
~~~

The [first log](../logs/experiments.txt) and [second log](../logs/review_check.txt) agree on 9,739 polynomial cases out of 67,200, on 3,660,499 coefficients and on 56,229 nonempty saturated subsets. There were 3,166 polynomial cases with no direct divisibility matching. The SHA-256 of the ordered case and coefficient data was identical in both runs.

~~~text
23398604181d22254b0b7f597955c3f2902b79bcbf5113ab1e4e67ffe73d0d32
~~~

Two targeted checks probe different issues.

* At $(s,m,a,b)=(2,20,1,2)$, the missing weights $3,6$ have complements $26,23$ outside their monoid. The two occurrences of $24$ are common targets, each having external weight $5$. The quotient has degree 120 and maximum coefficient 686. This example exercises the gcd-three collision branch.
* At $(8,99,1,2)$, two denominator occurrences of distinct values $9,12$ have only one direct neighbor, $108$. The generated monoid also contains $111=3\cdot9+7\cdot12$. The sorted GLY Theorem 3.9 bound fails since $2\cdot12\lfloor11/2\rfloor-9=111$ is at least the smallest numerator degree $108$. The example illustrates why a general matching assumption or this large-degree bound would leave cases untreated. It does not by itself exclude all alternative factorizations.

## 6. Additional check for earlier sufficient theorems

I searched for alternative formulations with “weight systems”, “Hertling”, “Kouchnirenko”, “Ivlev”, “GCD”, “C2”, “isolated quasihomogeneous singularities”, “four distinct”, “consecutive”, “polynomiality” and “nonnegative coefficients”. [Hertling and Mase, Sections 5 and 6](https://link.springer.com/article/10.1007/s10801-022-01138-x) give a useful interpretation. Their integer weight system corresponds here to $(B_1,\ldots,B_r;C)$. Their divisibility condition $\overline{(C2)}$ follows from polynomiality, and the additive condition $(C2)$ yields positivity. In particular, the gcd count in Section 3 above is part of that established framework. Remark 6.9 discusses equivalence in small dimension through three and failures in dimension four for unrestricted weights. Its dimension counts all occurrences. Their finite computations for four occurrences impose a degree bound. I did not find a proof there that permits an unlimited number of occurrences in the present short interval.

The large-degree test and separate divisibility test of GLY fail on the second example above. The unweighted interval theorems address single occurrences. Newton's claimed symmetric length bound includes padding. No earlier theorem located in the searches supplies the entire missing implication for all four parameters without further mathematical argument. See [the literature search](literature.md) and [the forum and archive search](forums.md) for scope and limitations.

