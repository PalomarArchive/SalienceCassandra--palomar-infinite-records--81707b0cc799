# Elastic Mathematics
## Infinite observational equivalence, arithmetic rigidity and reconstruction under changes of scale

**Cassandra Gustafson** · Arithmetic combinatorics · Lean 4.37.1 · Apache-2.0

At seven, positions 2 and 3 give the same seven digits in order, and the pattern repeats forever. Each row visits every residue. Yet multiplying the sampling index by seven gives 5 at one position and 2 at the other. What determines whether this phenomenon occurs, and which operations recover the position?

This project compares 19 results in one configuration. The full [research manuscript](Elastic-Mathematics-PALOMAR-243.pdf) gives the motivating example on page 131, the classification and inverse experiment on pages 132–143, and the connection with the original observation problem on page 235. The [statement file](Challenge.lean) is the formal scope of this submission. The [proof file](Solution.lean) and the local Lean modules supply its proofs. The manuscript's historical interpretations, earlier research programs and other chapters do not enter the claim of verification.

### The arithmetic question

Write $S(n,k)$ for a Stirling number of the second kind. For a prime $p$ set

$$
c=\left\lfloor\frac{\max(p-3,0)}{2}\right\rfloor,
\qquad k=p(p^3+cp^2-p-1)+1,\qquad A_k(n)=S(n+k-1,k).
$$

The position is an integer $1\le t<p$. Its record is a function on all nonnegative turns, with values in the residue ring modulo $p^3$.

$$
R_p(t)(j)=A_k((t+(p-1)j)p^3)\pmod {p^3},\qquad j\ge0.
$$

Two records agree if they agree at every aligned turn starting at zero. The comparison retains order and the time origin. Equality of the unreduced Stirling numbers is a different question.

**Why this sampling rule?** The earlier multiplier calculation in §§7S21–7S26 tests divisibility of a difference between samples at $mp^3$ and $mp^4$. Writing every positive $m$ uniquely as $t+(p-1)j$ produces the positions in this project. The family satisfies $k+p-1=p^2(p(p+c)-1)$, so adjoining the last $p-1$ factors of the Stirling generating function completes a block. The positions, column and second scale thus arise from the same divisibility calculation. The question here is how much of the position survives that calculation.

### From infinitely many turns to one integer

For $p\ge5$ each residue is a multiple of $p^2$. Its representative in $[0,p^3)$ divided by $p^2$ is the third digit $W_p(t,j)$. The digit formula is

$$
 W_p(t,j)=(1+j)\lambda_p(t)\quad\text{in }\mathbb F_p,
 \qquad \lambda_p(1)=0,\qquad
 \lambda_p(t)=-c\binom{c+t}{c}/t^2\quad(2\le t<p).
$$

Positions $2,\ldots,(p+1)/2$ are called live. Each of these rows visits the entire field over a period. Every other row vanishes identically. A single comparison of the first residues decides equality of the entire records, even for the small-prime conventions below. For $p\ge5$ and $2\le a<b<p$ set

$$
 C_n=\frac{1}{n+1}\binom{2n}{n},\qquad
 \Delta(a,b)=4^{b-a}b^2 C_{a-1}-a^2 C_{b-1}.
$$

The two records coincide exactly when $p\mid\Delta(a,b)$. The common record is nonzero precisely when the pair also satisfies $2b\le p+1$. For $a=1$ the rule is instead $p\le c+b$. At two there is one position. At three the two positions have the same zero record. These cases use the same natural-number definition of the column, giving 11 and 70.

The key identity is $4^t\binom{c+t}{c}\equiv -2C_{t-1}\pmod p$. Both sides satisfy the same first-order recurrence up to $t=p-1$. The proof of positivity in [RowsCatalan.lean](RowsCatalan.lean) justifies using natural subtraction for the gap. In particular, $\Delta(2,3)=28$. The pair at seven cannot recur at a different admissible prime.

### Structure of the coincidence classes

For a live starting point $x$ and an ordinary spacing $1\le h<p$ with $x+h<p$, agreement is equivalent to a polynomial equation over the field.

$$
 (x+h)^2\prod_{i=1}^h(x+i)-x^2\prod_{i=1}^h(x+c+i)=0.
$$

The leading terms cancel and the constant term is $h^2h!\ne0$. This gives at most $h+1$ equal pairs in total at this spacing. At spacing one, the equivalent test is $p\mid 7x^2+6x+2$. Two consecutive roots force $p\mid69$. The only live triple occurs at 4, 5, 6 for $p=23$, and four consecutive equal live records are impossible. These tests do not wrap across the last position.

The same spacing bound constrains the number of positions that can share a record. If a subset $S$ of live positions gives a single record, then $2|S|+2\le3H^2+H$ for every integer $1\le H\le p$ with $p\le H^3$. If $K$ counts distinct records on the live interval, then $p+3\le8K^2+8K$. The proofs count repeated occurrences inside blocks. The second bound uses the fact that all classes share the same budget of pairs at each distance.

### Changing the observation

Write $V_p(t,j)$ for the digit when the input to $A_k$ is multiplied by $p$ with the column and modulus unchanged. The new turn is $t+pj$, hence $V_p(t,j)=(1+t)\lambda_p(t)$. A live position is recovered as $V_p(t,j)/W_p(t,0)-1$ in the field. More generally, among two distinct positions with identical nonzero records, scaling the input by $1+(p-1)d$ separates them at every common turn exactly when $p\nmid d$.

A fixed additional operation can recover the silent positions. For $0\le r<p-1$, rotate around $1,\ldots,p-1$ by $r$ steps. First read $W_p(t,0)$. On a nonzero reading, take the scaled reading at $t$. On zero, take both readings at the rotated position and undo the rotation if it is live. Lean encodes the branch taking two readings with a zero middle coordinate. The rotation and scale are applied to the source. An observer with only a copy of the first record cannot distinguish two positions giving that record.

Exactly $|r-(p-1)/2|$ positions are silent at both sites. A single such position is identifiable by elimination. Consequently the specified experiment is injective exactly at the half-turn and its two neighboring rotations. At a half-turn a decoder exists on the range of the experiment. This gives sufficiency for this protocol, without claiming optimality among arbitrary instruments.

### A finite question with a sharp endpoint

Among primes from 5 through 997 the only ones with no equal pair of nonzero records are 5 and 11. In all other cases some equal pair occurs by position 79. At 857 the pair 52 and 79 agrees, and every pair strictly below 79 differs. [RowsCensus.lean](RowsCensus.lean) verifies the finite certificate and the negative cases using kernel computation. The upper endpoint 997 applies only to this census. The classification of a given pair has no upper prime bound. Whether all primes above eleven admit a nonzero match is left unresolved here.

### Research context

The motivating question for a specialist in arithmetic combinatorics is when two aligned subsequences of a familiar integer sequence can agree forever, even though each traverses a full set of digits. A period of the underlying column gives a finite comparison in principle. It does not by itself identify the coincident positions, give a prime-independent test for a fixed pair, or bound the size of a coincidence class. The fixed-spacing argument uses the binomial recurrence to control all classes at once.

The column shift comes from work on realizability of Stirling sequences. [Miska and Ward](https://doi.org/10.4064/aa210309-9-8) study Stirling numbers as periodic-point counts. [Byszewski, Graff and Ward, Theorem 4.18](https://doi.org/10.1112/blms.12531) describe the shifted columns and the multiplier question. [Kwong](https://www.fq.math.ca/Scanned/27-3/kwong.pdf) studies minimum periods of whole columns. [Garaev, Luca and Shparlinski](https://doi.org/10.1016/j.jcta.2005.08.003) treat Catalan and related sequences in residue classes. Here the Catalan value carries a position-dependent weight on a restricted interval. These references locate the questions in the literature. Historical priority is unassessed.

### Reading the formalization

All compared declarations have prefix `Palomar.InfiniteRecords.`. The table gives their short names and the proof modules that supply them.

| Manuscript | Compared statements | Main proof files |
|---|---|---|
| §§7S25, 7S29 | `digit_formula`, `one_turn_suffices` | RowsScale, RowsAll |
| §§7S29–30, 7S33 | `all_primes`, `informative_pair`, `seven_only` | Rows, RowsSmall, RowsTwo, RowsCatalan, RowsAll |
| §7S31 | `adjacent_iff`, `triple_iff`, `no_four` | RowsAdjacent |
| §§7S34–36 | `equal_at_distance`, `multiplicity`, `diversity` | RowsSpacing, RowsSize, RowsPacking, RowsMultiplicity |
| §§7S32, 7S39 | `decode_scale`, `dilation_test` | RowsScale, RowsDilation |
| §7S40 | `blind_count`, `rotation_test`, `complete_recovery` | RowsRotation, RowsBlind, RowsRecovery |
| §7S37 | `census`, `witness79`, `lowest857` | RowsCensus |

**Where the formula comes from.** Start at `complete_samples` in [ShortConclusion.lean](ShortConclusion.lean). The column generating function in [ShortSeries.lean](ShortSeries.lean) comes from the Stirling recurrence. A denominator block calculation and short tail lead to a coefficient extraction modulo the cube. [ShortResidueLaw.lean](ShortResidueLaw.lean) handles the special cancellation at position one and derives the remaining binomial coefficients. [Rows.lean](Rows.lean) proves `encoded` for the full residue. [RowsScale.lean](RowsScale.lean) identifies its extracted digit and proves `digit_stream`. These intermediate results explain why comparing digits suffices.

**Scope.** The solution starts with Mathlib's `Nat.stirlingSecond`. Equalities of records are equalities of functions. The statement file imports Mathlib alone. The solution brings in all the local proof sources used by the results. It never imports the Challenge. All definitions in the Challenge have explicit bodies. Its 19 intentional `sorry` statements are the questions Comparator asks. The proof modules contain no such admissions. Supplementary results, including the shifted clocks in RowsContrast and the concrete examples in RowsExamples, are outside the 19 named comparisons.

### Reproduction

Use the Lean toolchain pinned in [lean-toolchain](lean-toolchain) and the exact dependencies in [lake-manifest.json](lake-manifest.json). To build the code in one checkout, run the following from its root. Fetching the Mathlib cache is an optional speedup.

```sh
lake exe cache get
lake build
```

To reproduce the statement comparison on a supported Linux system, start from a second clean checkout without a .lake directory and run as an unprivileged user with Bubblewrap available.

```sh
lake comparator --config comparator.json --json
```

Lean emits the expected statement-hole warnings when building Challenge alone. A successful build alone does not certify the submission. Comparator must match all selected types and check the corresponding solution proofs against the permitted axioms. The registry also performs its own review.

### Provenance and authorship

Cassandra Gustafson proposed the research questions, directed the investigation and developed the observation framework. ChatGPT and Codex assisted with the mathematical arguments, proof generation, checking, writing and packaging. The exact automation disclosures, known limits and mapping to the original manuscript are in [formalization.yaml](formalization.yaml).

The submission carries the proofs needed for these results from the 243-page edition. It ports them to explicit Lean modules, retains the two prerequisites from ShortConclusion and the column definitions from StirlingFamily, preserves the original decoder criterion, and avoids importing unrelated parts of the earlier development. The accompanying manuscript is preserved in full. Its count of 2,059 registered declarations refers to its separate research archive. This project is self-contained apart from the pinned Lean and Mathlib dependencies.

[Apache License 2.0](LICENSE)
