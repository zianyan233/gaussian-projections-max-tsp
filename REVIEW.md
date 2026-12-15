# Internal AI-assisted mathematical review

**Finding.** The two-sided value guarantee in Theorem 1 follows for every
fixed finite Euclidean input. These internal AI checks found no unresolved mathematical gap.
They used the separate derivations below and machine checks. There has been no external peer review.

## What would invalidate the answer?

* **Changing the question.** The [published Appendix E](https://raw.githubusercontent.com/mlresearch/v267/main/assets/gao25e/gao25e.pdf#page=21)
  states the belief before Theorem E.1. That theorem compares the two
  optimal values. The proof must control the maximum over tours chosen
  *after* observing the projection. Testing one fixed tour only handles
  contraction. The star bound applies to all tours at once. The proof
  requires neither low doubling dimension nor an even input size.
* **Conflating adjacent problems.** A claim that every input has a
  Tverberg cycle would suffice. No such claim is used. The only geometric
  matching input is [Pirahmad, Polyanskii and Vasilevskii, Theorem 3](https://arxiv.org/pdf/2108.09795),
  concerning distinct points of even cardinality in arbitrary dimension.
  Their open balls are enough for the non-strict angle inequality.
  The maximum over the finitely many matching lengths and the infimum
  over centers are both Lipschitz in the sum of the point displacements.
  This extends the scalar bound to coincident slots without requiring
  open balls of radius zero.
* **An unbounded exceptional set.** A confidence depending on the number
  of points would miss the intended result. With the displayed dimension
  the failure probability is at most the prescribed $\delta$ for every
  input size. The input is fixed before sampling. A single draw working
  simultaneously for all subsets of the ambient space would be a
  different quantifier and would fail for noninjective maps.

## Independent derivation of the geometric estimate

This check dispenses with the proof's greedy signs, the global swap and
the minimum-radius idle path. In fact the group retained for the next round
can cost **more** than its proportional share on some outcomes.

Let $m$ paths have total median cost $M$ on their $2m$ free slots. Write
$L$ for the greatest length of the *additional* edges in any cyclic
completion. Consider the deficit $M-\sqrt2 L$. When $m\le64$ the
bound $8M/\sqrt m$ holds just from $L\ge0$. Suppose $m>64$.

Independently of the endpoint geometry, let one uniformly chosen path
sit out if $m$ is odd. Select a fair random end of each participating
path independently. Call the selected list $A$ and its complement $B$.
Write $q=\lceil m/2\rceil$ and $r=2(m-q)$. A perfect matching of $A$
of length at least $S(A)/\sqrt2$ joins different components in pairs.
A cyclic order of the resulting $q$ paths expands to a cyclic order of
the old paths by retaining each matched edge, reversing both constituent
paths when a merged path is reversed. The unused slots are exactly $B$.
Thus for **each** realized selection the induction hypothesis implies

$$
 M-\sqrt2 L\le M-S(A)-S(B)+8 S(B)/\sqrt q .
$$

Here $L$ is the same optimum on the left for every selection. There is no
interchange of an expectation with an optimized random tour.

Translate a median to zero. Choose supporting vectors $u_i$ of norm at
most one summing to zero as in (1). The zero-distance case is valid
because the right derivative in the direction of the sum $v$ of the
nonzero directions gives $k\|v\|-\|v\|^2\ge0$ when $k$ slots are zero.
For either group $F$ let $R_F$ be its radial sum and $U_F$ its sum of
supports. At a new center $z$, the two lower bounds on the group's cost
are $R_F-\|U_F\|\|z\|$ and $|F|\|z\|-R_F$. Take a convex
combination with weights $|F|$ and $\|U_F\|$, normalized by their sum.
The center term cancels, giving

$$
 S(F)\ge R_F\frac{|F|-\|U_F\|}{|F|+\|U_F\|}.
$$

Conditional on the idle slots $W$, the random vector $U_A$ is
$-U_W/2$ plus a sum of independent fair signed half-differences of
support vectors. Cross terms have mean zero. There are $r$ such
differences, each of norm at most one after halving. Hence

$$
 \mathbb E(\|U_A\|^2\mid W)
 \le \|U_W\|^2/4+r\le m.
$$

In the even case $W$ is empty. In the odd case there are two idle
slots and $r=m-1$. Since $U_B=-U_A$, both groups have size at least
$m-1$ and $R_A+R_B=M$, the expected combined saving is at most
$2\sqrt m M/(m-1)$. This calculation tolerates arbitrary dependence
between the radii and the support imbalance. Also each slot has
probability $q/m$ to remain, so $\mathbb E S(B)\le\mathbb E R_B=qM/m$.
Taking expectations now bounds the deficit by

$$
 \frac M{\sqrt m}\left(\frac{2m}{m-1}+8\sqrt{q/m}\right)
 \le \frac M{\sqrt m}\left(\frac{65}{32}+\frac{40}{7}\right)
 < \frac{8 M}{\sqrt m}
$$

when $M>0$. At $M=0$ the weak bound is immediate. This proves the
same induction by a different selection rule. Starting with singletons
doubles the star cost while contributing zero old edge length, so
the resulting tour bound has leading factor $\sqrt2$.

## Attacks on the deterministic construction

1. **Cycles during the matching.** Choosing both ends of any path could
   create a closed subtour. With one end per participating path the
   quotient graph of the new edges is a matching, even with zero-length
   edges. Distinct slots on a singleton denote two incidences of its
   vertex. Exactly one free incidence survives a join.
2. **Median at a data point and very large radii.** The assigned vectors
   at coincident points can have norm less than one. Both the greedy
   bound and the support inequality only use an upper bound of one.
   Swapping the orientation of *every* path changes the sign of the
   discrepancy and keeps its norm unchanged. The idle pair costs at
   most $M/m$ in the odd case. These facts bound the actual residual
   cost, including any outlier, by $qM/m$.
3. **A different pairing of the residual slots.** The induction bound
   holds for every pairing into paths, however poor the residual
   geometry, because it only uses their current median cost and count.
   No previous matching length is charged twice. A final closing edge
   is counted even for two labels.
4. **Constants.** The per-round loss is at most $2/(\sqrt m-1)$ of $M$.
   At $m\ge64$ this is at most $16/(7\sqrt m)$. Also
   $q/m\le65/128<25/49$ and $16/7+8(5/7)=8$.
   The theorem is allowed to be vacuous for $n\le64$. The projection
   argument never calls this bound in that range.

## Independent probability check

A separate calculation avoids Jensen's inequality for the exponential
moment. The Gaussian integral gives $\mathbb E e^{s t Z^2}=(1-2s)^{-t/2}$
for the length ratio $Z$ of a fixed nonzero vector and $s<1/2$.
For a lower tail the optimizing $s$ is negative, so the exponential
is decreasing and the direction of the event reverses. For either
tail the rate used in the paper is valid because
$b^2-1-2\log b-(b-1)^2=2(b-1-\log b)\ge0$.

For any fixed family use weights proportional to original lengths,
omitting zeros. Write $H_i=|Z_i-1|$. If the weighted length ratio
misses $1$ by more than $a$, the weighted mean of $(H_i-a/2)_+$
exceeds $a/2$. Each term has expectation at most

$$
 \int_{a/2}^\infty 2e^{-tx^2/2}\,dx
 \le \frac{4}{ta}e^{-ta^2/8}.
$$

Markov's inequality bounds failure by $8e^{-ta^2/8}/(ta^2)$.
At $a=\varepsilon/4$ the hypothesis gives
$ta^2\ge 64\log(6/\delta)$, more than sufficient for $\delta/2$.
No independence between columns used in different displacements is
needed. Zero total length makes the event deterministic.

* A fixed maximizing tour supplies the lower bound. For the upper
  bound at large $n$ the fixed vectors are displacements from the
  original median. Its image need not be optimal. Summing the two
  endpoint radii for every edge charges each radius twice.
* The cutoff $\sqrt n\varepsilon=32$ belongs to the large regime.
  The extra factor beyond $\sqrt2$ is at most
  $2\sqrt2 a/(1-a)\le\varepsilon$. Also
  $(1-a)(\sqrt2+\varepsilon)>1$.
* Below the cutoff, $n^2<2^{20}\varepsilon^{-4}$. The one-sided
  threshold $5/4$ costs $e^{-t/32}$ per pair. Taking logarithms
  gives the claimed $\delta/2$ bound using
  $\log(1/\varepsilon)\le\varepsilon^{-2}$,
  $\log(6/\delta)>1$ and $\log(6/\delta)>\log(2/\delta)$.
  Either regime leaves room for the lower-tail event.

## Sharpness and verification boundary

For a fixed mesh and cube the unmatched counts inside the cube are
sublinear almost surely by finitely many strong laws. There are at
most a fixed number of path endpoints. The omitted points outside the
cube need no diameter bound since their insertion adds nonnegative
edges between open paths. Use the countable intersection of the
probability-one events for integer cubes and reciprocal meshes.
Monotone convergence then recovers the full first moment. The order
of limits is first $n$ and then $t$. This establishes the leading
constant for dimensions growing independently of $n$. It implies no
optimality claim for the coefficient 1024 or for the dimension order.

Lean's two hypotheses have concrete interpretations. For any slot list,
translate every label by its median to produce the data in
`Medians`. The supporting directions may be chosen consistently for
identical labels, including a label repeated at the median. For any
list of ordered endpoint pairs, define `J` to be $\sqrt2$ times the
best total length of links between cyclically ordered oriented pairs,
zero for an empty list. Joining matched pairs as above gives `Joins`
for all such lists, including the cases of zero active paths or
repeated labels. Singleton initialization then gives the two identities
in `projection_core`. The formal hypotheses on projected costs are
provided by the probability argument. The two-module formal source was cold checked with Lean 4.33.1; the
separate [probe transcript](lean/Probe.log) reports all seven
dependencies. No additional kernel replayer was used for this receipt.

The exact tests supplement the argument and make no empirical
inference about Gaussian probabilities. In particular, the path test
enumerates every idle choice, orientation and perfect matching through
seven paths. For each of 7,984 joins it checks the unused slots and
compares the matching gain plus optimal residual completion to the
original optimum using a separate subset recursion. Arbitrary symmetric
integer edge scores test the expansion argument without relying on
the triangle inequality.

**Disposition.** Accept the mathematical argument for the quoted
ICML conjecture. No unresolved proof obligation was found in this audit.
