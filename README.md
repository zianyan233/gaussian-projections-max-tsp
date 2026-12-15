# Gaussian projections of maximum Euclidean tours

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25236043.svg)](https://doi.org/10.5281/zenodo.25236043)

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/TourBound.lean) · [Exact checks](verification/verify.py) · [Internal AI review](REVIEW.md)

**Yuanhongde Wang** · [zianyan233](https://github.com/zianyan233) · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · Independent preprint

**A Gaussian projection preserves the longest tour value within
$\sqrt{2}+\varepsilon$**, with a target dimension independent of the
number of points.

Let $T(P)$ be the maximum Euclidean Hamiltonian tour length of a fixed
finite list $P$ in $\mathbb R^d$. Let $G$ have $t$ rows and independent
$N(0,1/t)$ entries. For $0<\varepsilon,\delta<1$ and
$t\ge 1024\varepsilon^{-2}\log(6/\delta)$, with probability at least
$1-\delta$,

$$
 (1-\varepsilon/4) T(P)\ \le\ T(GP)\ \le\ (\sqrt{2}+\varepsilon)T(P).
$$

## Source conjecture

Jie Gao, Rajesh Jayaram, Benedikt Kolbe, Shay Sapir, Chris Schwiegelshohn,
Sandeep Silwal and Erik Waingarten, [*Randomized Dimensionality Reduction
for Euclidean Maximization and Diversity Measures*](https://proceedings.mlr.press/v267/gao25e.html),
ICML 2025, PMLR 267, pp. 18363–18385. The conjecture appears at the
start of [Appendix E](https://raw.githubusercontent.com/mlresearch/v267/main/assets/gao25e/gao25e.pdf#page=21).
Theorem E.1 gives factor $2+\varepsilon$. [TARGET.md](TARGET.md)
records the exact wording and literature search. [SOURCE.md](SOURCE.md)
links the two primary versions and states the scope.

## Why one tour is enough

Every projected tour is bounded by twice the sum of distances to the
image of a fixed geometric median. To make this useful, the proof
builds one long tour before projection. If $S(P)$ is the minimum sum
of distances to a center and $n=|P|\ge1$, the resulting estimate is

$$
                T(P)\ge \sqrt{2}(1-8/\sqrt n)S(P).
$$

Start with singleton paths. In each round, select one endpoint per path,
leaving a cheapest path idle if the count is odd. Balance the selected
directions at the current median. The [geometric matching theorem](https://arxiv.org/abs/2108.09795)
supplies long edges between the selected endpoints. Each edge joins
two different paths. Balancing bounds how much the remaining endpoints
can save by changing their median.

For $\sqrt n\,\varepsilon\ge32$ the geometric estimate and concentration
of the star length suffice. Below that cutoff a constant bound on
all pairwise expansions suffices. A fixed original maximizer controls
contraction in both regimes. The standard basis shows the leading
constant is sharp as the dimension increases independently of $n$.

## What was checked

| Artifact | Scope |
| --- | --- |
| [Paper](paper/main.pdf) | Complete proof for all fixed finite inputs, including repetitions. The conclusion compares the optima in the two spaces. |
| [Internal AI review](REVIEW.md) | Internal adversarial review. A randomized orientation argument rederives the geometric estimate, and a separate tail integral checks the probability bound. |
| [Lean](lean/TourBound.lean) · [axiom transcript](lean/Probe.log) | The endpoint selection, median movement, induction and final comparison. All seven reports list only the three standard axioms. |
| [Python](verification/verify.py) · [log](verification/verify.log) | Exact arithmetic, 7,984 possible path joins through seven paths, line and plane cases, simplex tours through 16,384 labels and exhaustive small projected tour comparisons. |

The Lean proof of [the path bound](lean/TourBound.lean#L73) works
with endpoint lists. Its inputs `Medians` and `Joins` express the
geometric-median data and the consequence of matching one end per
participating path. [The final comparison](lean/TourBound.lean#L78)
also assumes nonnegativity, the initial endpoint and optimal-value identities,
and the projection bounds for the fixed tour and the two size regimes.
It proves a symmetric factor comparison, not the concentration events.
The paper justifies these inputs, proves the probability estimates and
establishes sharpness.
The exact tests use no random sampling.

## Reproduce

Use Bash, Python 3.10+, Git, elan and pdfLaTeX. The [manifest](lean/lake-manifest.json)
pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` for Lean 4.33.1.
Run from the repository root.

~~~sh
set -o pipefail
python3 -B verification/verify.py | diff -u verification/verify.log -
(cd lean && lake exe cache get Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.Normed.Group.Basic Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr Mathlib.Tactic.Ring Mathlib.Tactic.Abel Mathlib.Tactic.NormNum)
bash lean/audit.sh
(cd paper && for pass in 1 2 3; do pdflatex -halt-on-error main.tex || exit 1; done)
~~~

The cache step speeds up a fresh build. The [audit](lean/audit.sh)
elaborates the two modules in order under Lean 4.33.1, with warnings
treated as errors, and checks all seven independent axiom reports.
The [paired-law core](lean/TourKernel.lean) imports normed-group
definitions instead of the inner-product-space library. The
[adapter](lean/TourBound.lean) supplies those laws from the Euclidean
inner product, preserving the original hypotheses. The Gaussian
probability argument and realization of the abstract inputs are in
the paper, not part of the Lean proof.

The archived [axiom transcript](lean/Probe.log) is from a fresh replay
with the pinned dependencies, which took 36.65 seconds across the
two source modules and probe, with a peak resident size of 1,375,984
KiB. Run `sha256sum -c SHA256SUMS` to check the distributed files.

AI assisted with the mathematical development, review, writing and
verification. This independent preprint has not been externally peer
reviewed or published at the source venue.

[Status](STATUS.md) · [Citation](CITATION.cff) · [MIT license](LICENSE)
