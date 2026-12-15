# Problem source

Jie Gao, Rajesh Jayaram, Benedikt Kolbe, Shay Sapir, Chris
Schwiegelshohn, Sandeep Silwal and Erik Waingarten,
[*Randomized Dimensionality Reduction for Euclidean Maximization and Diversity
Measures*](https://proceedings.mlr.press/v267/gao25e.html), ICML 2025,
PMLR 267, pp. 18363–18385.

The [published PDF, Appendix E, p. 21 (volume p. 18383)](https://raw.githubusercontent.com/mlresearch/v267/main/assets/gao25e/gao25e.pdf#page=21)
and [arXiv:2506.00165v1, Appendix E, p. 21](https://arxiv.org/pdf/2506.00165v1#page=21)
state the unnumbered conjecture in the first sentence, immediately
before Theorem E.1. For an input fixed before the Gaussian map is drawn,
the target is a `sqrt(2) + epsilon` comparison of the **optimal maximum
tour values**, not a lifting guarantee for individual projected tours.
Theorem E.1 gives a `2 + epsilon` comparison at confidence 2/3 with
target dimension depending on epsilon, not on the input size.

The paper here proves the conjectured optimal-value comparison at any
prescribed confidence. Its path construction uses
[Pirahmad, Polyanskii and Vasilevskii, Theorem 3](https://arxiv.org/pdf/2108.09795),
an all-dimensional matching result, not the still separate
all-dimensional Tverberg-cycle question. Gao et al.'s Theorem 3.5
already gives standard-basis sharpness; this paper includes a separate
fixed-target-dimension limit argument without making a priority claim
for the sharp leading constant.

## Search scope

Checked 15 December 2026: the source's arXiv record, proceedings and
OpenReview mirrors, public-paper searches for the exact title and
maximum-TSP/Gaussian projection phrases, GitHub repository search,
GitHub code search with the title and arXiv identifier, and open Zenodo
records. Searches found the original paper, adjacent results (for
example, planar Tverberg cycles and geometric-median coresets), and
a GitHub summary of the ICML paper, not an earlier proof of the
Appendix E conjecture. This is a bounded index search and does not
exclude unindexed or unpublished work.

[Exact target and literature context](TARGET.md).
