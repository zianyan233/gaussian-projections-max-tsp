# Locked target · 15 December 2026

Jie Gao, Rajesh Jayaram, Benedikt Kolbe, Shay Sapir, Chris Schwiegelshohn,
Sandeep Silwal and Erik Waingarten, [*Randomized Dimensionality Reduction
for Euclidean Maximization and Diversity Measures*](https://proceedings.mlr.press/v267/gao25e.html),
42nd International Conference on Machine Learning (ICML 2025),
PMLR **267**, 18363–18385, entry `pmlr-v267-gao25e`. [Proceedings PDF,
Appendix E, p. 21](https://raw.githubusercontent.com/mlresearch/v267/main/assets/gao25e/gao25e.pdf#page=21)
(volume p. 18383), first sentence before Theorem E.1, verbatim with the
formula typeset in TeX.

> We believe that maximum TSP behaves similarly to maximum matching, and a Gaussian JL map yields a $(\sqrt{2}+\varepsilon)$-approximation for maximum TSP with high probability.

This is an explicit unnumbered conjecture. The PDF was checked visually.
Its SHA-256 is `b91eaead5ed051c129ba013e6bf99dba5a3c0428fe6042137c783f3db200d1da`.

## Scope

Theorem E.1 compares the maximum Euclidean Hamiltonian tour **values** before
and after applying a matrix with independent normal entries of variance
$1/t$. It gets factor $2+\varepsilon$ with probability at least $2/3$
in $O(\varepsilon^{-2}\log(1/\varepsilon))$ dimensions. Theorem 4.1
gives the conjectured factor for matching in $O(\varepsilon^{-2})$
dimensions at that confidence. The target concerns arbitrary finite input
sets, with no doubling bound. The high-probability formulation should
allow a prescribed failure probability. The authors separately suggest
a sufficient condition involving Tverberg graphs. That stronger geometric
question is outside this target.

## Priority check

Checked the sprint repository list, the two extra exclusions
`exact-planar-dag-covers` and `tournament-inversions-arc-connectivity`,
and the other active lane targets. None targets this problem.

Searched through 15 December 2026, the date of this work. Searches covered
the title and [arXiv:2506.00165](https://arxiv.org/abs/2506.00165),
“maximum TSP” or “max-TSP” with Gaussian JL, projection, dimension reduction,
1-median, geometric median and Tverberg, and later work on Hamiltonian
cycles with intersecting diametral balls. Checked results including arXiv,
OpenReview, proceedings, GitHub and Zenodo. [The ICML record at
OpenReview](https://openreview.net/pdf?id=Rcivp36KzO#page=21) also gives
the weaker bound. The [planar Hamiltonian cycle result](https://arxiv.org/abs/2108.09795)
and the [planar maximum matching result](https://arxiv.org/abs/2303.10706) do not supply
the all-dimensional tour assertion. I found no prior resolution of the
quoted conjecture. This is a dated literature check, subject to indexing
and publication delays.
