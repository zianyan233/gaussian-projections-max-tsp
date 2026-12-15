STATUS: SOLVED

**Yes.** The maximum Euclidean tour value is preserved within
$\sqrt{2}+\varepsilon$ by a Gaussian projection of dimension
$O(\varepsilon^{-2}\log(2/\delta))$ with probability at least
$1-\delta$, for every fixed finite input.

This answers the explicit conjecture in [Gao et al., ICML 2025,
Appendix E](https://raw.githubusercontent.com/mlresearch/v267/main/assets/gao25e/gao25e.pdf#page=21).
See [TARGET.md](TARGET.md) for the quotation and the priority check
through 15 December 2026. Suggested repository slug is
**gaussian-projections-max-tsp**.

## Evidence

- [Paper](paper/main.pdf) and [source](paper/main.tex) give the complete proof.
  Theorem 2 builds a long tour by matching endpoints of distinct paths.
  Proposition 6 gives a direct sharpness argument.
- [Internal referee audit](REVIEW.md) records a second proof of the
  geometric estimate and a separate concentration bound. No unresolved
  issue was found. This work has no external peer review.
- [Lean 4 and Mathlib](lean/TourBound.lean) check the deterministic core
  with explicit inputs for median data, matching and path joining, and
  the projection events. The [locked build](lean/build.log) succeeded.
  All seven axiom reports use only `propext`, `Classical.choice` and
  `Quot.sound`.
- [Exact Python verifier](verification/verify.py) and [log](verification/verify.log)
  cover finite combinatorial, geometric and projection checks. See
  [README.md](README.md) for reproduction commands.

This status concerns the comparison of **optimal values**. It does not
settle the existence of a Tverberg cycle in every dimension or give a
guarantee for lifting an arbitrary projected maximizer.
