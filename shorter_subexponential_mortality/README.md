# Shorter subexponential zero words for finite rational matrix monoids

This standalone Lean `v4.37.1` project accompanies [edition r1 of *Shorter subexponential zero words for finite rational matrix monoids*](https://github.com/egilburg/aimath/tree/shorter_subexponential_mortality-r1/shorter_subexponential_mortality). Every theorem in this project is proved **100% unconditionally** with zero `sorry`s in the solution or library and zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`).

The project formalizes:
- **Theorem 1 (`thm:main`)**: every finite mortal rational `d × d` matrix action (`d ≥ 1`) has a zero word of length `ℓ₀` satisfying `log(1 + ℓ₀) = O(√d · log²(2d))` (`theorem_main_shorter`).
- **Corollary 2 (`cor:nonnegative`)**: the same `O(√d · log²(2d))` bound for finite mortal entrywise nonnegative real matrix actions (`corollary_nonnegative_shorter`).
- **Theorem 3 (`thm:ordinary`)**: for every finite rational `d × d` matrix monoid with ordinary minimum rank `s` and `b = d - s`, `log(1 + ℓ_s) = O(min(b + log(2d), √((s + 1) b) · log²(2d)))` (`theorem_ordinary_minRank`).
- **Corollary 4 (`cor:tame`)**: the ordinary minimum-rank and mortality bounds extend to tame rational actions (where every complex eigenvalue of every word product is `0` or a root of unity, without assuming finiteness of the word monoid) (`corollary_tame_ordinary`, `corollary_tame_mortal`).
- **Theorem 5 (`thm:traces`, bounded division degree)**: for finite mortal complex matrix actions with rational traces on all words and rational simple-component division degrees bounded by `m_* ≥ 1`, `log(1 + ℓ₀) = O(√(d · m_*) · log²(2d))` (`theorem_rational_traces_bounded_deg`). Note: the separate `d^{4/7}` Benard–Schacher clause of the initial draft is intentionally excluded so that 100% of claims in this project are unconditional.
- **Theorem 11 (`thm:absolute`)**: for coprime `p, q > 1` and `r ≥ 0`, two rational matrices in dimension `d = 2(p + q + r - 1)` generate a finite mortal monoid and the full rational matrix algebra `M_d(ℚ)` with exact shortest zero length `(r + 1)pq + 1` (`theorem_irreducible_clock`).
- **Appendix A, equation (2)**: general and full-algebra complex mortality bound `log(1 + ℓ₀) = O(d^{2/3} · log^{4/3}(2d))` via squarefree trace-volume estimates (`theorem_complex_mortal_trace_volume`, `theorem_complex_irred_trace_volume`).

[Challenge.lean](Challenge.lean) defines the statements and their unfolded mathematical vocabulary using only Mathlib imports. Its 9 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 9 corresponding statements unconditionally using the proof development in [ShorterSubexpMortality/](ShorterSubexpMortality/) and its bundled 7-module foundation in [RystsovSubexponentialMortality/](RystsovSubexponentialMortality/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

## Build and verify

Run these commands from this project directory in a fresh checkout (target public location upon authorized release: `shorter_subexponential_mortality/` on [aimath:lean](https://github.com/egilburg/aimath/tree/lean)). The only external build dependencies are the pinned Lean toolchain (`v4.37.1`), Mathlib (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), and its pinned public dependencies in [lake-manifest.json](lake-manifest.json). Linux with `bubblewrap` and working user namespaces is needed for the source-mode Comparator check.

```sh
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
```

The project builds Mathlib from source when its cache is unavailable. A compatible dependency cache can save time. The independent kernels come with the pinned Lean toolchain.

## Provenance and submission

This standalone project ports the `ShorterSubexpMortality` Lean formalization (and its 7-module `RystsovSubexponentialMortality` foundation) to the Lean `v4.37.1` module system. [formalization.yaml](formalization.yaml) records provenance, scope, AI involvement, and review status. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are `egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Once exported to [aimath:lean](https://github.com/egilburg/aimath/tree/lean) under an authorized public release, use the canonical public proof commit on `egilburg/aimath` with project path `shorter_subexponential_mortality` and Comparator path `shorter_subexponential_mortality/comparator.json`. [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) · [Submission form](https://submit.palomar-registry.org/)

The project-created material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
