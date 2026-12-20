# Statement correspondence with the report

This project formalizes the numbered results of [*Shorter subexponential zero words for finite rational matrix monoids*, r1](https://github.com/egilburg/aimath/tree/shorter_subexponential_mortality-r1/shorter_subexponential_mortality) and the complex mortality bound in Appendix A. All 9 headline Comparator targets in `Challenge.lean` / `Solution.lean` are proved unconditionally with zero custom axioms.

## Comparator targets (`ShorterSubexpMortalityPalomar`)

| Written claim | Comparator target (`ShorterSubexpMortalityPalomar`) | Source declaration (`ShorterSubexpMortality`) |
| --- | --- | --- |
| Theorem 1 (`thm:main`), finite mortal rational `O(√d · log²(2d))` | `theorem_main_shorter` | `theorem_main_shorter` (`FirstCutRankLoss.lean`) |
| Corollary 2 (`cor:nonnegative`), finite mortal nonnegative real `O(√d · log²(2d))` | `corollary_nonnegative_shorter` | `corollary_nonnegative_shorter` (`FirstCutRankLoss.lean`) |
| Theorem 3 (`thm:ordinary`), finite rational ordinary minimum rank `s` | `theorem_ordinary_minRank` | `theorem_ordinary_minRank` (`FirstCutRankLoss.lean`) |
| Corollary 4 (`cor:tame`), tame rational ordinary minimum rank | `corollary_tame_ordinary` | `corollary_tame_ordinary` (`TameActions.lean`) |
| Corollary 4 (`cor:tame`), tame rational mortality | `corollary_tame_mortal` | `corollary_tame_mortal` (`TameActions.lean`) |
| Theorem 5 (`thm:traces`), bounded division degree `m_*` rational traces `O(√(d · m_*) · log²(2d))` | `theorem_rational_traces_bounded_deg` | `theorem_rational_traces_bounded_deg` (`RationalTraces.lean`) |
| Theorem 11 (`thm:absolute`), two-generator full-algebra rational clock, exact length `(r + 1)pq + 1` | `theorem_irreducible_clock` | `theorem_irreducible_clock` (`IrreducibleClock.lean`) |
| Appendix A, eq. (2), general finite mortal complex `O(d^{2/3} · log^{4/3}(2d))` | `theorem_complex_mortal_trace_volume` | `theorem_complex_mortal_trace_volume` (`ComplexTraceBound.lean`) |
| Appendix A, eq. (2), full-algebra spanning complex `O(d^{2/3} · log^{4/3}(2d))` | `theorem_complex_irred_trace_volume` | `theorem_complex_irred_trace_volume` (`ComplexTraceBound.lean`) |

## Audited internal supporting lemmas (`Audit.lean`)

| Written lemma / variant | Declaration (`ShorterSubexpMortality`) | Module |
| --- | --- | --- |
| Theorem 1 / Corollary 2 / Theorem 3 Annals-only `L³` weakenings | `theorem_main_annals`, `corollary_nonnegative_annals`, `theorem_ordinary_annals` | `FirstCutRankLoss.lean` |
| §2 Orbit-span stabilization | `orbit_span_stabilizes` | `BinaryInterpolation.lean` |
| Lemma 6 (`lem:short`), short returns (`|w| ≤ d²`) | `short_returns_attain_rank_le`, `short_returns_mortal` | `DifferenceBound.lean` |
| Lemma 7 (`lem:difference`), Frobenius difference bound `(2 + √5)√Δ` | `difference_frobenius_le_real`, `difference_frobenius_le_complex`, `exists_john_conjugation_frobenius_le` | `DifferenceBound.lean` |
| Lemma 8 (`lem:cuts`), nested cuts and weak stability at every positive scale | `cutSubspace_mono` gives nesting. `exists_cutSubspace_eq_bot` and `exists_cutSubspace_eq_latticeSpan` give the endpoints. `exists_cutSubspaceLeft` gives the left-limit cut and stability of the scaled projection. `RystsovSubexponentialMortality.lemma_cut_dual_stable` gives stability of the scaled dual. `exists_first_cut_scale` combines these facts at the first cut used in the proof. | `ShorterSubexpMortality/GaussianCoset.lean` and `RystsovSubexponentialMortality/LatticeCuts.lean` |
| Lemma 9 (`lem:coset`), Gaussian coset representative (`‖B(v + y)‖² ≤ 14 s² ‖B‖_F²`) | `exists_rhoLattice_le_three_halves`, `exists_coset_rep` | `GaussianCoset.lean` |
| Lemma 10 (`lem:interpolation`), binary squarefree polynomial interpolation | `binary_interpolation`, `card_powerset_le_deg` | `BinaryInterpolation.lean` |
| §§4–5 Mod-2 stable-rank descent, integral return model, first-cut batch step | `stableRank_mod_two_eq`, `exists_invariantSimpleFlag`, `exists_short_word_passing_sqfreePoly`, `exists_integral_return_model`, `exists_first_cut_batch_step` | `ModTwoDescent.lean`, `IntegralReturnModel.lean`, `FirstCutRankLoss.lean` |
| §6 Irreducible tame rational actions are finite | `finite_of_irreducible_tame` | `TameActions.lean` |
| Lemma 12 (`lem:volume`), squarefree trace-volume determinant bound | `squarefree_trace_volume`, `exists_sqfree_trace_det_ne_zero` | `TraceVolume.lean` |
| Appendix A complex composition factors & irreducible batch step | `exists_complex_composition_factors`, `exists_complex_irred_batch_step` | `ComplexTraceBound.lean` |

## Statement conventions and scope notes

- **Word evaluation and length**: `word M w` multiplies matrices in list order (`word M [] = 1`, `word M (a :: w) = M a * word M w`). Word lengths `zeroLen M` and `minRankLen M` count every occurrence of a supplied generator in the original alphabet `A : Type u` (arbitrary alphabet type; finiteness of the generated matrix monoid is `(Set.range (word M)).Finite`).
- **Universal implied constants**: Every `O(·)` bound is stated with an absolute constant `∃ C : ℝ, 0 < C` outside all quantifiers over dimension `d ≥ 1`, alphabet `A`, action `M` (and `m_* ≥ 1` in Theorem 5).
- **Theorem 3 (`s = d` case)**: When `minRankVal M = d`, `b = d - s = 0`, so `min (0 + log(2d)) (√((s+1)·0) · log²(2d)) = 0`, which forces `Real.log (1 + minRankLen M) ≤ 0` and hence `minRankLen M = 0` (attained by the empty word).
- **Theorem 5 bounded division degree**: The rational subalgebra generated by the action is expressed in `Challenge.lean` directly via Mathlib's `Algebra.adjoin ℚ (Set.range M)` (proven equal to `wordRatAlg M` in `Solution.lean`). The separate `d^{4/7}` Benard–Schacher clause of the initial draft is excluded from this project so that 100% of formalized claims are unconditional.
- **Annals-only `L³` variants**: Because the stronger `γ = 1` log-concave reverse-Minkowski bound is proved unconditionally inside the bundled `RystsovSubexponentialMortality` modules, `theorem_main_annals`, `corollary_nonnegative_annals`, and `theorem_ordinary_annals` are derived in `FirstCutRankLoss.lean` as direct weakenings of the `L²` bounds (using `1/2 ≤ log(2d)`).
