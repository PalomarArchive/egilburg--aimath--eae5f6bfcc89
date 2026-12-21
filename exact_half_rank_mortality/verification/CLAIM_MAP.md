# Statement correspondence with the r4 report

| Written claim | Comparator target in `ExactHalfRankMortalityPalomar` | Source declaration in `ExactHalfRankMortality` |
| --- | --- | --- |
| Theorem 1 (`thm:half`), real exact threshold `ρ(r) + 3` in dimension `2r` with `≤ 3` irreducible generators | `theorem_1_real` | `theorem_1_real` |
| Theorem 1 (`thm:half`), complex exact threshold `2ν₂(r) + 5` in dimension `2r` with `≤ 3` irreducible generators | `theorem_1_complex` | `theorem_1_complex` |
| Theorem 2 (`thm:extra`), real exact threshold `ρ(r) + 3` in dimension `2r + 1` (`r ≥ 2`) with `≤ 3` generators | `theorem_2_real_2r_add_1` | `theorem_2_real_2r_add_1` |
| Lemma 3 (`lem:corner`), rank-`r` idempotent corner, finite restriction group, active zero contact, zero detection | `lemma_3_rank_r_corner_with_group` | `lemma_3_rank_r_corner_with_group` |
| Lemma 4 (`lem:table`), short-word alternative or matched `q × q` block table of ordinary rank `≤ d` and `ℓ₀ ≤ q + 1` | `lemma_4_matched_profiles` | `lemma_4_matched_profiles`, `MatchedProfileTable.block_rank_le` |
| Lemma 5 (`lem:span`), real isometry-difference bound `p ≤ ρ(r)` | `lemma_5_isometry_diff_bound_real` | `lemma_5_isometry_diff_bound_real` |
| Lemma 5 (`lem:span`), complex isometry-difference bound `p ≤ 2ν₂(r) + 2` | `lemma_5_isometry_diff_bound_complex` | `lemma_5_isometry_diff_bound_complex` |
| Section 2, real `2 × 2` rank-1 example `{U, H}` with `ℓ₀ = 4` | `example_real_rank_one_dim2` | `example_real_rank_one_dim2` |
| Section 7, complex first excess at odd rank (`d = 2r + 1`, `r ≥ 3` odd, `ℓ₀ = 7`) | `complex_excess_one_odd_rank` | `complex_excess_one_odd_rank` |
| Section 7, real excess two at odd rank (`d = 2r + 2`, `r ≥ 3` odd, `ℓ₀ = 5`) | `real_excess_two_odd_rank` | `real_excess_two_odd_rank` |
| Section 7, three generators required at complex rank one (`d = 2`, `|G| ≤ 2 ⇒ ℓ₀ ≤ 4`) | `complex_rank_one_needs_three_generators` | `complex_rank_one_needs_three_generators` |

## Conventions and retained internal results

- **Word evaluation and lengths:** `evalMatWord` evaluates a list `[A₁, ..., Aₖ]` in application order (`Aₖ * ... * A₁`). `evalMatWord_eq_reverse_prod` identifies this with the ordinary product of the reversed list, preserving word length and membership in the supplied alphabet.
- **Alphabets and finiteness:** `IsMortalMonoid G` asserts that `MatGenMonoid G = Submonoid.closure G` is finite and contains `0`. The universal upper bounds in Theorems 1 and 2 hold for arbitrary sets `G` satisfying `IsMortalMonoid G` and `leastPosRank G = r` (which is equivalent to finite alphabets because `G ⊆ MatGenMonoid G` is necessarily finite), while the attaining constructions supply explicit `Finset` alphabets of cardinality at most `3`.
- **Irreducibility:** `IsIrreducibleMatSet G` requires `0 < d` and that the only `G`-invariant `𝕜`-subspaces of `Fin d → 𝕜` are `⊥` and `⊤`, matching irreducibility over the stated field (`ℝ` or `ℂ`).
- **Matched profile table:** In Lemma 4, `MatchedProfileTable.realized_contacts` guarantees that every block `rowMat i * colMat j` equals the corner contact `C.rowChart * (C.E * A i * B j * C.E) * C.colChart` for actual monoid elements `A i, B j ∈ MatGenMonoid G`, and the Comparator statement explicitly includes the ordinary scalar block-table rank bound `≤ d`.
- **Retained classical and auxiliary theorems:** The package also retains and audits in [Audit.lean](../Audit.lean) the elementary proofs of both upper bounds and attainment for the classical real Hurwitz–Radon theorem (`real_hurwitzRadon_upper`, `real_hurwitzRadon_exists`), the complex Clifford anticommuting family characterization (`complex_clifford_upper`, `complex_clifford_exists`), Weyl group-averaging unitary conjugation (`exists_unitary_conj_of_finite_subgroup`), the type-`A_m` Clifford even subgroup (`exists_typeA_isometry_group`), and Section 7's general direct-sum synchronization theorem (`direct_sum_synchronization`). The complex maximum in dimension `2r + 1` is outside the r4 report.

[Original r4 claim map](https://github.com/egilburg/aimath/blob/34afb790e98efaf41811554ebca237b507ed4836/exact_half_rank_mortality/verification/CLAIM_MAP.txt)
