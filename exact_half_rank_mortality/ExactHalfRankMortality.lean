module

public import ExactHalfRankMortality.HurwitzRadon
public import ExactHalfRankMortality.Profiles
public import ExactHalfRankMortality.UpperBounds
public import ExactHalfRankMortality.Attainment
public import ExactHalfRankMortality.Sharpness

@[expose] public section

/-!
# Exact Mortality at Half Rank

Root module for the Lean 4 formalization of *Exact mortality at half rank*
(public revision r4, 1 December 2026):
- `ExactHalfRankMortality.HurwitzRadon`: `v2`, `hurwitzRadon`, `complexCliffordBound`,
  `AnticommSkewFamily`, elementary axiom-free proofs of `complex_clifford_upper`,
  `complex_clifford_exists`, `real_hurwitzRadon_upper`, `real_hurwitzRadon_exists`, and
  **Lemma 5** (`lemma_5_isometry_diff_bound_real`, `lemma_5_isometry_diff_bound_complex`).
- `ExactHalfRankMortality.Profiles`: matrix word evaluation `evalMatWord`, `MatGenMonoid`,
  `IsMortalMonoid`, `shortestZeroLen`, `leastPosRank`, `IsIrreducibleMatSet`,
  **Lemma 3** (`lemma_3_rank_r_corner`), and **Lemma 4** (`lemma_4_matched_profiles`).
- `ExactHalfRankMortality.UpperBounds`: Weyl group-averaged unitary/orthogonal conjugation
  (`exists_unitary_conj_of_finite_subgroup`), anchor-coordinate decomposition
  (`anchor_coordinates_of_matched_table`), **Theorem 1 upper bounds**
  (`theorem_1_upper_bound_real`, `theorem_1_upper_bound_complex`), and **Theorem 2 upper bound**
  (`theorem_2_upper_bound_real_2r_add_1`).
- `ExactHalfRankMortality.Attainment`: type-`A_m` Clifford even subgroup
  (`exists_typeA_isometry_group`), frame lifts (`liftMap`, `frameResetH`),
  `≤ 3`-generator balanced attainment (`exists_balanced_attainment`), odd-factor tensoring for
  irreducible attainment (`exists_irreducible_balanced_attainment`), and main **Theorems 1 & 2**
  (`theorem_1_real`, `theorem_1_complex`, `theorem_2_real_2r_add_1`).
- `ExactHalfRankMortality.Sharpness`: Section 2 real rank-1 extremum
  (`example_real_rank_one_dim2`), Section 7 direct-sum synchronization
  (`direct_sum_synchronization`), odd-rank excess dimensions (`complex_excess_one_odd_rank`,
  `real_excess_two_odd_rank`), and 3-generator necessity at complex rank 1
  (`complex_rank_one_needs_three_generators`).
-/
