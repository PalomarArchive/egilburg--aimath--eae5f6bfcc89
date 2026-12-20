module

public import Solution

@[expose] public section

/-!
# Full Verification Audit for `ShorterSubexpMortality` (Palomar Package)

Runs `#check` and `#print axioms` on key internal library declarations (including
Theorems 1, 3, 5 bounded-degree, 11, Corollaries 2 and 4, Appendix A eq. (2), and
Lemmas 6–10 and 12) as well as all 9 Palomar Comparator endpoints in `Solution.lean`.

Expected axioms for every declaration: strictly a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

open ShorterSubexpMortality RystsovSubexponentialMortality

set_option pp.funBinderTypes true

/-! ## 1. Internal Library Main Theorems and Corollaries -/

#check @ShorterSubexpMortality.theorem_main_shorter
#print axioms ShorterSubexpMortality.theorem_main_shorter

#check @ShorterSubexpMortality.theorem_main_annals
#print axioms ShorterSubexpMortality.theorem_main_annals

#check @ShorterSubexpMortality.corollary_nonnegative_shorter
#print axioms ShorterSubexpMortality.corollary_nonnegative_shorter

#check @ShorterSubexpMortality.corollary_nonnegative_annals
#print axioms ShorterSubexpMortality.corollary_nonnegative_annals

#check @ShorterSubexpMortality.theorem_ordinary_minRank
#print axioms ShorterSubexpMortality.theorem_ordinary_minRank

#check @ShorterSubexpMortality.theorem_ordinary_annals
#print axioms ShorterSubexpMortality.theorem_ordinary_annals

#check @ShorterSubexpMortality.corollary_tame_ordinary
#print axioms ShorterSubexpMortality.corollary_tame_ordinary

#check @ShorterSubexpMortality.corollary_tame_mortal
#print axioms ShorterSubexpMortality.corollary_tame_mortal

#check @ShorterSubexpMortality.theorem_rational_traces_bounded_deg
#print axioms ShorterSubexpMortality.theorem_rational_traces_bounded_deg

#check @ShorterSubexpMortality.theorem_irreducible_clock
#print axioms ShorterSubexpMortality.theorem_irreducible_clock

#check @ShorterSubexpMortality.theorem_complex_irred_trace_volume
#print axioms ShorterSubexpMortality.theorem_complex_irred_trace_volume

#check @ShorterSubexpMortality.theorem_complex_mortal_trace_volume
#print axioms ShorterSubexpMortality.theorem_complex_mortal_trace_volume

/-! ## 2. Internal Supporting Lemmas (Lemmas 6–10, 12 and Key Helpers) -/

#check @ShorterSubexpMortality.orbit_span_stabilizes
#print axioms ShorterSubexpMortality.orbit_span_stabilizes

#check @ShorterSubexpMortality.binary_interpolation
#print axioms ShorterSubexpMortality.binary_interpolation

#check @ShorterSubexpMortality.card_powerset_le_deg
#print axioms ShorterSubexpMortality.card_powerset_le_deg

#check @ShorterSubexpMortality.short_returns_attain_rank_le
#print axioms ShorterSubexpMortality.short_returns_attain_rank_le

#check @ShorterSubexpMortality.short_returns_mortal
#print axioms ShorterSubexpMortality.short_returns_mortal

#check @ShorterSubexpMortality.exists_john_conjugation_frobenius_le
#print axioms ShorterSubexpMortality.exists_john_conjugation_frobenius_le

#check @ShorterSubexpMortality.difference_frobenius_le_complex
#print axioms ShorterSubexpMortality.difference_frobenius_le_complex

#check @ShorterSubexpMortality.difference_frobenius_le_real
#print axioms ShorterSubexpMortality.difference_frobenius_le_real

#check @ShorterSubexpMortality.cutSubspace_mono
#print axioms ShorterSubexpMortality.cutSubspace_mono

#check @ShorterSubexpMortality.exists_first_cut_scale
#print axioms ShorterSubexpMortality.exists_first_cut_scale

#check @ShorterSubexpMortality.exists_rhoLattice_le_three_halves
#print axioms ShorterSubexpMortality.exists_rhoLattice_le_three_halves

#check @ShorterSubexpMortality.exists_coset_rep
#print axioms ShorterSubexpMortality.exists_coset_rep

#check @ShorterSubexpMortality.stableRank_mod_two_eq
#print axioms ShorterSubexpMortality.stableRank_mod_two_eq

#check @ShorterSubexpMortality.exists_invariantSimpleFlag
#print axioms ShorterSubexpMortality.exists_invariantSimpleFlag

#check @ShorterSubexpMortality.exists_short_word_passing_sqfreePoly
#print axioms ShorterSubexpMortality.exists_short_word_passing_sqfreePoly

#check @ShorterSubexpMortality.exists_integral_return_model
#print axioms ShorterSubexpMortality.exists_integral_return_model

#check @ShorterSubexpMortality.exists_first_cut_batch_step
#print axioms ShorterSubexpMortality.exists_first_cut_batch_step

#check @ShorterSubexpMortality.finite_of_irreducible_tame
#print axioms ShorterSubexpMortality.finite_of_irreducible_tame

#check @ShorterSubexpMortality.squarefree_trace_volume
#print axioms ShorterSubexpMortality.squarefree_trace_volume

#check @ShorterSubexpMortality.exists_sqfree_trace_det_ne_zero
#print axioms ShorterSubexpMortality.exists_sqfree_trace_det_ne_zero

#check @ShorterSubexpMortality.exists_complex_composition_factors
#print axioms ShorterSubexpMortality.exists_complex_composition_factors

#check @ShorterSubexpMortality.exists_complex_irred_batch_step
#print axioms ShorterSubexpMortality.exists_complex_irred_batch_step

/-! ## 3. Palomar Comparator Endpoints (`Solution.lean`) -/

#check @ShorterSubexpMortalityPalomar.theorem_main_shorter
#print axioms ShorterSubexpMortalityPalomar.theorem_main_shorter

#check @ShorterSubexpMortalityPalomar.corollary_nonnegative_shorter
#print axioms ShorterSubexpMortalityPalomar.corollary_nonnegative_shorter

#check @ShorterSubexpMortalityPalomar.theorem_ordinary_minRank
#print axioms ShorterSubexpMortalityPalomar.theorem_ordinary_minRank

#check @ShorterSubexpMortalityPalomar.corollary_tame_ordinary
#print axioms ShorterSubexpMortalityPalomar.corollary_tame_ordinary

#check @ShorterSubexpMortalityPalomar.corollary_tame_mortal
#print axioms ShorterSubexpMortalityPalomar.corollary_tame_mortal

#check @ShorterSubexpMortalityPalomar.theorem_rational_traces_bounded_deg
#print axioms ShorterSubexpMortalityPalomar.theorem_rational_traces_bounded_deg

#check @ShorterSubexpMortalityPalomar.theorem_irreducible_clock
#print axioms ShorterSubexpMortalityPalomar.theorem_irreducible_clock

#check @ShorterSubexpMortalityPalomar.theorem_complex_mortal_trace_volume
#print axioms ShorterSubexpMortalityPalomar.theorem_complex_mortal_trace_volume

#check @ShorterSubexpMortalityPalomar.theorem_complex_irred_trace_volume
#print axioms ShorterSubexpMortalityPalomar.theorem_complex_irred_trace_volume
