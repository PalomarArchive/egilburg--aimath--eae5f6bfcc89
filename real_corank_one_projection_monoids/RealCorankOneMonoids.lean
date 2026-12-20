module

public import RealCorankOneMonoids.Defs
public import RealCorankOneMonoids.TransverseGraph
public import RealCorankOneMonoids.TreeAndClassification
public import RealCorankOneMonoids.Reducible
public import RealCorankOneMonoids.ParallelAlgorithm
public import RealCorankOneMonoids.NC2Circuits

@[expose] public section


/-!
# Real Corank-One Projection Monoids

Root module for the Lean 4 formalization of *Real corank-one projection monoids*
(public r4, ported for Palomar):
- `RealCorankOneMonoids.Defs`: corank-one projections `IsCorankOneProj`, rank-one projections
  `rankOneProj` (`I - u f / f(u)`), application-order word evaluation `evalWord`, generated
  monoid `GenMonoid`, `linRank`, `minRank`, `IsIrreducibleAct`, dual action `dualSet`,
  Fayers's models `ModelA` and `ModelB2` (with finiteness proofs), rank-drop bounds, and
  finite-power semisimplicity at eigenvalue `1`.
- `RealCorankOneMonoids.TransverseGraph`: irreducibility criterion (`irreducible_iff_span_sep_scc`),
  **Fayers's Completion Theorem** (`fayers_completion`, proved directly without axioms),
  signed `{0, ±1}` representatives (`exists_signed_representatives`), 2×2 contact-square
  determinant restriction (`contact_square_det_ne_zero`), adjacent high-degree exclusion
  (`not_adjacent_high_degree`), and **Lemma 2** (`lemma_2_one_side_degree_le_two`).
- `RealCorankOneMonoids.TreeAndClassification`: outward spanning-tree upper bound
  (`exists_tree_word_rank_sub_k`), invariant lattice `Λ` & mod-2 lower bound
  (`mod2_lattice_rank_lower_bound`), **Theorem 1 Part 2**
  (`theorem_1_part_2_irreducible_classification`), and the Section 5 irreducible finiteness
  criterion (`irreducible_finite_iff_sparse_signed_rescaling`).
- `RealCorankOneMonoids.Reducible`: real `G`-composition series (`exists_composition_series`),
  unique active-factor trace lemma (`corankOne_active_unique_factor`), reducible optimal word
  length (`reducible_split_optimal_word`), prefix idempotence (`prefix_idempotent_of_rank_drop`),
  **Theorem 1 Part 1** (`theorem_1_part_1_optimal_length_and_idempotents`), and concrete
  manuscript examples (`example_cyclic_A2`, `example_reducible_B2`,
  `counterexample_3d_reducible_infinite`).
- `RealCorankOneMonoids.ParallelAlgorithm`: mathematical correctness over `ℚ` of Section 5's
  parallel algorithms for optimal rank/word (`optWord_correct_and_optimal`), irreducibility
  (`testIrreducible_iff`), and irreducible finiteness (`testFiniteIfIrreducible_iff`).
- `RealCorankOneMonoids.NC2Circuits`: deterministic logspace-uniform Boolean `NC²` circuits
  (`BoolCircuit`, `LogspaceTM`, `IsLogspaceUniformNC2`), elementary `NC²` arithmetic,
  Boolean matrix powering, Berkowitz integer determinant (`berkowitz_samuelson_identity`,
  `berkowitz_det_correct`), **Theorem 1 Part 3** (`theorem_1_part_3_nc2`), and the bundled
  **Complete Theorem 1** (`theorem_1_complete`).
-/
