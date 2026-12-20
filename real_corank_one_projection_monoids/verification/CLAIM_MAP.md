# Statement correspondence with the r4 report

| Written claim | Comparator target in `CorankOnePalomar` | Source declaration in `RealCorankOneMonoids` |
| --- | --- | --- |
| Theorem 1(1), exact length and optimal idempotents at every intermediate rank | `optimal_word_and_idempotents` | `theorem_1_part_1_optimal_length_and_idempotents` |
| Theorem 1(2), irreducible classification over the reals | `irreducible_classification` | `theorem_1_part_2_irreducible_classification` |
| Theorem 1(3), deterministic logspace-uniform Boolean NC² | `parallel_algorithms` | `theorem_1_part_3_nc2` |
| Lemma 2, all degrees at most two on one side | `one_side_degree_le_two` | `lemma_2_one_side_degree_le_two` |

The word is measured in supplied letters and evaluated with the first letter applied first. Ordinary minimum rank includes zero. The word of rank `t` in Theorem 1(1) is an idempotent and is shortest even among words of rank at most `t`. Theorem 1(2) asserts containment after real linear conjugacy into a coordinate model of the same dimension, with the dual action permitted.

The three circuit families share the r4 binary encoding and explicit logspace transducer model, with polynomial size and logarithmic-squared depth. The `FixedCircuitFamily` wrapper records the input and output arities of those same families. The proof uses the three concrete r4 constructions and turns equality of encoded bit lists into the pointwise input indexing required by r4. The supplied index range, output length and attained rank are all checked.

- The rank-and-word circuit needs finite generated monoids.
- The irreducibility circuit has no finiteness promise.
- The finiteness circuit needs irreducibility.
- The circuit claims use positive dimension, a nonempty supplied rational tuple and a sufficient positive bit width. For an empty tuple, the identity monoid, empty optimum and direct decision cases are immediate.

The package also retains the proof of Fayers's completion theorem, all three algorithm correctness proofs, and the original bundled statement `theorem_1_complete`. [Original r4 claim map](https://github.com/egilburg/aimath/blob/52533a2eb8629176099c7f2840878b93f5496d08/real_corank_one_projection_monoids/verification/CLAIM_MAP.txt)
