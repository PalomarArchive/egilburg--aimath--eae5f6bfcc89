# Port and verification

## Source and proof scope

This standalone Lean `v4.37.1` project ports the `ShorterSubexpMortality` Lean formalization (originally developed on Lean `v4.33.1`) and its required 7-module `RystsovSubexponentialMortality` foundation directly into a self-contained project following the shared public Lean format.

Scope (100% unconditional):
- **Theorems 1, 3, 5 (bounded division degree), and 11**, **Corollaries 2 and 4**, and **Appendix A eq. (2)** (general and full-algebra spanning complex mortality), exposed as 9 unfolded Comparator endpoints in `Challenge.lean` and proved in `Solution.lean`.
- Internal supporting results (**Lemmas 6–10 and 12**, plus the `L³` Annals weakenings of Theorems 1 and 3 and Corollary 2) retained and audited in `Audit.lean`.
- The separate `d^{4/7}` Benard–Schacher rational-trace clause from the initial draft (`BenardSchacherHypothesis`, `theorem_rational_traces`, `theorem_rational_traces_annals`, and its unused Rosser–Schoenfeld and corner-group scaffolding) is stripped so that **100% of declarations in this project are unconditionally proved with zero external hypotheses**.
- Unused `RystsovSubexponentialMortality` modules (`RationalSemisimple.lean` and `ShortMiddle.lean`) are omitted; the 7-line `matrixWord_replicate_flatten` helper is folded directly into `RystsovSubexponentialMortality/Defs.lean`.

## Port steps

1. Pin Lean `v4.37.1` (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and the matching Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with a committed `lake-manifest.json`. Lean `v4.37.1` is within the supported Palomar rendering window (`verso-toolchains.json`).
2. Convert all 25 tracked `.lean` source files to Lean's module system (`module`, `public import`, `@[expose] public section`, `set_option autoImplicit false`). All tracked `.lean` files stay well below the 10,000-line limit (max 4,001 lines in `ShorterSubexpMortality/ComplexTraceBound.lean`).
3. Apply Lean `v4.37.1` / Mathlib compatibility updates across the 7 bundled `RystsovSubexponentialMortality` modules and 13 `ShorterSubexpMortality` modules:
   - Replace deprecated `Mathlib.Data.{Real,Complex}.Basic` imports with `Mathlib.Basic.{Real,Complex}.Basic`, and add explicit `Mathlib.Analysis.{Matrix.PosDef,PSeries,InnerProductSpace.Calculus}` and `Mathlib.RingTheory.{FiniteLength,SimpleModule.WedderburnArtin,SimpleRing.Matrix,SimpleRing.Field}` imports where no longer transitively imported.
   - Update `Matrix.rank` unfoldings to `Matrix.finrank_range_mulVecLin`, `Finset.prod_le_prod` / `prod_le_one` to `Finset.prod_le_prod₀` / `prod_le_one₀`, `Nat.strong_induction_on` case labels from `| h` to `| ind`, `Fintype.ofFinset` on subtype abbrevs to `Fintype.subtype`, `AlgEquiv.commutes'` to `map_smul'`, `stdSimplex` compactness to explicit closed subsets of `[0, 1]^n`, and avoid quotient `ZeroHomClass`/`AddMonoidHomClass` typeclass timeouts via explicit `LinearEquiv`/`AlgHom.toLinearMap` rewrites.
   - Replace deprecated Mathlib lemmas (`if_pos`, `if_neg`, `dif_pos`, `Module.End.mul_apply`, `Module.End.one_apply`, `Real.exp_nat_mul`, `Real.enorm_*`, `continuous_subtype_val`, `AddSubgroup.isClosed_of_discrete`, `Finset.nonempty_iff_ne_empty`, `Finsupp.coe_finsetSum`, `Polynomial.ext`, etc.) so the full build compiles with **0 warnings**.
4. Place the unfolded mathematical vocabulary and 9 headline theorem statements in `Challenge.lean` (184 lines, within the 1,000-line / 100 KiB limit; Mathlib imports only; `sorry` confined strictly to the 9 theorem bodies). Check that `Challenge` builds independently with its permitted Mathlib-only import closure. Place the matching proved declarations in `Solution.lean` and enumerate all 9 targets in `comparator.json`.
5. Record the v0.4 project metadata (`formalization.yaml`) with default human attribution `egilburg`, statement correspondence (`verification/CLAIM_MAP.md`), root `LICENSE.txt` (CC BY 4.0), and `THIRD_PARTY_NOTICES.txt`. When authorized for public release, export the tracked project files to `shorter_subexponential_mortality/` on the shared [public Lean branch](https://github.com/egilburg/aimath/tree/lean). Use the full public proof commit when citing or submitting the project.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build, audit, and Comparator receipt

- **Independent Challenge build**: `LAKE_ARTIFACT_CACHE=false lake build Challenge` compiles `Challenge.lean` independently against its Mathlib-only import closure with zero errors and only the 9 intentional theorem holes.
- **Clean full build**: `rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build` on Lean `v4.37.1` (`6be762c4573d467cf3159beda61a8e74cc269a36`) compiles all 25 modules (`RystsovSubexponentialMortality`, `ShorterSubexpMortality`, `Challenge`, `Solution`) with **0 errors** and **0 warnings** outside the 9 intentional theorem holes in `Challenge.lean`.
- **Strict axiom & type audit**: `lake env lean -DwarningAsError=true Audit.lean` exits 0, checking **43 declarations** (12 internal main theorems/variants, 22 internal supporting lemmas covering Lemmas 6–10 and 12, and all 9 Comparator endpoints). Every transitive axiom set is strictly `{propext, Classical.choice, Quot.sound}`.
- **Source & metadata validation**:
  - Palomar source validator (`source_requirements.py`): 25/25 regular UTF-8 `.lean` files pass module-header and ≤ 10,000-line checks (max 4,001 lines; `Challenge.lean` is 184 lines / < 10 KiB).
  - Palomar metadata validator (`submission_contract.py`): `formalization.yaml` v0.4 passes schema, taxonomy, provenance (`result_origin: original`), and attribution checks cleanly.
  - 0 matches for `sorry|admit|axiom|native_decide|unsafe|implemented_by` across all 24 `.lean` files outside `Challenge.lean`.
- **Comparator verification**:
  - Source-mode sandboxed `lake comparator` (with `bubblewrap` on Linux) exits 0 (`Lean default kernel accepts the solution` / `Your solution is okay!`), certifying exact statement match and permitted axioms across all 9 endpoints.
  - Full independent-kernel source-mode comparison is reproducible with `lake comparator --paranoid` in a Linux checkout with `bubblewrap`.
- **Checksums**: SHA-256 checksums for all 25 Lean files and project/manifest/comparator configuration files are recorded in [PROOF_SHA256SUMS](PROOF_SHA256SUMS).
