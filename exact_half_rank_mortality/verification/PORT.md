# r4 port and verification

## Source and proof scope

The source is the standalone Lean supplement in public r4 at commit
`34afb790e98efaf41811554ebca237b507ed4836`. All release checksums were verified
before porting. The source already includes the complete unconditional proof
closure for the entire report, including the elementary Hurwitz–Radon and
complex Clifford bounds and constructions, Weyl unitary averaging, the rank-`r`
corner and matched profile table lemmas, the type-`A_m` Clifford even subgroup
and irreducible odd-factor tensoring, the one-extra-real-dimension proof, and
the Section 2 and Section 7 boundary sharpness witnesses. The port preserves the
entire proof development.
[Source supplement](https://github.com/egilburg/aimath/tree/34afb790e98efaf41811554ebca237b507ed4836/exact_half_rank_mortality/lean)

## Port steps

1. Pin Lean `v4.37.1` and the matching Mathlib commit
   `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Commit the resolved dependency
   manifest in `lake-manifest.json`. The project uses the same library trust
   boundary as the original r4 supplement.
2. Convert all Lean source files to the Lean 4 module system (`module`,
   `public import`, `@[expose] public section` / `public section` with explicit
   `@[expose]` on public definitions whose bodies are needed across modules).
   Every tracked `.lean` file is well below the 10,000-line limit (largest
   module: `ExactHalfRankMortality/Attainment.lean` at 7,022 lines), so no
   source splitting was required.
3. Apply the Lean 4.37 / Mathlib `58f6e1a` API updates:
   - Replace `Mathlib.Data.Real.Basic` with `Mathlib.Basic.Real.Basic`.
   - Rewrite `padicValNat` lemmas via `Nat.padicValNat_def` and the updated
     `multiplicity_*` lemmas while keeping `def v2 (r : ℕ) : ℕ := padicValNat 2 r`
     unchanged.
   - Update `Nat.strong_induction_on` alternative labels from `| h` to `| ind`.
   - Replace definitional unfolding of `Matrix.rank` with explicit rewrites via
     `Matrix.finrank_range_mulVecLin` (reflecting the opaque `Module.rank`
     definition in Lean 4.37 / Mathlib `58f6e1a`).
   - Update deprecated names (`Matrix.toLin'_mul` → `Matrix.mulVecLin_mul`,
     `LinearMap.toMatrix'_toLin'` → `Matrix.toMatrix'_mulVecLin`,
     `LinearMap.det_toLin'` → `Matrix.det_mulVecLin`, and
     `dif_pos`/`dif_neg`/`if_pos`/`if_neg` →
     `dite_eq_left`/`dite_eq_right`/`ite_eq_left`/`ite_eq_right`) and clean up
     unused tactic warnings so the entire library and `Solution.lean` build
     with zero warnings.
4. Put the mathematical vocabulary and all 11 headline statements of the r4
   report (Theorems 1–2, Lemmas 3–5, the Section 2 real rank-1 example, and
   the three Section 7 sharpness results) in `Challenge.lean` (275 lines,
   Mathlib-only imports, deliberate theorem `sorry`s only). Put the matching
   proved declarations in `Solution.lean` and enumerate all 11 endpoints in
   `comparator.json`.
5. Record the v0.4 project metadata (`formalization.yaml`), source links,
   licence (`LICENSE.txt`), and third-party notices (`THIRD_PARTY_NOTICES.txt`).
   Export the tracked project files to `exact_half_rank_mortality/` on the
   shared [public Lean branch](https://github.com/egilburg/aimath/tree/lean)
   under an authorized release.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build and audit receipt

The full package built from a clean `.lake/build` directory with Lean `v4.37.1`
(compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` using:

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` (independent statement check;
  exit 0 with only the 11 intentional theorem `sorry`s),
- `LAKE_ARTIFACT_CACHE=false lake build` (0 errors, 0 warnings outside
  `Challenge.lean`),
- `lake env lean -DwarningAsError=true Audit.lean` (exit 0), and
- `lake comparator` (sandboxed with `bubblewrap`, exit 0).

The audit checked 124 declarations and reported 117 transitive axiom checks
(all 106 original r4 audit checks plus all 11 `ExactHalfRankMortalityPalomar`
Comparator endpoints). The only axioms reported were `Classical.choice`,
`Quot.sound`, and `propext`. All 11 intentional proof holes are confined to
`Challenge.lean`. The proof sources and pins verified by this run are recorded
in [PROOF_SHA256SUMS](PROOF_SHA256SUMS).

Source-mode Comparator across all independent kernels is reproducible with
`lake comparator --paranoid` in a Linux checkout with bubblewrap and is run by
the package CI workflow.
