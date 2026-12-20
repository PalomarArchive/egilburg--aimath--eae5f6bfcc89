# r4 port and verification

## Source and proof scope

The source is the standalone Lean supplement in public r4 at commit
`52533a2eb8629176099c7f2840878b93f5496d08`. The release checksums were checked
before copying. The source already includes the proof closure for the entire
report, including Fayers's completion theorem, the uniform Boolean
circuit constructions and the axiom audit. The port copies that development.
[Source supplement](https://github.com/egilburg/aimath/tree/52533a2eb8629176099c7f2840878b93f5496d08/real_corank_one_projection_monoids/lean)

## Port steps

1. Pin Lean `v4.37.1` and the matching Mathlib commit
   `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Commit the resolved dependency manifest.
   The project uses the same library trust boundary as the original export.
2. Use Lean module headers and public imports for the standalone library.
   Make definitions available where their bodies are required across modules.
   The splitting points preserve the order of the proof declarations.
   Helpers needed across splits receive public names. Helpers with a conflicting
   name in another module receive a distinct name.
3. Split the three oversized source modules at proof boundaries. An old module
   name on the last file continues to import the preceding pieces.

   | r4 module | Source modules after the split |
   | --- | --- |
   | `NC2Base` | `NC2MachineModel`, `NC2CircuitCombinators`, `NC2Base` |
   | `NC2Primitives` | `NC2ArithmeticCircuits`, `NC2Primitives` |
   | `NC2OptRankAndWord` | `NC2ComponentWords`, `NC2OptRankAndWord` |

4. Apply the Lean 4.37 compatibility changes to the proof terms. Update the
   strong-induction case labels and total-order instance, use local names for the pair of projections
   in the transverse-graph argument, and mark the real interpretation of the
   rational generator set as noncomputable. Use explicit gate cases where match expressions now
   cross a module boundary. Give the identified denominator-clearing proofs
   a bounded heartbeat increase for the new compiler.
5. Put the mathematical vocabulary and four headline statements in
   `Challenge.lean`. Its direct imports are Mathlib modules. Its only holes
   are the advertised theorem proofs. Put the matching proved declarations in
   `Solution.lean` and enumerate them in `comparator.json`. The complex
   constructions stay in the proof development. The three existential circuit
   witnesses in the public statement are the explicit families from r4.
6. Record the v0.4 project metadata, source links, and licence. Export the
   tracked project files to the report's directory on the shared
   [public Lean branch](https://github.com/egilburg/aimath/tree/lean). Use the
   full public proof commit when citing or submitting the project.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build and audit receipt

The full package built in the isolated preparation workspace with Lean
`v4.37.1` (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The public dependencies were built from their pinned sources. The build used
`LAKE_ARTIFACT_CACHE=false lake --no-cache build`, followed by
`lake env lean -DwarningAsError=true Audit.lean`.

The audit checked 90 declarations and reported 57 transitive axiom checks.
The only axioms reported were `Classical.choice`, `Quot.sound`, and
`propext`. This includes all four proved Comparator endpoints. The four
intentional theorem holes are confined to the Challenge. The proof sources
and pins used for this run are listed in [PROOF_SHA256SUMS](PROOF_SHA256SUMS).

Source-mode Comparator, including the independent kernels, is reproducible
with `lake comparator --paranoid` in a Linux checkout with bubblewrap.
