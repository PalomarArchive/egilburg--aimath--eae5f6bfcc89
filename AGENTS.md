# Public Lean projects

Maintain each formalization as a standalone Lake project directly under its
report slug on this branch. Use this format from the start of each project.

## Project and checks

- Commit the release toolchain, Lakefile and exact dependency manifest. Give
  the reader a complete project-local proof closure, pins for public
  dependencies, and reproducible build and verification commands.
- Use regular UTF-8 Lean files with module headers and at most 10,000 physical
  lines per file. The header exception applies to `lakefile.lean`.
- Put the documented mathematical statement surface in `Challenge.lean`,
  with trusted public imports and at most 1,000 lines and 100 KiB. Its listed
  theorem holes are deliberate. Prove the matching statements in
  `Solution.lean`, including every clause advertised as formalized.
- Supply `comparator.json` with the exact declarations and permitted axioms.
  Check the manuscript correspondence and run a clean build, a transitive
  axiom audit and the independent-kernel comparison. Record these results in
  the claim map and verification notes.
- Start `formalization.yaml` from the metadata section of
  [the defaults](formalization-defaults.yaml). Use the documented source
  types and relationships. Record the actual AI roles, human responsibility,
  license, scope, fidelity and review. Apply different credit or license
  terms when a particular work requires them.
- Check the entire committed checkout for the 500 MiB limit, regular Lean
  sources, and the conventional root license. Keep source and proof data in
  ordinary Git with third-party notices. Exclude submodules, LFS, caches and
  compiled outputs.

## Public links

Link each report edition to the full proof commit on this branch. Use
`tree/<proof-SHA>/<slug>` for the project and
`blob/<proof-SHA>/<slug>/<file>` for the claim map, audit, or Lean source.
The report's archived-edition link still uses its own manuscript tag.
Keep historical pins usable and use the moving branch only for discovery.
