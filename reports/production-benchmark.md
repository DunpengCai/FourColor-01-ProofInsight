# Production certificate benchmark

The inputs are Cf001, Cf009 and Cf511 from the pinned Barish port, with rings of size 6, 10 and 14. Their original wrapper hashes and upstream source closure are in [the vendor manifest](production-vendor-scope.json).

Both arms run the same extracted and SHA-pinned generator body. The baseline uses the upstream Boolean check on the expanded checkpoint. The candidate proves the same final assertion from the compact check and the invariance of the packed contract rows. Both produce the corresponding `CfReducible` declaration. The native discovery rounds, initial and intermediate checks, and fixture audit are common.

The runner performs three alternating trials for each arm using a fresh object path. In each trial Lean checks the proof path from the exported reducibility declaration to the selected final lemma. The axiom audit allows the standard `propext`, `Classical.choice` and `Quot.sound` axioms. The runner requires a successful Lean process and records raw logs for each trial.

| Field | Meaning |
| --- | --- |
| Full and compact layout slots | Potential bit positions across all grades, including unset positions |
| Contract traces and checked representatives | Set bits in the actual contract bitset before and after low-half projection |
| Grade comparisons | Contract bitset rows compared by `covered` |
| Rounds and checkpoints | Native iteration and checkpoint counts from generator diagnostics |
| Checkpoint bytes | Sum of checkpoint row payload sizes as reported by the generator |
| OLean bytes | Output object file size for the full fixture, including the common proof audit |
| Final kernel milliseconds | Elapsed time around the generator's final `addDecl` call |
| Whole Lean milliseconds | Wall time of the direct Lean process, including imports and fixture audit |
| Peak working set | Windows peak working set for that direct Lean process |

The release verification report contains the measured counts and medians. The log archive includes the per-trial records, inputs, environment and raw Lean logs. Timings describe the sampled configurations on the recorded host. The compact check changes the final kernel rule within these certificates.
