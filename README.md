# FourColor-01-ProofInsight

Lean 4 verifies palette symmetry, graph gluing over a separator, and their relation to the ring-trace interface of the pinned Barish port. The upstream adapter rewrites the actual C-reducibility condition through the extension spectrum while retaining its contract and Kempe coclosure. On lists with a nonzero first difference, the normalized partial trace precisely identifies a recolouring orbit. Lean checks a collision outside that domain. A second theorem proves that the actual C-reducibility obligation can test the normalized image of the contract traces. The normalization preserves each improper-headed trace.

See [the theorem manifest](theorem-manifest.json), [target](TARGET.md), and [contributions](CONTRIBUTIONS.md). For a release check from a clean checkout, run `scripts/verify.ps1` with the exact source SHA and a new external output directory. `scripts/build-paper.ps1` compiles and renders the article. PowerShell 7 on Windows, Python 3, elan, Git, latexmk, XeLaTeX, BibTeX and Poppler are required for the release workflow. The source ZIP and generated results are separate directories inside the archive.



## Compact final coverage in production certificates

The new certificate entry point reproduces the pinned upstream generator and selects one of two kernel proofs of the same final coverage proposition. The compact variant checks only the low member of each positive-grade pair and retains the fixed grade-zero case. Run the paired benchmark against the original configuration wrappers in `benchmarks/upstream-fixtures`. The variant keeps the native discovery loop, configuration data, initial check, and intermediate checks common to both arms. On the three selected upstream configurations, the compact layout reduces the contract positions checked in the final phase.


To reproduce the paired proof runs after building the manifest targets, run the following with PowerShell 7. Use a fresh output directory.

~~~powershell
.\scripts\Measure-Certificates.ps1 -LakeRoot . -FixtureRoot .\benchmarks\upstream-fixtures `
    -OutputDirectory ..\production-paired -Fixtures Cf001,Cf009,Cf511 -Trials 3
~~~

The full release verification also checks the source hashes, regenerates the command adapter, audits all listed theorems and repeats the measurements. The release includes the paired per-run data and the measured production trace counts. See the [benchmark method and field definitions](reports/production-benchmark.md).
