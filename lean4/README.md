# A strict half-Ruelle entropy gap on closed Anosov surfaces

Qian Peng and Peiwei Wu  
Sole corresponding author: Qian Peng <qianpeng@student.unimelb.edu.au>

[Archived manuscript](https://doi.org/10.5281/zenodo.25680541) · [Research repository](https://github.com/zxcipo753/strict-half-ruelle-entropy-gap-anosov-surfaces) · Lean 4 companion

**Partial formalization.** The uniform half-Ruelle gap for quantum limits and the fixed-width quasimode corollary remain outside Lean. The [scope and assumptions](SCOPE.md) distinguish the results below from those claims.

## What changes at equality

[Selection](SurfaceGap/Selection.lean) proves a concrete obstruction. Assume the long and short laws in `couplingObstruction` and a mean m ≤ 1/2. Then m = 1/2. In any prescribed full-measure event, there is one pair of paths with the endpoint identities (20)–(21) and an interval on the forward path that satisfies (30) and (37) but has **strictly less than full rise**. This conclusion uses no expansion premise.

The previous equality-only implication was equivalent to the strict bound under the remaining hypotheses. It has been withdrawn. The [scope](SCOPE.md) explains the equivalence, gives a one-point example and identifies the analytic step needed to exclude the interval. The separate unguarded test in [Law](SurfaceGap/Law.lean) is retained as a diagnostic. [Rigidity](SurfaceGap/Rigidity.lean) shows that its assumptions force m = 1.

## Further results

* [Spectral estimates](SurfaceGap/Spectral.lean) give finite spectral residual identities and a bound for translating a bounded observable along an isometric orbit.
* [Jacobi data and transverse geometry](SurfaceGap/Geometry.lean) give Wronskian conservation, slope ordering, a rectangle identity and a quantitative hole in the smooth case.
* [Entropy rates](SurfaceGap/Rates.lean) prove convergence for finite measurable observations and a lower bound from tube estimates along a subsequence. [Finite fibers](SurfaceGap/Fibers.lean) compare entropies by counting possible words.
* [Fourth moments](SurfaceGap/Moment.lean) expand complex sums, count nearby partners and bound the covering number of a graph image.

## Verification

The [report](verification.json) binds the project sources, [72 named roots](logs/declarations.json), [statements](logs/statements.log), [axiom reports](logs/axioms.log), kernel logs and compressed export. The 16 modules include the import root. Transitive dependency counts include Mathlib. The three allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

This edition contains a fresh Linux build and new logs. The [launcher](verify_remote.sh) uses Lean 4.35.0, dependencies pinned by the Lake manifest and four threads. It rebuilds the project with warnings as errors, prints every statement and axiom list, replays the modules with leanchecker, and checks the lean4export 3.1.0 stream with leanchecker-paranoid and Nanoda. The [run record](logs/stages.json) lists commands and exit codes. The [environment record](logs/environment.json) gives package revisions and binary hashes.

Before either export replay, the driver adds a space between each numeric JSON field separator and its value. It checks equality of the parsed records. The [serialization record](logs/serialization.json) gives the exporter and replay digests. Both kernels read the same bytes recovered by decompressing the archive.

The distributed archive uses concatenated XZ streams to avoid incidental identifier matches in the compressed bytes. The [packaging record](logs/packaging.json) lists the chunk size and each compression preset in order. The launcher uses standard xz compression for a fresh run. Compare the decompressed stream when checking the replay input.

For a fresh run, copy the sources, configuration, reference directory, documentation and scripts to an empty Linux project directory. Provide the pinned checkouts with their built dependencies in `.lake/packages` and the tools listed in the environment record on the search path. Run `bash verify_remote.sh` with Python 3.13, Bash, Git, xz and GNU coreutils. The driver expects the project build, logs and exports to be absent.

For an offline integrity check from this directory, use Python 3.8 or later with xz support. The script checks the manifest, every axiom list, the statement inventory and the decompressed declaration stream. It does not rerun the kernels.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B check_bundle.py
~~~

The [unchanged finite verifier](reference/verify.py) and its [log](logs/companion.log) cover 49,085 cases in 25 groups. These tests are separate from the Lean proofs.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
