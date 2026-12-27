# A strict half-Ruelle entropy gap on closed Anosov surfaces

Qian Peng and Peiwei Wu  
Sole corresponding author: Qian Peng <qianpeng@student.unimelb.edu.au>

[Archived manuscript](https://doi.org/10.5281/zenodo.25680541) · [Research repository](https://github.com/zxcipo753/strict-half-ruelle-entropy-gap-anosov-surfaces) · Lean 4 companion L248

**Partial formalization.** The uniform half-Ruelle gap for quantum limits and the fixed-width quasimode corollary remain outside Lean. The [scope and assumptions](SCOPE.md) distinguish the results below from those claims.

## What changes at equality

The original fixed-path proof has a stronger hypothesis than the manuscript uses. [Rigidity](SurfaceGap/Rigidity.lean) proves that the old unguarded conditions can hold only at mean one. [Selection](SurfaceGap/Selection.lean) takes a different route. It recovers an expectation inequality from the short joint law and selects an equality pair with positive initial derivative on both paths. Only then does the proof of strictness invoke a local expansion hypothesis. The selection theorem itself requires no expansion.

## Further results

* [Spectral estimates](SurfaceGap/Spectral.lean) give finite spectral residual identities and a bound for translating a bounded observable along an isometric orbit.
* [Jacobi data and transverse geometry](SurfaceGap/Geometry.lean) give Wronskian conservation, slope ordering, a rectangle identity and a quantitative hole in the smooth case.
* [Entropy rates](SurfaceGap/Rates.lean) prove convergence for finite measurable observations and a lower bound from tube estimates along a subsequence. [Finite fibers](SurfaceGap/Fibers.lean) compare entropies by counting possible words.
* [Fourth moments](SurfaceGap/Moment.lean) expand complex sums, count nearby partners and bound the covering number of a graph image.

## Verification

The [report](verification.json) binds the project sources, [72 named roots](logs/declarations.json), [statements](logs/statements.log), [axiom reports](logs/axioms.log), kernel logs and compressed export. The 16 modules include the import root. Transitive dependency counts include Mathlib. The three allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The CPU12 launcher [verify_remote.sh](verify_remote.sh) restricts kernel work to the designated remote workspace. It checks pinned dependency revisions, rebuilds the project with warnings as errors, replays all modules and checks the same export with two kernels. The compressed stream is verified against the original digest before the raw file is removed.

For an offline integrity check, run these commands in this folder.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B check_bundle.py
~~~

The [unchanged finite verifier](reference/verify.py) and its [log](logs/companion.log) cover 49,085 cases in 25 groups. These tests are separate from the Lean proofs.
