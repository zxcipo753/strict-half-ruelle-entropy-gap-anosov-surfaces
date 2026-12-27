# A strict half-Ruelle entropy gap on closed Anosov surfaces

**Qian Peng and Peiwei Wu** · December 27, 2026  
Correspondence [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## Manuscript and companion

This edition pairs the [original manuscript](https://doi.org/10.5281/zenodo.25680541) with a revised partial Lean 4 formalization. The paper and its finite verifier retain their original bytes. The formalization notes below replace the companion appendix from version 1.1.0. The [concept DOI](https://doi.org/10.5281/zenodo.25680540) groups the editions.

The Lean result `SurfaceGap.couplingObstruction` starts from abstract path laws, Schur inequalities and endpoint limits. If the mean is at most one half, it equals one half. In any specified event of full measure the theorem gives a pair satisfying (20)–(21) and an interval on its forward path satisfying the scale and offset conditions in (30) and (37) with rise strictly below its length. The manuscript uses additional analysis to rule out such intervals. The earlier equality-only premise was equivalent to the strict conclusion given the other hypotheses. The revised theorem drops that premise.

The uniform surface gap and the fixed-width corollary remain outside Lean. After unpacking the companion, read `lean4/SCOPE.md` for hypotheses and limitations and `lean4/logs/statements.log` for the exact statements. The accompanying `lean4/README.md` credits the authors and describes the contributions of Antigravity and Codex.

## Result

Fix a smooth closed Riemannian surface whose unit-speed geodesic flow $G^t$ is Anosov. If $\mu$ is a semiclassical measure of normalized states with $\|(-h^2\Delta_g-1)u_h\|_2=o(h/\log(1/h))$, then

$$
h_{\mathrm{KS}}(\mu,G^1)\ge \left(\tfrac12+e_g\right)D_\mu
\ge \tfrac12 D_\mu+\varepsilon_g .
$$

Here $D_\mu$ is the mean positive Lyapunov exponent, and entropy is measured in nats per unit time. Both constants are positive and depend only on the metric. The result includes eigenfunctions, complex states, nonorientable surfaces and finite disjoint unions. It concerns the entropy of the entire measure, which may be nonergodic.

Section 9 proves a strict gap also under the residual bound $b_g h/\log(1/h)$ for some $b_g>0$. The argument gives no numerical value for the admissible width or the gap. It requires no sign condition on curvature.

## Reading the proof

An invariant measure can have full support and attain equality at half the Ruelle bound. The introduction gives an example built from Liouville measure and a closed geodesic. The proof identifies additional constraints on quantum limits.

| Sections | Main argument |
| --- | --- |
| 1–2 | Balance the Jacobi slopes, reweight the state with the change of time and propagate each observation to the midpoint. |
| 3–4 | Recover the half bound, then use two couplings to obtain the endpoint slopes in (21) and the oscillatory sum in (22). |
| 5 | Prove the uniform holes in (23). In the nonsmooth case the difference estimate (26) cancels the common shear term. |
| 6–8 | Apply the fourth moment in both directions, keeping all aligned rows in the selected cells. Porosity and additive expansion force a final slope incompatible with (21). |
| 9 | Estimate a time translation on a whole test so that the error is independent of the size of the partition. |

The earlier [half-Ruelle bound on closed Anosov manifolds](https://doi.org/10.5281/zenodo.25679613) provides context. The paper derives the surface half bound directly. External inputs include the regularity theorem of Hurder and Katok, Shmerkin's inverse theorem and the expansion theorem of He.

## Reproduction

For the archive edition, verify the six payloads against `SHA256SUMS.txt` and unpack `surface-gap-lean4.tar` alongside the manuscript. A source checkout already contains the `lean4/` directory. From the directory containing the manuscript, run

~~~sh
python3 -I -B verify.py
(cd lean4 && python3 -B check_bundle.py)
~~~

Both checks use the Python standard library with XZ support. The second checks the 55 manifest entries, 72 named roots and 34,603 exported declarations. It reads the recorded kernel results without rerunning the kernels. The reference hashes in `lean4/reference/manuscript.sha256` identify the [original repository snapshot with DOI metadata](https://github.com/zxcipo753/strict-half-ruelle-entropy-gap-anosov-surfaces/tree/95ad91f9d05ee0bec9ca01570eb5d6a192e3666c). The README and citation metadata have since changed.

To typeset a working copy of the manuscript, use `tectonic --only-cached main.tex` with a local cache of the LaTeX packages and Latin Modern fonts. The bibliography is included in the source.

The deterministic verifier runs **49,085 finite cases in 25 groups**. It checks rational Jacobi and contact identities, time changes, finite couplings, derivative counts, fourth moments on Fourier grids, graph and covering bounds, and the small-width estimates on model inputs. The Fourier grid attains the order in (32) while failing (23). The mixed-curvature Jacobi example is local.

These checks do not establish uniform estimates on a manifold, prove the external theorems, or justify the limiting argument. The entropy conclusions rest on the analytic proof.
