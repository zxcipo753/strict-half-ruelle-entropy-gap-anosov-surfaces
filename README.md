# A strict half-Ruelle entropy gap on closed Anosov surfaces

**Qian Peng and Peiwei Wu** · December 27, 2026  
Correspondence [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

**v1.1.0** adds a partial Lean 4 formalization. The theorem and corollary are unchanged from the [original manuscript, v1.0.0](https://doi.org/10.5281/zenodo.25680541).

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean scope](lean4/SCOPE.md) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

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

## What Lean proves

The key distinction is between choosing a pair of paths and proving how those paths grow.

* In [Selection](lean4/SurfaceGap/Selection.lean), `selectPair` assumes the path, mean, derivative and short increment hypotheses, including the two Schur inequalities. If $m \le 1/2$, it gives $m=1/2$ and finds a pair satisfying (20)–(21) in any prescribed event of full measure. It uses no saturation hypothesis.
* In [Endpoint](lean4/SurfaceGap/Endpoint.lean), `continueNearZero` proves that local saturation forces a regular path with the stated positive initial derivative to have slope one on $[a,1]$ for arbitrarily small $a>0$. This rules out the terminal slope in (21).

For `strictFromCouplings`, let $H$ denote all the hypotheses except `expand`. Then $H \Rightarrow (\mathrm{expand} \iff m>1/2)$. Lean proves the forward direction of the equivalence. In the reverse direction, the expansion condition holds vacuously because it applies only at equality. The couplings alone give no proof of strictness. Constructing the semiclassical laws and proving saturation remain part of the analytic argument. The uniform gap (1) and the fixed-width corollary are outside the formalization.

The [archived report](lean4/verification.json) records four successful checks covering the Lean build, module replay, paranoid replay and Nanoda. The 16 modules include the import module. The [72 named roots](lean4/logs/statements.log) comprise 63 theorems and nine definitions. Nanoda checked 34,603 declarations including dependencies. The only [axioms](lean4/logs/axioms.log) are `propext`, `Classical.choice` and `Quot.sound`. The [scope notes](lean4/SCOPE.md) describe the additional geometric, spectral, entropy and finite fourth moment results and their hypotheses.

## Reproduction

Run these commands from the repository root on a clean copy.

~~~sh
python3 -I -B verify.py
python3 -I -B verify_lean.py
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

Both scripts use the Python standard library. The manuscript requires LaTeX with Latin Modern fonts and includes its bibliography.

The [offline audit](verify_lean.py) checks the 53 manifest hashes, compares source locations and statements with the root inventory, decompresses the export, recounts declarations and checks the recorded axioms and replay logs. It does not rerun the kernels. The archived `lean4/check_bundle.py` and `lean4/verify_remote.py` files are empty, so use the root audit for integrity checks. The original reference hashes in `lean4/reference/manuscript.sha256` refer to the earlier manuscript.

The deterministic verifier runs **49,085 finite cases in 25 groups**. It checks rational Jacobi and contact identities, time changes, finite couplings, derivative counts, fourth moments on Fourier grids, graph and covering bounds, and the small-width estimates on model inputs. The Fourier grid attains the order in (32) while failing (23). The mixed-curvature Jacobi example is local.

These checks do not establish uniform estimates on a manifold, prove the external theorems, or justify the limiting argument. The entropy conclusions rest on the analytic proof.
