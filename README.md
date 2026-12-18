# Exact Spectral Transfer Kernels and an Intrinsic Entropy-Precision Frontier in Modular Crossed-Product Observer Algebras

**Paper:** [paper/main.pdf](paper/main.pdf) (47 pp.) · **Verifiers:** Python 3 Benchmark Suite (7 suites) + Auxiliary Lean `v4.36.0` (65 theorems, `0 sorry`) · **License:** MIT

This archive derives exact non-asymptotic second-order Araki relative-entropy transfer kernels on the positive-energy modular crossed-product corner $`\widehat{\mathcal{M}}`$ and solves the unrestricted variational clock-optimization problem natively inside $`(\widehat{\mathcal{M}}, \tau)`$. It characterizes how the tracial entropy deficit $`\Delta S = E_C - H(P)`$ governs both near-tracial pinning and the high-accuracy BKM curvature frontier.

![Intrinsic CLPW generalized-entropy-deficit frontier](assets/overview.png)
**Figure 3** ([paper/main.pdf](paper/main.pdf)): (a) Fractional BKM departure at modular frequency $`s = 1`$ versus generalized-entropy deficit $`\Delta S = D_{\mathrm{KL}}(P \,\|\, P_{\mathrm{eq}})`$ across clock families; (b) universal forbidden region and sharp $`\Delta S_{\min} \sim \varepsilon^{-1/2}`$ frontier governed by the Dirichlet Airy constant $`J_*`$.

## Main Results

| Result | Summary | Paper Section |
|---|---|---|
| **Two-sided spectral transfer kernels** | Exact non-asymptotic second-order Araki kernels on $`\widehat{\mathcal{M}}`$ separate forward factorized lifting ($`K_{\rho_C} < K_{\mathrm{BKM}}`$) from reverse $`\mathcal{E}_+^*`$-constrained minimum-BKM tangent lifting ($`K_P^{\mathrm{opt}} > K_{\mathrm{BKM}}`$). | Part I (§§2–4) |
| **Intrinsic CLPW entropy-precision frontier** | Solves the unrestricted variational clock problem via the tracial entropy deficit $`\Delta S = E_C - H(P)`$, establishing exact lower bounds and universal forbidden regions across all positive-energy clocks. | Part II (§5, Thms. 5.1, 5.3, 5.6) |
| **Two asymptotic regimes** | Near the tracial state ($`\Delta S \to 0^+`$), the local $`\sqrt{\Delta S}`$ slope is KL-controlled; as $`\varepsilon \downarrow 0`$, $`\Delta S = E_C - H(P)`$ makes the leading $`\varepsilon^{-1/2}`$ law mean-energy-driven with Dirichlet Airy constant $`J_* = \frac{16}{27}\lvert a_1 \rvert^3`$. | §5 |
| **Unbounded & unitary domain extensions** | Establishes $`\tanh(\epsilon Y)`$ convergence for unbounded observables and proves a block-triple unitary obstruction beyond factorized tangents. | §6 |

The intrinsic tracial entropy deficit linking clock energy $`E_C`$ and Shannon entropy $`H(P)`$ controls the high-accuracy frontier:

```math
\Delta S = E_C - H(P) = D_{\mathrm{KL}}(P \,\|\, P_{\mathrm{eq}}), \qquad J_* = \frac{16}{27}\lvert a_1 \rvert^3,
```

where $`a_1 \approx -2.33811`$ is the first zero of the Airy function $`\mathrm{Ai}`$. Note that fractional departures here measure proximity to the Bogoliubov–Kubo–Mori (BKM) relative-entropy curvature $`g_{\mathrm{BKM}}`$, not operational quantum Cramér–Rao error governed by the SLD/Bures metric $`g_{\mathrm{SLD}} < g_{\mathrm{BKM}}`$ (Fröb–Much `arXiv:2611.17948`). See [THEOREM_MAP.json](THEOREM_MAP.json) for full theorem correspondence.

## Quick Start / Reproduce

Requires Python 3.10+ with `numpy` and `scipy` (plus `matplotlib` for `make_figs.py`), and `elan` / Lean `v4.36.0` (pinned Mathlib `fc4f59e577`).

```bash
# 1. Verify bundle checksums
sha256sum -c SHA256SUMS.txt

# 2. Run 7 numerical benchmark suites and 17 fault-injection negative tests
python3 -B -O verify.py --json-out verify_results.out.json
python3 -B -O test_verify_negative.py

# 3. Build auxiliary Lean v4.36.0 package and run 65-theorem axiom audit
cd lean
lake build CLPWInfoGeom CLPWInfoGeom.AxiomAudit
lake env lean CLPWInfoGeom/AxiomAudit.lean

# 4. (Optional) Recompile the 47-page manuscript deterministically in UTC
cd ../paper
for _ in 1 2 3; do TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex -interaction=nonstopmode -halt-on-error main.tex; done
```

Expected outcome (recorded in [BUILD_RECEIPT.log](BUILD_RECEIPT.log)): all 7 numerical suites and `17/17` negative tests pass under `-B -O`, and `AxiomAudit.lean` prints `AXIOM AUDIT PASS: all 65 theorems strictly in [propext, Classical.choice, Quot.sound].`

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figs/*.pdf` — 47-page manuscript (`0` warnings, `0` overfulls) and 4 vector PDF figures.
- `assets/overview.png` — Preview rendering of Figure 3 (`paper/figs/fig3_clpw_entropy_frontier.pdf`).
- `lean/` — Auxiliary Lean `v4.36.0` package `CLPWInfoGeom` (5 proof modules + `AxiomAudit.lean`, 65 audited declarations).
- `verify.py`, `verify_results.json`, `test_verify_negative.py` — 7-suite numerical verifier and 17-case fault-injection suite (`-B -O`-safe).
- `make_figs.py` — Reproducible generator for all 4 vector PDF figures in `paper/figs/`.
- `THEOREM_MAP.json`, `BUILD_RECEIPT.log`, `MANIFEST.json`, `SHA256SUMS.txt` — Theorem scope map, build receipt, metadata, and checksums.

## Verification Scope & Trust Boundary

- **Proved analytically on paper (NOT formalized in Lean):** Takesaki's crossed product, Tomita–Takesaki modular theory, Haagerup's trace, Araki perturbation theory, the operator-level BKM completion $`(\mathfrak{T}_D, Q_D^{1/2})`$, and the unrestricted Prokhorov/mollification compactness proof of Theorem 5.6.
- **Auxiliary Lean `v4.36.0` package (`CLPWInfoGeom`):** Strictly auxiliary—machine-checks 65 scalar, finite-sum, convexity, and Mathlib `MeasureTheory.Measure` Bochner-integral inequalities under strictly `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 native_decide`).
- **Numerical benchmarks (`verify.py`):** Independently validates 7 finite-dimensional and continuous-clock benchmark configurations and rejects `17/17` injected faults (`test_verify_negative.py`). Full scope details live in [THEOREM_MAP.json](THEOREM_MAP.json) and Appendix B of [paper/main.pdf](paper/main.pdf).

## Citation & Provenance

```bibtex
@misc{whetstone2026clpw,
  author = {Whetstone Math},
  title  = {Exact Spectral Transfer Kernels and an Intrinsic Entropy-Precision Frontier in Modular Crossed-Product Observer Algebras},
  year   = {2026},
  month  = dec,
  note   = {Companion archive crossed-product-clpw-info-geometry-v5; contact: whetstone@outside-context.dev}
}
```

**Authorship and AI Assistance:** This manuscript, its numerical scripts, and the auxiliary Lean 4 modules were primarily generated and revised via an AI-assisted mathematical research workflow under human direction. Independent line-by-line human verification of every operator-algebraic step has not been performed; analytical arguments should be checked directly alongside the reproducible artifacts in this bundle.

Released under the MIT License.
