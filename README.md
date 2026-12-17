# Exact Spectral Transfer Kernels and an Intrinsic Entropy-Precision Frontier in Modular Crossed-Product Observer Algebras

Publication and reproducibility bundle (`crossed-product-clpw-info-geometry-v4`) accompanying the manuscript by **Whetstone Math** (`whetstone@outside-context.dev`).

## Contents

- `paper/main.tex`, `paper/main.pdf` — Complete 47-page LaTeX manuscript and deterministic UTC PDF (0 warnings, 0 overfull/underfull hboxes), with vector figures in `paper/figs/`.
- `lean/` — Standalone Lean 4.36.0 package `CLPWInfoGeom` (pinned Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), comprising five proof modules (`FiniteHierarchy`, `MeasureTransfer`, `CorrelatedDuality`, `CLPWEntropyFrontier`, `UnboundedClosure`) and a compile-time `Lean.collectAxioms` audit (`AxiomAudit.lean`) covering all 65 public `theorem` declarations strictly in `[propext, Classical.choice, Quot.sound]`.
  - **Scope:** Lean verifies the scalar, finite-sum, and Mathlib `MeasureTheory.Measure` Bochner-integral inequalities underlying the paper. All operator-algebraic and Tomita-Takesaki constructions are proved analytically in `paper/main.tex`.
- `verify.py`, `verify_results.json` — Standalone Python numerical verification suite (7 focused configurations, zero bare `assert` statements, safe under `python3 -B -O`).
- `test_verify_negative.py` — 17 injected-fault negative/mutation tests confirming that every numerical gate in `verify.py` fires with its expected `VerificationError` under `python3 -B -O`.
- `make_figs.py` — Script regenerating all four vector PDF figures in `paper/figs/`.
- `THEOREM_MAP.json`, `MANIFEST.json`, `BUILD_RECEIPT.log`, `SHA256SUMS.txt` — Machine-readable theorem correspondence, bundle metadata, build receipts, and SHA-256 integrity manifest.

## Reproducing All Checks

### 1. Checksum Integrity
```bash
sha256sum -c SHA256SUMS.txt
```

### 2. Numerical Verification & Negative Mutation Tests (`-B -O`)
Requires Python 3.10+, `numpy`, and `scipy` (plus `matplotlib` for `make_figs.py`):
```bash
python3 -B -O verify.py
python3 -B -O test_verify_negative.py
```

### 3. Lean 4.36.0 Build & Axiom Audit
Requires `elan` / Lean `v4.36.0` (see `lean/lean-toolchain` and `lean/lake-manifest.json`):
```bash
cd lean
lake build CLPWInfoGeom CLPWInfoGeom.AxiomAudit
lake env lean CLPWInfoGeom/AxiomAudit.lean
```
Expected final line:
```
AXIOM AUDIT PASS: all 65 theorems strictly in [propext, Classical.choice, Quot.sound].
```

### 4. Recompiling the Manuscript
```bash
cd paper
TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex -interaction=nonstopmode -halt-on-error main.tex
TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex -interaction=nonstopmode -halt-on-error main.tex
TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
