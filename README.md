# Semi-Infinite Conditional Mutual Information in 1D Quantum Spin Chains (v2)

**AIRR.SCIENCE Record:** [`ARR-2026-7X027P5YTZ9M88CK`](https://airr.science/papers/ARR-2026-7X027P5YTZ9M88CK/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Release Tag:** `v1.0.1` | **License:** MIT (code & Lean), CC-BY-4.0 (manuscript), CC0-1.0 (data)

## Overview

Self-contained Version 2 upgrade of `ARR-2026-7X027P5YTZ9M88CK`, establishing:

1. **Exact Semi-Infinite Cancellation, Two-Site Averaging & Cat-State Obstruction (`SemiInfiniteCMICore.lean`):** odd-width exact cancellation, even-width unaveraged systematic bias $S_1 - S_0$ and two-shift cure, SSA monotonicity/discrete convexity/telescoping, ferromagnetic GHZ $\ln 2$ obstruction, and Fawzi--Renner / A-CMI algebraic recovery bridge.
2. **Universal Quadratic Decay Law ($\xi_{\mathrm{CMI}} = \xi_{\mathrm{full}}/2$) & $\mathbb{Z}_2$-Parity Separation (`MPSParitySeparation.lean`):** exact $d=2,\chi=2$ no-even-dominance constraint $\lambda_e=\lambda_+\lambda_-$, $(p_0,p_1)$-independent KMS $\chi^2$-divergence identity $\chi^2_{\mathrm{KMS}}(w)=\lambda_e^{2w}+\lambda_+^{2w}+\lambda_-^{2w}$, closed-form Bell-diagonal MPS family with non-asymptotic sandwich $\frac{1}{2}\lambda_{\max}^{2w}\le I\le 3\lambda_{\max}^{2w}$, and exact rational witnesses separating all three parity regimes (plus a zero-even counterexample $\lambda_e=0$, $\lambda_+=24/25$).
3. **Pre-Asymptotic Estimator Theory & Half-Shifted Richardson Estimator:** exact two/three-mode Turán log-convexity, naive OLS A-CMI failure under power-law prefactors, and pure cubic polynomial proof ($160w^3+628w^2+788w+317>0$) that $\alpha_{\mathrm{safe}}(w) = (w+\frac{3}{2})r(w+1)-(w+\frac{1}{2})r(w) < \alpha_\infty$ for all $w\ge 1$ with $O(w^{-3})$ accuracy.
4. **Exact Thermodynamic-Limit ($L=\infty$) 1D TFIM Free-Fermion Toeplitz--CTM Verification:** exact large-$h$ rational perturbation ($I(1;h)\sim\frac{\ln 2}{8}h^{-2}$, $I(2;h)\sim\frac{1}{16}h^{-4}$), 50-digit $L=\infty$ phase scan ($h\in\{3.0,2.0,1.5,1.2,1.05,1.005\}$, $w\le 40$), and complete reconciliation of every Version 1 datum.

## Quick Verification

```bash
# 1. Standalone Zero-Mathlib Lean 4.36.0 Build & 38-Theorem Axiom Audit
cd lean
lean -DwarningAsError=true -o SemiInfiniteCMICore.olean SemiInfiniteCMICore.lean
LEAN_PATH=. lean -DwarningAsError=true -o MPSParitySeparation.olean MPSParitySeparation.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST Zero-Float Audit, Exact Rational/SymPy Suite, and Pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
