# Verification Report — ARR-2026-7X027P5YTZ9M88CK (v2)

- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (standalone zero-Mathlib; imports strictly `Init.Grind.Ring` and `Init.Grind.Ordered`).
- **Build Flags:** `lean -DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
- **Axiom Audit (`lean/AuditAxioms.lean`):** `38/38` theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- **AST Zero-Float Audit (`src/ast_zero_float_audit.py`):** `3` files checked (`src/ast_zero_float_audit.py`, `src/exact_verify.py`, `tests/test_verification.py`), `0` violations.
- **Exact Rational/SymPy Suite (`src/exact_verify.py`):** `6/6` suites passed (`data/exact_verification_report.json`).
- **Automated Tests (`pytest -W error -v`):** `7/7` passed.
- **50-Digit $L=\infty$ Free-Fermion Benchmark (`scripts/generate_figures.py`):** `data/tfim_toeplitz_benchmark.json`, `figures/fig1_parity_separation_and_mps.pdf`, `figures/fig2_tfim_phase_and_estimators.pdf`.
- **PDF Presentation & Hygiene Gate:** Bold vertical Page-1 left-margin `AIRR.SCIENCE` stamp verified by `check_pdf_presentation.py` (0 errors); zero legacy archive strings across PDF and repository.
