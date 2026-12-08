"""Pytest suite for ARR-2026-7X027P5YTZ9M88CK (v2) — strictly zero-float."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit  # noqa: E402
import exact_verify  # noqa: E402


def test_ast_zero_float_audit() -> None:
    res = ast_zero_float_audit.run_audit(ROOT)
    assert res["passed"], f"Zero-float violations: {res['violations']}"
    assert len(res["checked_files"]) >= 3


def test_suite1_semi_infinite_cancellation_and_averaging() -> None:
    out = exact_verify.suite1_semi_infinite_cancellation_and_averaging()
    assert out["odd_cancellation_exact"] is True
    assert out["even_averaged_bias_zero"] is True
    assert out["dimerized_witness_bias"] == "1/2"


def test_suite2_d2_chi2_mps_and_kms_chi2() -> None:
    out = exact_verify.suite2_general_d2_chi2_mps_and_kms_chi2()
    assert out["d2_chi2_lam_e_eq_lam_p_lam_m"] is True
    assert out["kms_chi2_p_independence_symbolic"] is True
    assert out["pythagorean_witness_exact_charpoly_widths"] == [1, 2, 3]
    assert out["zero_even_witness"]["lam_p"] == "24/25"


def test_suite3_bell_diagonal_three_regimes() -> None:
    out = exact_verify.suite3_bell_diagonal_three_regime_separation()
    assert out["regime_A_odd_dominated"]["lam_p"] == "41/49"
    assert out["regime_B_tfim_coincidence"]["lam_e"] == "49/81"
    assert out["regime_C_even_dominated"]["lam_e"] == "7/9"


def test_suite4_multimode_turan_and_richardson() -> None:
    out = exact_verify.suite4_multimode_turan_and_richardson_bounds()
    assert out["strict_descent_verified_w_1_to_20"] is True
    assert out["artanh_descent_numerator"] == "160*w**3 + 628*w**2 + 788*w + 317"


def test_suite5_tfim_large_h_toeplitz_series() -> None:
    out = exact_verify.suite5_tfim_large_h_exact_toeplitz_series()
    assert out["w2_leading_cmi_coeff"] == "k**4/16"
    assert out["g0_coeffs"]["2"] == "-1/4"


def test_suite6_exact_finite_chain_tfim() -> None:
    out = exact_verify.suite6_exact_finite_chain_tfim_kramers_wannier()
    assert out["L2_ground_energy"] == "-13/5"
    assert out["L2_Z2_even_parity"] is True
