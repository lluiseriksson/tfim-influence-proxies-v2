"""Pytest verification suite (zero-float AST audited, pytest -W error) for ARR-2026-483TABVBKH939V3Q v2."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit_clean() -> None:
    violations = ast_zero_float_audit.audit_tree(ROOT)
    assert violations == [], f"Zero-float audit violations: {violations}"


def test_suite_1_majorana_covariance_closure() -> None:
    res = exact_verify.verify_suite_1_majorana_covariance_closure()
    assert res["N=2"] == "exact_closure_and_parity_pass"
    assert res["N=3"] == "exact_closure_and_parity_pass"


def test_suite_2_small_sample_identifiability() -> None:
    res = exact_verify.verify_suite_2_small_sample_identifiability()
    assert res["aicc_penalties"]["n=5"] == "20"
    assert res["aicc_penalties"]["n=6"] == "10"
    assert res["aicc_penalties"]["n=8"] == "28/5"
    assert res["five_point_V2"] == "14"
    assert res["five_point_curvature_prefactor"] == "7/32"
    assert res["nonmonotone_pair_chi2_lb"] == "25/2"


def test_suite_3_davies_dirichlet_and_gronwall_refutations() -> None:
    res = exact_verify.verify_suite_3_davies_dirichlet_and_gronwall_refutations()
    assert res["witness_4_2a_R_X"] == "4"
    assert res["witness_4_2a_R_Z"] == "0"
    assert res["witness_4_2b_R_1D"] == "2"


def test_suite_4_tfim_n2_z2_selection_and_witness() -> None:
    res = exact_verify.verify_suite_4_tfim_n2_z2_selection_and_witness()
    assert res["X1_0"] == "0 (exact)"
    assert res["Z1_0_norm2"] == "8/25"
    assert res["R_Z2_even"] == "288/625"
    assert res["R_X2_odd"] == "16/25"
    assert res["R_Y2_odd"] == "16/25"


def test_suite_5_bogoliubov_dilution_and_l1_unitarity() -> None:
    res = exact_verify.verify_suite_5_bogoliubov_dilution_and_l1_unitarity()
    assert Fraction(res["l1_sum"]) <= 1
    assert Fraction(res["l2_sum"]) <= Fraction(res["amax"])
    assert Fraction(res["max_2mode_diff"]) <= Fraction(res["bound_4_amax"])


def test_run_all_completeness() -> None:
    summary = exact_verify.run_all()
    assert len(summary) == 5
