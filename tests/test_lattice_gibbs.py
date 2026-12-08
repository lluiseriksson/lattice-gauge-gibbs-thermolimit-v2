#!/usr/bin/env python3
"""Pytest suite for ARR-2026-5SGNYDASRB9V9VF9 (v2) exact zero-float certificates."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_clean() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite_1_plaquette_geometry_and_animals() -> None:
    s1 = exact_verify.verify_suite_1_geometry()
    assert s1["torus_checks"]["d2_N3"]["closed_degree"] == 5
    assert s1["torus_checks"]["d4_N3"]["closed_degree"] == 21
    assert s1["torus_checks"]["d2_N2"]["matches_formula"] is False
    assert s1["animal_bounds"]["d2"]["4"]["exact"] == 76
    assert s1["animal_bounds"]["d4"]["2"]["exact"] == 20


def test_suite_2_dobrushin_positivity_and_marked_cancellation() -> None:
    s2 = exact_verify.verify_suite_2_polymers_and_dobrushin()
    assert s2["subsets_checked"] == 512
    assert s2["exact_marked_cancellation_ok"] is True
    assert Fraction(s2["Z_full_exact"]) > 0
    assert Fraction(s2["Z_free_exact"]) > 0
    assert Fraction(s2["min_Z_exact"]) > 0


def test_suite_3_su2_certificates_and_haar_moments() -> None:
    s3 = exact_verify.verify_suite_3_su2_and_haar()
    assert Fraction(s3["exp_half_taylor_upper"]) == Fraction(11607, 7040)
    assert Fraction(s3["su2_certificates"]["d2"]["beta_max"]) == Fraction(1, 125)
    assert Fraction(s3["su2_certificates"]["d4"]["beta_max"]) == Fraction(1, 600)
    assert s3["su2_haar_moments"]["0"] == 1
    assert s3["su2_haar_moments"]["2"] == 1
    assert s3["su2_haar_moments"]["4"] == 2
    assert s3["su2_haar_moments"]["6"] == 5
    assert s3["su2_haar_moments"]["8"] == 14
    assert s3["su2_haar_moments"]["3"] == 0


def test_suite_4_cauchy_modulus_and_two_plaquette_decay() -> None:
    s4 = exact_verify.verify_suite_4_cauchy_and_correlations()
    d2_q40 = Fraction(s4["single_plaquette_observables"]["d2"]["Delta_O_at_q"]["40"])
    d4_q40 = Fraction(s4["single_plaquette_observables"]["d4"]["Delta_O_at_q"]["40"])
    assert d2_q40 < Fraction(1, 100)
    assert d4_q40 < Fraction(1, 100)


def test_full_certificate_export_consistency() -> None:
    certs = exact_verify.run_all_verifications()
    assert certs["record_id"] == "ARR-2026-5SGNYDASRB9V9VF9"
    assert certs["version"] == "v2"
    assert len(certs["suite_1_geometry_and_animals"]["free_box_checks"]) == 8
