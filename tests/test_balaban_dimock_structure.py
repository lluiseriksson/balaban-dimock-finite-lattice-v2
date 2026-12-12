"""Zero-float pytest suite mirroring all 5 suites of verify_zero_float.py 1:1."""
from __future__ import annotations

import pathlib
import sys

SRC_DIR = pathlib.Path(__file__).resolve().parent.parent / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    targets = [
        pathlib.Path(vzf.__file__).resolve(),
        pathlib.Path(__file__).resolve(),
    ]
    res = vzf.audit_zero_float_ast(targets)
    assert res["status"] == "PASS"
    assert res["violations"] == 0


def test_suite_1_small_large_polymer_partition() -> None:
    res = vzf.suite_1_small_large_polymer_partition()
    assert res["status"] == "PASS"
    assert res["grid_subsets_factorized"] == 64


def test_suite_2_discrete_cube_oscillation_and_poincare() -> None:
    res = vzf.suite_2_discrete_cube_oscillation_and_poincare()
    assert res["status"] == "PASS"
    assert res["P2_gap"] == "2"
    assert res["P3_gap"] == "1"
    assert res["cube_gaps"] == {"Q_2_2": "2", "Q_2_3": "2", "Q_3_2": "1"}


def test_suite_3_axial_gauge_abelian_and_su2() -> None:
    res = vzf.suite_3_axial_gauge_abelian_and_su2()
    assert res["status"] == "PASS"


def test_suite_4_peierls_animals_and_dichotomies() -> None:
    res = vzf.suite_4_peierls_animals_and_dichotomies()
    assert res["status"] == "PASS"
    assert res["d4_n3_verified"] == 84
    assert res["peierls_4D_r"] == "512/545"
    assert res["beta_LF_100_lb"] == "96/101"


def test_suite_5_sharp_obstructions() -> None:
    res = vzf.suite_5_sharp_obstructions()
    assert res["status"] == "PASS"
    assert res["entropy_breakdown_q_quarter_N20"] == "5"


def test_run_all_suites_writes_summary() -> None:
    summary = vzf.run_all_suites()
    assert len(summary) == 6
    assert all(v["status"] == "PASS" for v in summary.values())
