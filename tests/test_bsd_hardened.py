"""Unit tests for bsd-hardened-formalization Truth Gate and manifest scripts."""

from pathlib import Path
from scripts.verify_truth_gate import verify_lock, check_lean_sources
from scripts.audit_hardened_bsd import validate_manifest

ROOT = Path(__file__).resolve().parent.parent


def test_truth_gate_locked() -> None:
    errors = verify_lock(ROOT, require_locked=True)
    assert errors == [], f"Unexpected Truth Gate errors: {errors}"


def test_no_forbidden_lean_tokens() -> None:
    errors = check_lean_sources(ROOT)
    assert errors == [], f"Unexpected forbidden Lean tokens: {errors}"


def test_example_manifest_valid() -> None:
    errors = validate_manifest(ROOT / "examples/hardened_bsd_manifest.json")
    assert errors == [], f"Unexpected manifest errors: {errors}"
