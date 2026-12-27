#!/usr/bin/env python3
"""Deterministic manifest auditor for bsd-hardened-formalization."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

REQUIRED_FIELDS = {"repository", "remediated_source", "theorems", "loopholes_closed", "rank_zero_spine"}


def validate_manifest(manifest_path: Path) -> list[str]:
    errors: list[str] = []
    if not manifest_path.exists():
        return [f"Manifest not found: {manifest_path}"]
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    missing = REQUIRED_FIELDS - set(data.keys())
    if missing:
        errors.append(f"Missing manifest fields: {sorted(missing)}")
    if len(data.get("loopholes_closed", [])) < 2:
        errors.append("Expected at least 2 closed loopholes in manifest")
    if len(data.get("theorems", [])) < 10:
        errors.append("Expected at least 10 theorems in manifest")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate hardened BSD formalization manifest.")
    parser.add_argument("--manifest", required=True, help="Path to JSON manifest")
    parser.add_argument("--dry-run", action="store_true", help="Validate without modifying files")
    args = parser.parse_args()

    errors = validate_manifest(Path(args.manifest))
    if errors:
        for e in errors:
            print(f"[FAIL] {e}", file=sys.stderr)
        return 1

    mode = "dry-run" if args.dry_run else "check"
    print(f"[PASS] Hardened BSD manifest validated ({mode}): {args.manifest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
