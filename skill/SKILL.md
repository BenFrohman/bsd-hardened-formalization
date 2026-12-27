---
name: bsd-hardened-formalization
description: Build, audit, and replay the hardened Lean 4 Birch and Swinnerton-Dyer formalization and rank-0 algebraic spine.
---

# Hardened BSD Formalization Verification Skill

## Prerequisites
- `elan` / `lake` with `leanprover/lean4:v4.26.0`
- Python 3.9+ and `pytest`
- Zero credentials or network secrets required for local verification.

## Standard Verification Sequence
1. Fetch Mathlib cache and build all Lean targets:
   ```bash
   lake exe cache get && lake build
   ```
2. Verify the locked Semantics Truth Gate and standard-axioms-only audit:
   ```bash
   bash scripts/verify-lock.sh
   ```
3. Replay all 7 built Lean modules through external `lean4checker`:
   ```bash
   for mod in BsdHardened.ContinuationHardened BsdHardened.MordellWeilHardened BsdHardened.PeriodAndHeight BsdHardened.ProofAttemptSpine BsdHardened BsdHardened.Semantics BsdHardened.Axioms; do
     lake exe lean4checker "$mod"
   done
   ```
4. Run Python unit tests and deterministic CLI dry-run:
   ```bash
   PYTHONPATH=. pytest -v
   python3 scripts/audit_hardened_bsd.py --manifest examples/hardened_bsd_manifest.json --dry-run
   ```
