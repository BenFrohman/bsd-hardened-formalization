# Hardened Lean 4 Formalization of the Birch and Swinnerton-Dyer Statement

[![Lean CI](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/truth-gate.yml)
[![Python CI](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/python-ci.yml/badge.svg)](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/python-ci.yml)
[![Citation check](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/citation-check.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25735335.svg)](https://doi.org/10.5281/zenodo.25735335)
[![Kernel certificate](https://github.com/BenFrohman/bsd-hardened-formalization/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/bsd-hardened-formalization/actions/runs/52439396440)

Grok-Verified Audit and Remediation of OpenAI's Christmas Day 2026 Birch and Swinnerton-Dyer Formalizations (`openai/math` PR #11, commit `0364b3e06d1c3b91010358658966a9ae79491f15`), built directly on our companion adversarial audit [BenFrohman/openai-bsd-adversarial-audit](https://github.com/BenFrohman/openai-bsd-adversarial-audit) (DOI: [10.5281/zenodo.25686806](https://doi.org/10.5281/zenodo.25686806)).

This repository formalizes a hardened Lean 4 statement of the Birch and Swinnerton-Dyer (BSD) conjecture that closes both formalization loopholes proven by counterexample in the companion audit, retains all four verified structural soundness invariants, and establishes an honest, kernel-verified rank-0 algebraic reduction spine isolating the exact remaining Gross--Zagier--Kolyvagin analytic and Tate--Shafarevich bridge hypotheses. It does not claim an unconditional proof of the BSD conjecture.

## Summary of Kernel-Verified Results

| Module | Theorem | What Is Proved |
|---|---|---|
| `BsdHardened/ContinuationHardened.lean` | `isHasseWeilLFunctionHardened_unique_global` | Global uniqueness on all of `ℂ` plus identical `analyticOrderAt · 1` and `iteratedDeriv n · 1` under `IsHasseWeilLFunctionHardened` (entire + completed functional equation). |
| `BsdHardened/ContinuationHardened.lean` | `piecewise_counterexample_rejected_by_hardened_hasseWeil` | The exact piecewise counterexample satisfying OpenAI's `NumberFieldBSD.IsHasseWeilLFunction` is strictly rejected by `IsHasseWeilLFunctionHardened`. |
| `BsdHardened/ContinuationHardened.lean` | `point_perturbation_rejected_by_hardened_meromorphic` | The exact single-point perturbation satisfying OpenAI's `FCStrongBSD.HasMeromorphicContinuation` is strictly rejected by `HasMeromorphicContinuationHardened`. |
| `BsdHardened/ContinuationHardened.lean` | `hardened_meromorphic_unique_at_one` | Local uniqueness, `analyticOrderAt · 1`, and `iteratedDeriv n · 1` under `HasMeromorphicContinuationHardened`. |
| `BsdHardened/MordellWeilHardened.lean` | `hardened_bsd_entails_mordell_weil` | `Hardened_BSD_ExplicitMW` logically entails `Module.Finite ℤ G`. |
| `BsdHardened/MordellWeilHardened.lean` | `openai_hidden_mw_vacuous_vs_hardened_nonvacuous` | On `G = ℚ` (proved `¬ Module.Finite ℤ ℚ`), OpenAI's hidden-typeclass schema vacuously validates `False` while `Hardened_BSD_ExplicitMW` rejects even `True`. |
| `BsdHardened/PeriodAndHeight.lean` | `omegaIntegral_eq_realPeriod` | Exact equality between the fiber-sum real period `omegaIntegral` and square-root period `realPeriod` on every `WeierstrassCurve ℝ`. |
| `BsdHardened/PeriodAndHeight.lean` | `isHeightPairingFor_unique` & `bsd_height_normalization_factor_two` | Uniqueness of the symmetric `ℤ`-bilinear Néron--Tate height pairing and exact factor-of-2 compatibility with Silverman's canonical height. |
| `BsdHardened/ProofAttemptSpine.lean` | `regulator_empty_eq_one` & `analyticOrderAt_eq_zero_of_ne_zero` | Empty `0 × 0` rank-0 regulator determinant equals `1`; non-vanishing `L(1) ≠ 0` forces `analyticOrderAt L 1 = 0` and leading term `L(1)`. |
| `BsdHardened/ProofAttemptSpine.lean` | `gzk_rankZero_bridge_reduction` | Exact algebraic equivalence between `HardenedRankZeroBSD D` and the four remaining Gross--Zagier--Kolyvagin hypotheses: global hardened continuation, `L(1) ≠ 0`, `Finite G`, and `L(1) = Ω · |Sha| · c_tam / |G|²`. |
| `BsdHardened/ProofAttemptSpine.lean` | `concrete_rankZero_model_verified` | Unconditional verification of `HardenedRankZeroBSD` on `concreteModel11a1` (`G = ZMod 5`, `c_tam = 5`, `|Sha| = 1`, `Ω = 1`, `L(1) = 1/5`). |
| `BsdHardened/Semantics.lean` | `intended_correspondence` & `paper_claim_holds` | Non-trivial semantic equivalence locking `formal_claim` to the independent literal transcription `paper_claim` of Theorem 2.1 in `paper/main.tex`. |

## Repository Layout

```text
BsdHardened/
  ContinuationHardened.lean   # Hardened Hasse-Weil & meromorphic predicates + counterexample rejections
  MordellWeilHardened.lean    # Explicit Mordell-Weil finite generation & Q vacuity separation
  PeriodAndHeight.lean        # Real-period equality & Neron-Tate height uniqueness/normalization
  HigherRankAndParity.lean    # Higher-rank height pairing, root numbers and rank-1 reduction
  ProofAttemptSpine.lean      # Rank-0 BSD algebraic reduction spine & concrete 11a1 model verification
  Semantics.lean              # Locked Truth Gate correspondence (formal_claim <-> paper_claim)
  Axioms.lean                 # #print axioms audit across all 46 public theorems
BsdHardened.lean              # Root bundle aggregator
paper/
  main.tex                    # Manuscript source
  references.bib              # Scholarly bibliography (16 references)
  main.pdf                    # Compiled manuscript PDF
scripts/
  verify_truth_gate.py        # Truth Gate hash, source-token, and axiom checker
  verify-lock.sh              # One-command build + Truth Gate + axiom verification
  audit_hardened_bsd.py       # Deterministic manifest validator CLI
  citation_check.py           # CITATION.cff and bibliography checker
examples/
  hardened_bsd_manifest.json  # Example manifest for deterministic dry-run
tests/
  test_bsd_hardened.py        # Pytest suite
skill/
  SKILL.md                    # Drop-in agent verification skill
```

## Local Verification (Single Rebuild Command)

Toolchain: `leanprover/lean4:v4.26.0` with Mathlib `v4.26.0` and `lean4checker v4.26.0`. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

```bash
lake exe cache get && bash scripts/verify-lock.sh
```

External kernel replay across all 8 modules:

```bash
for mod in BsdHardened.ContinuationHardened BsdHardened.MordellWeilHardened BsdHardened.PeriodAndHeight BsdHardened.ProofAttemptSpine BsdHardened.HigherRankAndParity BsdHardened BsdHardened.Semantics BsdHardened.Axioms; do
  lake exe lean4checker "$mod"
done
```

## Citation

If you use this repository, Lean 4 formalization, or manuscript, please cite it using `CITATION.cff` or the BibTeX entry below.

- **Companion Audit Zenodo DOI:** [10.5281/zenodo.25686806](https://doi.org/10.5281/zenodo.25686806)
- **Zenodo DOI (this repository):** [10.5281/zenodo.25735335](https://doi.org/10.5281/zenodo.25735335) (version 1.0.1, December 28, 2026). Concept DOI: [10.5281/zenodo.25687145](https://doi.org/10.5281/zenodo.25687145). See `CITATION.cff` for machine-readable metadata.
- **Machine-checked kernel certificate:** [GitHub Actions run 52439396440](https://github.com/BenFrohman/bsd-hardened-formalization/actions/runs/52439396440), artifact `kernel-certificate`, on commit `e7dfcb24c88be4fe79c4c69a2062eb88498f9317`: 77 theorems, 0 `sorry`, axioms within `propext`, `Classical.choice`, `Quot.sound`, stock `lean4checker` replay, replay-coverage gate 8 of 8 source modules replayed (PASS).

```bibtex
@software{frohman2026bsdhardened,
  author  = {Frohman, Benjamin Stanley},
  title   = {Hardened Lean 4 Formalization of the Birch and Swinnerton-Dyer Statement (Grok-Verified Audit and Remediation of OpenAI's Christmas Day 2026 Release)},
  year    = {2026},
  version = {1.0.1},
  url     = {https://github.com/BenFrohman/bsd-hardened-formalization},
  doi     = {10.5281/zenodo.25735335},
  license = {Apache-2.0}
}
```

## Author and License

Sole Author: **Benjamin Stanley Frohman** (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)).
Licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`).
