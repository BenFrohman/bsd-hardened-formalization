import BsdHardened.Semantics

/-!
# Axiom Audit

Prints the axioms of every public theorem in `BsdHardened` and `BsdHardened.Semantics`.
All outputs must contain only `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms BsdHardened.Continuation.isHasseWeilLFunctionHardened_unique_global
#print axioms BsdHardened.Continuation.piecewise_counterexample_rejected_by_hardened_hasseWeil
#print axioms BsdHardened.Continuation.point_perturbation_rejected_by_hardened_meromorphic
#print axioms BsdHardened.Continuation.hardened_meromorphic_unique_at_one
#print axioms BsdHardened.MordellWeil.hardened_bsd_entails_mordell_weil
#print axioms BsdHardened.MordellWeil.not_module_finite_int_rat
#print axioms BsdHardened.MordellWeil.openai_hidden_mw_vacuous_vs_hardened_nonvacuous
#print axioms BsdHardened.PeriodAndHeight.omegaDensity_eq_two_mul_realPeriodIntegrand
#print axioms BsdHardened.PeriodAndHeight.omegaIntegral_eq_realPeriod
#print axioms BsdHardened.PeriodAndHeight.polarizedPairing_eq_bilinear
#print axioms BsdHardened.PeriodAndHeight.isHeightPairingFor_unique
#print axioms BsdHardened.PeriodAndHeight.bsd_height_normalization_factor_two
#print axioms BsdHardened.ProofAttemptSpine.regulator_empty_eq_one
#print axioms BsdHardened.ProofAttemptSpine.analyticOrderAt_eq_zero_of_ne_zero
#print axioms BsdHardened.ProofAttemptSpine.module_finite_of_finite
#print axioms BsdHardened.ProofAttemptSpine.gzk_rankZero_bridge_reduction
#print axioms BsdHardened.ProofAttemptSpine.concrete_rankZero_model_verified
#print axioms BsdHardened.hardened_bundle
#print axioms BsdHardened.Semantics.intended_correspondence
#print axioms BsdHardened.Semantics.formal_claim_holds
#print axioms BsdHardened.Semantics.paper_claim_holds
