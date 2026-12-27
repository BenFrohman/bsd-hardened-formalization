import BsdHardened.ContinuationHardened
import BsdHardened.MordellWeilHardened
import BsdHardened.PeriodAndHeight
import BsdHardened.ProofAttemptSpine

/-!
# BsdHardened Root Module

Aggregates all hardened continuation, explicit Mordell–Weil, real-period,
Néron–Tate height, and rank-0 proof-attempt spine theorems into a single certified bundle.
-/

namespace BsdHardened

open Filter Topology MeasureTheory
open BsdHardened.Continuation BsdHardened.MordellWeil
open BsdHardened.PeriodAndHeight BsdHardened.ProofAttemptSpine

/-- Complete certified theorem bundle for `BsdHardened`. -/
theorem hardened_bundle :
    (∀ f L₁ L₂ Γ w,
      IsHasseWeilLFunctionHardened f L₁ Γ w →
      IsHasseWeilLFunctionHardened f L₂ Γ w →
      L₁ = L₂ ∧ analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
        ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1) ∧
    (∀ F : ℂ → ℂ, Differentiable ℂ F →
      let L : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then F s else F s + 1
      OpenAI_LocalHasseWeilAnalytic F L ∧
      ∀ Γ w, ¬ IsHasseWeilLFunctionHardened F L Γ w) ∧
    (∀ F : ℂ → ℂ, Differentiable ℂ F →
      let L : ℂ → ℂ := fun s => if s = 0 then F 0 + 1 else F s
      OpenAI_HasMeromorphicContinuation F L ∧ ¬ HasMeromorphicContinuationHardened F L) ∧
    (∀ (G : Type) [AddCommGroup G] (CoreFormula : Module.Finite ℤ G → Prop),
      Hardened_BSD_ExplicitMW G CoreFormula → Module.Finite ℤ G) ∧
    (OpenAI_BSD_WithHiddenMW ℚ (fun _ => False) ∧ ¬ Hardened_BSD_ExplicitMW ℚ (fun _ => True)) ∧
    (∀ W : WeierstrassCurve ℝ, omegaIntegral W = realPeriod W) ∧
    (∀ (M : Type) [AddCommGroup M] (h : M → ℝ) (b₁ b₂ : M →ₗ[ℤ] M →ₗ[ℤ] ℝ),
      IsHeightPairingFor h b₁ → IsHeightPairingFor h b₂ → b₁ = b₂) ∧
    (HardenedRankZeroBSD concreteModel11a1 ∧
      ∀ D : RankZeroBSDData, HardenedRankZeroBSD D ↔
        (IsHasseWeilLFunctionHardened D.f D.L D.Γ D.w ∧
         D.L 1 ≠ 0 ∧
         Finite D.G ∧
         D.L 1 = (((D.Ω * (D.shaOrder : ℝ) * (D.cTam : ℝ)) / ((Nat.card D.G : ℝ) ^ 2) : ℝ) : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f L₁ L₂ Γ w h₁ h₂
    exact isHasseWeilLFunctionHardened_unique_global h₁ h₂
  · intro F hF
    exact piecewise_counterexample_rejected_by_hardened_hasseWeil F hF
  · intro F hF
    exact point_perturbation_rejected_by_hardened_meromorphic F hF
  · intro G _ CoreFormula h
    exact hardened_bsd_entails_mordell_weil h
  · exact openai_hidden_mw_vacuous_vs_hardened_nonvacuous
  · intro W
    exact omegaIntegral_eq_realPeriod W
  · intro M _ h b₁ b₂ h₁ h₂
    exact isHeightPairingFor_unique h₁ h₂
  · exact ⟨concrete_rankZero_model_verified, gzk_rankZero_bridge_reduction⟩

end BsdHardened
