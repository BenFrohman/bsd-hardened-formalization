import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Hardened Continuation Predicates for the Birch and Swinnerton-Dyer Statement

Remediates both continuation loopholes discovered in `openai/math` PR #11
(merge commit `0364b3e06d1c3b91010358658966a9ae79491f15`, Dec 25, 2026) and
documented in `BenFrohman/openai-bsd-adversarial-audit`:

1. `IsHasseWeilLFunctionHardened` replaces `NumberFieldBSD.IsHasseWeilLFunction`'s
   local-only analyticity on `{s | 1 < s.re ∨ s = 1}` with global holomorphicity on
   all of `ℂ` together with explicit completed functional-equation compatibility
   `Γ s * L s = w * (Γ (2 - s) * L (2 - s))`.
2. `HasMeromorphicContinuationHardened` replaces `FCStrongBSD.HasMeromorphicContinuation`'s
   unconstrained `MeromorphicAt` predicate with removable-singularity normalization:
   whenever `L` admits a finite punctured limit at `z`, `L` must be analytic at `z`.
-/

namespace BsdHardened.Continuation

open Filter Topology Set

/-- Global meromorphicity on `ℂ`: meromorphic at every point `z : ℂ`. -/
abbrev Meromorphic (L : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, MeromorphicAt L z

/-- Original weak local continuation predicate from `openai/math` `NumberFieldBSD.lean`. -/
def OpenAI_LocalHasseWeilAnalytic (f L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re ∨ s = 1} ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = f s

/-- Original weak meromorphic continuation predicate from `openai/math` `FCStrongBSD.lean`. -/
def OpenAI_HasMeromorphicContinuation (f L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = f s

/-- **Hardened Predicate 1**: Global holomorphic continuation on all of `ℂ` matching `f`
on `Re s > 3/2` and satisfying the completed functional equation
`Γ s * L s = w * (Γ (2 - s) * L (2 - s))` for all `s : ℂ`. -/
def IsHasseWeilLFunctionHardened (f L Γ : ℂ → ℂ) (w : ℂ) : Prop :=
  Differentiable ℂ L ∧
  (∀ s : ℂ, 3 / 2 < s.re → L s = f s) ∧
  (∀ s : ℂ, Γ s * L s = w * (Γ (2 - s) * L (2 - s)))

/-- **Hardened Predicate 2**: Global meromorphic continuation on `ℂ` with removable-singularity
normalization (forbidding single-point value glitches where a finite punctured limit exists)
and agreement with `f` on `Re s > 3/2`. -/
def HasMeromorphicContinuationHardened (f L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧
  (∀ z : ℂ, (∃ c : ℂ, Tendsto L (𝓝[≠] z) (𝓝 c)) → AnalyticAt ℂ L z) ∧
  (∀ s : ℂ, 3 / 2 < s.re → L s = f s)

private lemma isOpen_rightHalfPlane (a : ℝ) : IsOpen {s : ℂ | a < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma tendsto_add_inv_nat (z : ℂ) :
    Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 z) := by
  have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
  simpa using (tendsto_const_nhds (x := z)).add h0c

/-- **Hardened Theorem 1 (Global Uniqueness + Local Invariants at `s = 1`)**:
Any two functions satisfying `IsHasseWeilLFunctionHardened f · Γ w` are identically equal
on all of `ℂ`, and therefore share identical `analyticOrderAt · 1` and `iteratedDeriv n · 1`
for every `n : ℕ`. -/
theorem isHasseWeilLFunctionHardened_unique_global {f L₁ L₂ Γ : ℂ → ℂ} {w : ℂ}
    (h₁ : IsHasseWeilLFunctionHardened f L₁ Γ w)
    (h₂ : IsHasseWeilLFunctionHardened f L₂ Γ w) :
    L₁ = L₂ ∧
    analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
    ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1 := by
  have hAn₁ : AnalyticOnNhd ℂ L₁ univ := fun z _ => h₁.1.analyticAt z
  have hAn₂ : AnalyticOnNhd ℂ L₂ univ := fun z _ => h₂.1.analyticAt z
  have hEv : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    filter_upwards [(isOpen_rightHalfPlane (3 / 2)).mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)]
      with s hs
    rw [h₁.2.1 s hs, h₂.2.1 s hs]
  have hUniv : EqOn L₁ L₂ univ :=
    hAn₁.eqOn_of_preconnected_of_eventuallyEq hAn₂ isPreconnected_univ (mem_univ (2 : ℂ)) hEv
  have hEq : L₁ = L₂ := funext fun z => hUniv (mem_univ z)
  subst hEq
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-- **Hardened Theorem 2 (Explicit Rejection of the Piecewise Counterexample)**:
For every entire `F : ℂ → ℂ`, the exact piecewise counterexample
`L s := if (1 / 2 : ℝ) < s.re then F s else F s + 1` from `openai-bsd-adversarial-audit`
satisfies OpenAI's `OpenAI_LocalHasseWeilAnalytic F L` yet is strictly rejected by
`IsHasseWeilLFunctionHardened F L Γ w` for every `Γ` and `w`. -/
theorem piecewise_counterexample_rejected_by_hardened_hasseWeil
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    let L : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then F s else F s + 1
    OpenAI_LocalHasseWeilAnalytic F L ∧
    ∀ (Γ : ℂ → ℂ) (w : ℂ), ¬ IsHasseWeilLFunctionHardened F L Γ w := by
  dsimp only
  set L : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then F s else F s + 1
  have hEqHalf : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → L s = F s := fun s hs => if_pos hs
  have hLocal : OpenAI_LocalHasseWeilAnalytic F L := by
    refine ⟨fun z hz => ?_, fun s hs => hEqHalf s (by linarith)⟩
    have hz_gt : (1 / 2 : ℝ) < z.re := by
      rcases hz with hz | rfl
      · linarith
      · norm_num
    have hEv : L =ᶠ[𝓝 z] F := by
      filter_upwards [(isOpen_rightHalfPlane (1 / 2)).mem_nhds hz_gt] with s hs
      exact hEqHalf s hs
    exact (hF.analyticAt z).congr hEv.symm
  have hNotCont : ¬ ContinuousAt L (1 / 2 : ℂ) := by
    intro hCont
    let seq : ℕ → ℂ := fun n => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hTend : Tendsto seq atTop (𝓝 (1 / 2 : ℂ)) := tendsto_add_inv_nat (1 / 2 : ℂ)
    have hLseq : Tendsto (L ∘ seq) atTop (𝓝 (L (1 / 2 : ℂ))) := hCont.tendsto.comp hTend
    have hFseq : Tendsto (F ∘ seq) atTop (𝓝 (F (1 / 2 : ℂ))) :=
      (hF.continuous.continuousAt (x := (1 / 2 : ℂ))).tendsto.comp hTend
    have hEqSeq : L ∘ seq = F ∘ seq := by
      funext n
      change L (seq n) = F (seq n)
      apply hEqHalf
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [seq, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re]
      linarith
    rw [hEqSeq] at hLseq
    have hEqLim : L (1 / 2 : ℂ) = F (1 / 2 : ℂ) := tendsto_nhds_unique hLseq hFseq
    have hVal : L (1 / 2 : ℂ) = F (1 / 2 : ℂ) + 1 := by simp [L]
    rw [hVal] at hEqLim
    have : (1 : ℂ) = 0 := by linear_combination hEqLim
    exact one_ne_zero this
  refine ⟨hLocal, fun Γ w hHard => hNotCont (hHard.1.continuous.continuousAt)⟩

/-- **Hardened Theorem 3 (Explicit Rejection of the Single-Point Perturbation Counterexample)**:
For every entire `F : ℂ → ℂ`, the exact single-point perturbation
`L s := if s = 0 then F 0 + 1 else F s` from `openai-bsd-adversarial-audit` satisfies
OpenAI's `OpenAI_HasMeromorphicContinuation F L` yet is strictly rejected by
`HasMeromorphicContinuationHardened F L`. -/
theorem point_perturbation_rejected_by_hardened_meromorphic
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    let L : ℂ → ℂ := fun s => if s = 0 then F 0 + 1 else F s
    OpenAI_HasMeromorphicContinuation F L ∧ ¬ HasMeromorphicContinuationHardened F L := by
  classical
  dsimp only
  set L : ℂ → ℂ := fun s => if s = 0 then F 0 + 1 else F s
  have hEv (z : ℂ) : L =ᶠ[𝓝[≠] z] F := by
    by_cases hz : z = 0
    · subst hz
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact if_neg hs
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with s hs
      exact if_neg hs
  have hMero : Meromorphic L := fun z =>
    ((hF.analyticAt z).meromorphicAt).congr (hEv z).symm
  have hRight : ∀ s : ℂ, 3 / 2 < s.re → L s = F s := fun s hs => by
    have hne : s ≠ 0 := by
      intro h0
      subst h0
      simp at hs
      linarith
    exact if_neg hne
  have hNotHard : ¬ HasMeromorphicContinuationHardened F L := by
    intro hHard
    have hLimF : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
      (hF.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hLimL : Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) := hLimF.congr' (hEv 0).symm
    have hAn0 : AnalyticAt ℂ L 0 := hHard.2.1 0 ⟨F 0, hLimL⟩
    have hCont0 : ContinuousAt L 0 := hAn0.continuousAt
    have hLimL0 : Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 (L 0)) :=
      hCont0.tendsto.mono_left nhdsWithin_le_nhds
    have hEq0 : L 0 = F 0 := tendsto_nhds_unique hLimL0 hLimL
    simp [L] at hEq0
  exact ⟨⟨hMero, hRight⟩, hNotHard⟩

/-- **Hardened Theorem 4 (Local Uniqueness at `s = 1` under Hardened Meromorphic Continuation)**:
Any two functions satisfying `HasMeromorphicContinuationHardened f` that are analytic on
`{s | 1 < s.re ∨ s = 1}` agree on an open neighborhood of `1`, and have identical
`analyticOrderAt · 1` and `iteratedDeriv n · 1` for every `n : ℕ`. -/
theorem hardened_meromorphic_unique_at_one {f L₁ L₂ : ℂ → ℂ}
    (h₁ : HasMeromorphicContinuationHardened f L₁)
    (h₂ : HasMeromorphicContinuationHardened f L₂)
    (hA₁ : AnalyticOnNhd ℂ L₁ {s : ℂ | 1 < s.re ∨ s = 1})
    (hA₂ : AnalyticOnNhd ℂ L₂ {s : ℂ | 1 < s.re ∨ s = 1}) :
    (L₁ =ᶠ[𝓝 (1 : ℂ)] L₂) ∧
    analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
    ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1 := by
  have hPre1 : IsPreconnected {s : ℂ | (1 : ℝ) < s.re} := by
    have hconv : Convex ℝ {s : ℂ | (1 : ℝ) < s.re} := by
      intro x hx y hy u v hu hv huv
      simp only [mem_setOf_eq, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · have h1 : u * 1 < u * x.re := mul_lt_mul_of_pos_left hx hu_pos
        have h2 : v * 1 ≤ v * y.re := mul_le_mul_of_nonneg_left hy.le hv
        linarith
    exact hconv.isPreconnected
  have hSub : {s : ℂ | (1 : ℝ) < s.re} ⊆ {s : ℂ | 1 < s.re ∨ s = 1} := fun _ hs => Or.inl hs
  have hEv2 : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    filter_upwards [(isOpen_rightHalfPlane (3 / 2)).mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)]
      with s hs
    rw [h₁.2.2 s hs, h₂.2.2 s hs]
  have hEqR : EqOn L₁ L₂ {s : ℂ | (1 : ℝ) < s.re} :=
    (hA₁.mono hSub).eqOn_of_preconnected_of_eventuallyEq (hA₂.mono hSub) hPre1
      (by norm_num : (1 : ℝ) < (2 : ℂ).re) hEv2
  have hU1 : ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ L₁ z := (hA₁ 1 (Or.inr rfl)).eventually_analyticAt
  have hU2 : ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ L₂ z := (hA₂ 1 (Or.inr rfl)).eventually_analyticAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hU1.and hU2)
  let z₀ : ℂ := 1 + (r / 2 : ℝ)
  have hz₀_ball : z₀ ∈ Metric.ball (1 : ℂ) r := by
    simp only [Metric.mem_ball, dist_eq_norm, z₀, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    linarith
  have hz₀_re : (1 : ℝ) < z₀.re := by
    simp only [z₀, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hEvz₀ : L₁ =ᶠ[𝓝 z₀] L₂ := by
    filter_upwards [(isOpen_rightHalfPlane 1).mem_nhds hz₀_re] with s hs
    exact hEqR hs
  have hAn₁B : AnalyticOnNhd ℂ L₁ (Metric.ball (1 : ℂ) r) := fun z hz => (hr hz).1
  have hAn₂B : AnalyticOnNhd ℂ L₂ (Metric.ball (1 : ℂ) r) := fun z hz => (hr hz).2
  have hEqB : EqOn L₁ L₂ (Metric.ball (1 : ℂ) r) :=
    hAn₁B.eqOn_of_preconnected_of_eventuallyEq hAn₂B
      (convex_ball (1 : ℂ) r).isPreconnected hz₀_ball hEvz₀
  have hEv1 : L₁ =ᶠ[𝓝 (1 : ℂ)] L₂ := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr_pos] with s hs
    exact hEqB hs
  exact ⟨hEv1, analyticOrderAt_congr hEv1, fun n => hEv1.iteratedDeriv_eq n⟩

end BsdHardened.Continuation
