import BsdHardened

/-!
# Semantics Lock (Truth Gate)

Locks the correspondence between the formal Lean development (`formal_claim`)
and the independent literal transcription of Theorem 2.1 in `paper/main.tex`
(`paper_claim`).
-/

namespace BsdHardened.Semantics

open Filter Topology MeasureTheory
open BsdHardened.Continuation BsdHardened.MordellWeil
open BsdHardened.PeriodAndHeight BsdHardened.ProofAttemptSpine

/-- The formal claim proved by the `BsdHardened` Lean 4 development. -/
def formal_claim : Prop :=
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
       D.L 1 = (((D.Ω * (D.shaOrder : ℝ) * (D.cTam : ℝ)) / ((Nat.card D.G : ℝ) ^ 2) : ℝ) : ℂ)))

/--
Independent literal transcription of Theorem 2.1 from `paper/main.tex`.

- Source file: `paper/main.tex`
- Source SHA-256: `e7e1e280de63aa6785bcb1652a2f70d338c65737d878ff1233194f8d334bb7f0`
- Location: Section 2, Theorem 2.1 (Hardened BSD Remediation, Structural Invariants, and Rank-0 Spine)
- Verbatim English quote:
  "For the hardened continuation predicates, explicit Mordell-Weil schema, real-period integrals, height pairings, and rank-0 BSD algebraic spine formalized in BsdHardened: (1) Any two entire functions on C agreeing with a given function f on Re(s) > 3/2 and satisfying the completed functional equation Gamma(s) L(s) = w Gamma(2-s) L(2-s) are equal everywhere on C and have identical analytic order and iterated derivatives of all orders at s = 1. (2) For every entire function F : C -> C, the piecewise function L(s) = F(s) for Re(s) > 1/2 and F(s) + 1 otherwise satisfies OpenAI's local analytic predicate on {Re(s) > 1 or s = 1} yet fails the hardened global Hasse-Weil predicate for every Gamma and w. (3) For every entire function F : C -> C, the single-point perturbation L(s) = F(0) + 1 at s = 0 and F(s) elsewhere satisfies OpenAI's meromorphic continuation predicate yet fails the hardened removable-singularity-normalized meromorphic continuation predicate. (4) The hardened BSD statement with explicit Mordell-Weil finite generation logically entails Module.Finite Z G, whereas on G = Q OpenAI's typeclass-preconditioned schema vacuously validates False while the hardened schema rejects even True. (5) For every real Weierstrass curve W over R, the fiber-sum real period omegaIntegral equals the square-root real period realPeriod. (6) On any additive abelian group M, any two symmetric Z-bilinear forms whose diagonals realize lim_{n -> infty} 4^{-n} h(2^n P) are equal. (7) The concrete conductor-11 algebraic model concreteModel11a1 unconditionally satisfies HardenedRankZeroBSD, and for every RankZeroBSDData package D, HardenedRankZeroBSD D is algebraically equivalent to the four Gross-Zagier-Kolyvagin bridge hypotheses: global hardened continuation, L(1) != 0, finiteness of G, and L(1) = Omega * |Sha| * c_tam / |G|^2."
-/
def paper_claim : Prop :=
  (∀ f L₁ L₂ Γ : ℂ → ℂ, ∀ r : ℂ,
    (Differentiable ℂ L₁ ∧ (∀ s : ℂ, 3 / 2 < s.re → L₁ s = f s) ∧
      (∀ s : ℂ, Γ s * L₁ s = r * (Γ (2 - s) * L₁ (2 - s)))) →
    (Differentiable ℂ L₂ ∧ (∀ s : ℂ, 3 / 2 < s.re → L₂ s = f s) ∧
      (∀ s : ℂ, Γ s * L₂ s = r * (Γ (2 - s) * L₂ (2 - s)))) →
    L₁ = L₂ ∧ analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
      ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1) ∧
  (∀ F : ℂ → ℂ, Differentiable ℂ F →
    let L : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then F s else F s + 1
    (AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re ∨ s = 1} ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = F s) ∧
    ∀ (Γ : ℂ → ℂ) (w : ℂ),
      ¬ (Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = F s) ∧
        (∀ s : ℂ, Γ s * L s = w * (Γ (2 - s) * L (2 - s))))) ∧
  (∀ F : ℂ → ℂ, Differentiable ℂ F →
    let L : ℂ → ℂ := fun s => if s = 0 then F 0 + 1 else F s
    ((∀ z : ℂ, MeromorphicAt L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = F s) ∧
    ¬ ((∀ z : ℂ, MeromorphicAt L z) ∧
      (∀ z : ℂ, (∃ c : ℂ, Tendsto L (𝓝[≠] z) (𝓝 c)) → AnalyticAt ℂ L z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = F s))) ∧
  (∀ (G : Type) [AddCommGroup G] (CoreFormula : Module.Finite ℤ G → Prop),
    (∃ inst : Module.Finite ℤ G, CoreFormula inst) → Module.Finite ℤ G) ∧
  ((∀ [inst : Module.Finite ℤ ℚ], (fun _ => False) inst) ∧
    ¬ (∃ inst : Module.Finite ℤ ℚ, (fun _ => True) inst)) ∧
  (∀ W : WeierstrassCurve ℝ,
    (∫ x, (∑' y : {y : ℝ // W.toAffine.Equation x y}, |2 * y.val + W.a₁ * x + W.a₃|⁻¹) ∂volume) =
    2 * ∫ x, (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹ ∂volume) ∧
  (∀ (M : Type) [AddCommGroup M] (h : M → ℝ) (b₁ b₂ : M →ₗ[ℤ] M →ₗ[ℤ] ℝ),
    ((∀ x y, b₁ x y = b₁ y x) ∧
      ∀ P : M, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n) atTop (𝓝 (b₁ P P))) →
    ((∀ x y, b₂ x y = b₂ y x) ∧
      ∀ P : M, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n) atTop (𝓝 (b₂ P P))) →
    b₁ = b₂) ∧
  (HardenedRankZeroBSD concreteModel11a1 ∧
    ∀ D : RankZeroBSDData, HardenedRankZeroBSD D ↔
      ((Differentiable ℂ D.L ∧ (∀ s : ℂ, 3 / 2 < s.re → D.L s = D.f s) ∧
        (∀ s : ℂ, D.Γ s * D.L s = D.w * (D.Γ (2 - s) * D.L (2 - s)))) ∧
       D.L 1 ≠ 0 ∧
       Finite D.G ∧
       D.L 1 = (((D.Ω * (D.shaOrder : ℝ) * (D.cTam : ℝ)) / ((Nat.card D.G : ℝ) ^ 2) : ℝ) : ℂ)))

/-- Non-trivial semantic correspondence between `formal_claim` and `paper_claim`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f L₁ L₂ Γ r hL₁ hL₂
      exact h1 f L₁ L₂ Γ r ⟨hL₁.1, hL₁.2.1, hL₁.2.2⟩ ⟨hL₂.1, hL₂.2.1, hL₂.2.2⟩
    · intro F hF
      obtain ⟨hLoc, hRej⟩ := h2 F hF
      exact ⟨⟨hLoc.1, hLoc.2⟩, fun Γ w hH => hRej Γ w ⟨hH.1, hH.2.1, hH.2.2⟩⟩
    · intro F hF
      obtain ⟨hMero, hRej⟩ := h3 F hF
      exact ⟨⟨hMero.1, hMero.2⟩, fun hH => hRej ⟨hH.1, hH.2.1, hH.2.2⟩⟩
    · intro G _ CoreFormula hEx
      exact h4 G CoreFormula hEx
    · exact ⟨h5.1, h5.2⟩
    · intro W
      simpa only [omegaIntegral, omegaDensity, omegaDenom, realPeriod, realPeriodIntegrand,
        psi2SqEval] using h6 W
    · intro M _ h b₁ b₂ hb₁ hb₂
      exact h7 M h b₁ b₂ ⟨hb₁.1, hb₁.2⟩ ⟨hb₂.1, hb₂.2⟩
    · refine ⟨h8.1, fun D => ?_⟩
      constructor
      · intro hD
        obtain ⟨hL, hNe, hFin, hVal⟩ := (h8.2 D).mp hD
        exact ⟨⟨hL.1, hL.2.1, hL.2.2⟩, hNe, hFin, hVal⟩
      · rintro ⟨hL, hNe, hFin, hVal⟩
        exact (h8.2 D).mpr ⟨⟨hL.1, hL.2.1, hL.2.2⟩, hNe, hFin, hVal⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f L₁ L₂ Γ r hL₁ hL₂
      exact h1 f L₁ L₂ Γ r ⟨hL₁.1, hL₁.2.1, hL₁.2.2⟩ ⟨hL₂.1, hL₂.2.1, hL₂.2.2⟩
    · intro F hF
      obtain ⟨hLoc, hRej⟩ := h2 F hF
      exact ⟨⟨hLoc.1, hLoc.2⟩, fun Γ w hH => hRej Γ w ⟨hH.1, hH.2.1, hH.2.2⟩⟩
    · intro F hF
      obtain ⟨hMero, hRej⟩ := h3 F hF
      exact ⟨⟨hMero.1, hMero.2⟩, fun hH => hRej ⟨hH.1, hH.2.1, hH.2.2⟩⟩
    · intro G _ CoreFormula hEx
      exact h4 G CoreFormula hEx
    · exact ⟨h5.1, h5.2⟩
    · intro W
      simpa only [omegaIntegral, omegaDensity, omegaDenom, realPeriod, realPeriodIntegrand,
        psi2SqEval] using h6 W
    · intro M _ h b₁ b₂ hb₁ hb₂
      exact h7 M h b₁ b₂ ⟨hb₁.1, hb₁.2⟩ ⟨hb₂.1, hb₂.2⟩
    · refine ⟨h8.1, fun D => ?_⟩
      constructor
      · intro hD
        obtain ⟨hL, hNe, hFin, hVal⟩ := (h8.2 D).mp hD
        exact ⟨⟨hL.1, hL.2.1, hL.2.2⟩, hNe, hFin, hVal⟩
      · rintro ⟨hL, hNe, hFin, hVal⟩
        exact (h8.2 D).mpr ⟨⟨hL.1, hL.2.1, hL.2.2⟩, hNe, hFin, hVal⟩

/-- Proof of `formal_claim`. -/
theorem formal_claim_holds : formal_claim :=
  BsdHardened.hardened_bundle

/-- Certified paper-side theorem obtained by transporting `formal_claim_holds`
across `intended_correspondence`. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end BsdHardened.Semantics
