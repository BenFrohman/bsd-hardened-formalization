import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Preserved Structural Soundness: Real Period & Néron–Tate Height Pairing

Carries forward and proves the verified period and height-pairing invariants for the
hardened BSD statement:
1. Exact pointwise & integral equality between the fiber-sum real period `omegaIntegral`
   and the square-root real period `realPeriod` on every `WeierstrassCurve ℝ`.
2. Uniqueness of the symmetric `ℤ`-bilinear Néron–Tate height pairing realizing
   `lim_{n → ∞} 4⁻ⁿ h(2ⁿ P)`, and exact factor-of-2 compatibility with Silverman's
   canonical height.
-/

namespace BsdHardened.PeriodAndHeight

open MeasureTheory WeierstrassCurve Filter Topology

/-- Denominator `2y + a₁x + a₃` of the invariant differential. -/
def omegaDenom (W : WeierstrassCurve ℝ) (x y : ℝ) : ℝ :=
  2 * y + W.a₁ * x + W.a₃

/-- Evaluation of `Ψ₂²(x) = 4x³ + b₂x² + 2b₄x + b₆`. -/
def psi2SqEval (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- Real fiber above `x`. -/
abbrev RealFiber (W : WeierstrassCurve ℝ) (x : ℝ) :=
  {y : ℝ // W.toAffine.Equation x y}

/-- Sum of `|2y + a₁x + a₃|⁻¹` over the real fiber above `x`. -/
noncomputable def omegaDensity (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  ∑' y : RealFiber W x, |omegaDenom W x y.val|⁻¹

/-- Fiber-sum real period integral. -/
noncomputable def omegaIntegral (W : WeierstrassCurve ℝ) : ℝ :=
  ∫ x, omegaDensity W x ∂volume

/-- Reciprocal square-root real period integrand. -/
noncomputable def realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (psi2SqEval W x))⁻¹

/-- Square-root real period integral. -/
noncomputable def realPeriod (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x, realPeriodIntegrand W x ∂volume

lemma omegaDenom_sq_eq_psi2Sq (W : WeierstrassCurve ℝ) (x y : ℝ) :
    W.toAffine.Equation x y ↔ (omegaDenom W x y) ^ 2 = psi2SqEval W x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [omegaDenom, psi2SqEval, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> nlinarith

theorem omegaDensity_eq_two_mul_realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) :
    omegaDensity W x = 2 * realPeriodIntegrand W x := by
  classical
  set d : ℝ := psi2SqEval W x with hd_def
  rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
  · haveI : IsEmpty (RealFiber W x) := ⟨fun ⟨y, hy⟩ => by
      have hsq : (omegaDenom W x y) ^ 2 = d := (omegaDenom_sq_eq_psi2Sq W x y).mp hy
      nlinarith [sq_nonneg (omegaDenom W x y)]⟩
    simp [omegaDensity, realPeriodIntegrand, ← hd_def, Real.sqrt_eq_zero_of_nonpos hd_neg.le]
  · have hzero : ∀ y : RealFiber W x, |omegaDenom W x y.val|⁻¹ = 0 := fun ⟨y, hy⟩ => by
      have hsq : (omegaDenom W x y) ^ 2 = 0 := by
        rw [(omegaDenom_sq_eq_psi2Sq W x y).mp hy, ← hd_def, hd_zero]
      have h0 : omegaDenom W x y = 0 := sq_eq_zero_iff.mp hsq
      simp [h0]
    simp [omegaDensity, realPeriodIntegrand, ← hd_def, hd_zero, hzero]
  · set s : ℝ := Real.sqrt d with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
    have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
    let y₁ : ℝ := (s - (W.a₁ * x + W.a₃)) / 2
    let y₂ : ℝ := (-s - (W.a₁ * x + W.a₃)) / 2
    have hy₁_den : omegaDenom W x y₁ = s := by simp [omegaDenom, y₁]; ring
    have hy₂_den : omegaDenom W x y₂ = -s := by simp [omegaDenom, y₂]; ring
    have hy₁ : W.toAffine.Equation x y₁ :=
      (omegaDenom_sq_eq_psi2Sq W x y₁).mpr (by rw [hy₁_den, hs_sq])
    have hy₂ : W.toAffine.Equation x y₂ :=
      (omegaDenom_sq_eq_psi2Sq W x y₂).mpr (by rw [hy₂_den, neg_sq, hs_sq])
    let p₁ : RealFiber W x := ⟨y₁, hy₁⟩
    let p₂ : RealFiber W x := ⟨y₂, hy₂⟩
    have hne : p₁ ≠ p₂ := by
      intro h
      have hval : y₁ = y₂ := congr_arg Subtype.val h
      have h1 : omegaDenom W x y₁ = omegaDenom W x y₂ := congr_arg (omegaDenom W x) hval
      rw [hy₁_den, hy₂_den] at h1
      linarith
    have hFib : ∀ y : RealFiber W x, y = p₁ ∨ y = p₂ := fun ⟨y, hy⟩ => by
      have hsq : (omegaDenom W x y) ^ 2 = s ^ 2 := by
        rw [(omegaDenom_sq_eq_psi2Sq W x y).mp hy, ← hd_def, hs_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; apply Subtype.ext; dsimp only [p₁]; simp only [omegaDenom] at h; dsimp only [y₁]; linarith
      · right; apply Subtype.ext; dsimp only [p₂]; simp only [omegaDenom] at h; dsimp only [y₂]; linarith
    letI : Fintype (RealFiber W x) := ⟨{p₁, p₂}, fun y => by simp [hFib y]⟩
    rw [omegaDensity, tsum_fintype]
    have hUniv : (Finset.univ : Finset (RealFiber W x)) = {p₁, p₂} := by
      ext y; simp [hFib y]
    rw [hUniv, Finset.sum_pair hne]
    simp only [p₁, p₂, hy₁_den, hy₂_den, abs_neg, abs_of_pos hs_pos,
      realPeriodIntegrand, ← hd_def, ← hs_def]
    ring

/-- **Hardened Theorem 7 (Exact Real Period Identity)**:
`omegaIntegral W = realPeriod W` for every real Weierstrass curve `W`. -/
theorem omegaIntegral_eq_realPeriod (W : WeierstrassCurve ℝ) :
    omegaIntegral W = realPeriod W := by
  unfold omegaIntegral realPeriod
  simp_rw [omegaDensity_eq_two_mul_realPeriodIntegrand]
  exact MeasureTheory.integral_const_mul 2 (realPeriodIntegrand W)

variable {M : Type*} [AddCommGroup M]

/-- Polarized pairing from a quadratic height function `q : M → ℝ`. -/
noncomputable def polarizedPairing (q : M → ℝ) (P Q : M) : ℝ :=
  (q (P + Q) - q P - q Q) / 2

/-- Symmetric `ℤ`-bilinear height pairing specification realizing `lim_{n → ∞} 4⁻ⁿ h(2ⁿ P)`. -/
def IsHeightPairingFor (h : M → ℝ) (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) : Prop :=
  (∀ x y, b x y = b y x) ∧
    ∀ P : M, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n) atTop (𝓝 (b P P))

theorem polarizedPairing_eq_bilinear {q : M → ℝ} {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (hdiag : ∀ P, b P P = q P) (P Q : M) :
    polarizedPairing q P Q = b P Q := by
  unfold polarizedPairing
  rw [← hdiag (P + Q), ← hdiag P, ← hdiag Q]
  simp only [map_add, LinearMap.add_apply]
  rw [hsym Q P]
  ring

/-- **Hardened Theorem 8 (Height-Pairing Uniqueness)**:
Any two symmetric `ℤ`-bilinear forms satisfying `IsHeightPairingFor h` are identical. -/
theorem isHeightPairingFor_unique {h : M → ℝ} {b₁ b₂ : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (h₁ : IsHeightPairingFor h b₁) (h₂ : IsHeightPairingFor h b₂) :
    b₁ = b₂ := by
  have hdiag : ∀ P : M, b₁ P P = b₂ P P := fun P =>
    tendsto_nhds_unique (h₁.2 P) (h₂.2 P)
  ext P Q
  have h1 := polarizedPairing_eq_bilinear h₁.1 (fun _ => rfl) P Q
  have h2 := polarizedPairing_eq_bilinear h₂.1 (fun x => (hdiag x).symm) P Q
  rw [← h1, ← h2]

/-- **Hardened Theorem 9 (Classical BSD Factor-of-2 Height Normalization)**:
If `hSil P = b P P / 2` is Silverman's canonical height, then
`b P Q = hSil (P + Q) - hSil P - hSil Q` and `b P P = 2 * hSil P`. -/
theorem bsd_height_normalization_factor_two {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (P Q : M) :
    let hSil : M → ℝ := fun X => b X X / 2
    b P Q = hSil (P + Q) - hSil P - hSil Q ∧ b P P = 2 * hSil P := by
  dsimp only
  constructor
  · simp only [map_add, LinearMap.add_apply]
    rw [hsym Q P]
    ring
  · ring

end BsdHardened.PeriodAndHeight
