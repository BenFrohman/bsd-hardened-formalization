import BsdHardened.ContinuationHardened
import BsdHardened.MordellWeilHardened
import BsdHardened.PeriodAndHeight
import BsdHardened.ProofAttemptSpine
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Rank BSD Regulator Invariance, Root-Number Parity, and Explicit Elliptic Curves

Additive formalization module advancing `BsdHardened` beyond rank 0:
1. Arbitrary-rank Néron–Tate height-pairing theory: torsion annihilation, Gram-matrix
   symmetry, factor-of-2 scaling at arbitrary rank `r`, `GL_r(ℤ)` basis independence of
   the BSD regulator `det(⟨P_i, P_j⟩)`, and strict positivity under positive-definiteness.
2. Hardened functional-equation root-number parity: `w² = 1`, forced vanishing
   `w = -1 → L(1) = 0`, even-parity derivative vanishing `w = 1 ∧ L(1) = 0 → L'(1) = 0`,
   exact analytic-rank-1 characterization `analyticOrderAt L 1 = 1`, and even-parity
   analytic-rank lower bound `2 ≤ analyticOrderAt L 1`.
3. Hardened rank-1 Strong BSD spine (`RankOneBSDData`, `HardenedRankOneBSD`),
   Gross–Zagier–Kolyvagin rank-1 bridge reduction, and concrete satisfiability model
   modeled on Cremona `37a1`.
4. Genuine Weierstrass curve arithmetic over `ℚ` for Cremona `11a1` and `37a1`: exact
   discriminants `Δ(11a1) = -161051`, `Δ(37a1) = 37`, ellipticity, and an explicit
   nonsingular rational point `P₀ = (0, 0) ∈ 37a1(ℚ)` of order strictly greater than `2`.
-/

namespace BsdHardened.HigherRankAndParity

open scoped BigOperators Matrix
open Filter Topology
open BsdHardened.Continuation BsdHardened.MordellWeil
open BsdHardened.PeriodAndHeight BsdHardened.ProofAttemptSpine

/-! ## Section 1: Arbitrary-Rank Height Pairing & BSD Regulator Invariance -/

section RegulatorTheory

variable {M : Type*} [AddCommGroup M]

/-- Any torsion point lies in the left kernel of any `ℤ`-bilinear real-valued height pairing. -/
theorem heightPairing_torsion_left (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) {P : M}
    (hTors : ∃ n : ℕ, n ≠ 0 ∧ n • P = 0) (Q : M) : b P Q = 0 := by
  obtain ⟨n, hn, h0⟩ := hTors
  have h1 : (n : ℝ) * b P Q = 0 := by
    have hns : b (n • P) Q = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
    have hsm : b (n • P) Q = (n : ℝ) * b P Q := by
      have hz : b ((n : ℤ) • P) Q = (n : ℤ) • b P Q := by
        rw [map_zsmul, LinearMap.smul_apply]
      simp [natCast_zsmul, zsmul_eq_mul] at hz ⊢
    linarith
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact (mul_eq_zero.mp h1).resolve_left hnR

/-- Any torsion point lies in the right kernel of any `ℤ`-bilinear real-valued height pairing. -/
theorem heightPairing_torsion_right (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) (P : M) {Q : M}
    (hTors : ∃ n : ℕ, n ≠ 0 ∧ n • Q = 0) : b P Q = 0 := by
  obtain ⟨n, hn, h0⟩ := hTors
  have h1 : (n : ℝ) * b P Q = 0 := by
    have hns : b P (n • Q) = 0 := by rw [h0, map_zero]
    have hsm : b P (n • Q) = (n : ℝ) * b P Q := by
      have hz : b P ((n : ℤ) • Q) = (n : ℤ) • b P Q := by
        rw [map_zsmul]
      simp [natCast_zsmul, zsmul_eq_mul] at hz ⊢
    linarith
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact (mul_eq_zero.mp h1).resolve_left hnR

/-- The height pairing depends only on cosets modulo torsion. -/
theorem heightPairing_eq_of_torsion_sub (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) {P₁ P₂ : M}
    (hTors : ∃ n : ℕ, n ≠ 0 ∧ n • (P₁ - P₂) = 0) (Q : M) : b P₁ Q = b P₂ Q := by
  have h0 : b (P₁ - P₂) Q = 0 := heightPairing_torsion_left b hTors Q
  rw [map_sub, LinearMap.sub_apply] at h0
  linarith

/-- The `r × r` BSD height-pairing Gram matrix for a tuple `e : Fin r → M`. -/
def heightGram {r : ℕ} (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) (e : Fin r → M) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => b (e i) (e j)

/-- Symmetry of the BSD height-pairing Gram matrix. -/
theorem heightGram_isSymm {r : ℕ} {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (e : Fin r → M) :
    (heightGram b e).IsSymm := by
  ext i j
  simp [heightGram, hsym]

/-- Scaling the height pairing by `c : ℝ` scales the rank-`r` regulator by `c ^ r`. -/
theorem heightGram_smul_det {r : ℕ} (c : ℝ) (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) (e : Fin r → M) :
    Matrix.det (heightGram (c • b) e) = c ^ r * Matrix.det (heightGram b e) := by
  have hEq : heightGram (c • b) e = c • heightGram b e := by
    ext i j
    simp [heightGram]
  rw [hEq, Matrix.det_smul, Fintype.card_fin]

/-- Classical BSD factor-of-2 normalization at arbitrary rank `r`:
doubling the bilinear height pairing multiplies the regulator determinant by `2 ^ r`. -/
theorem heightGram_factor_two_det {r : ℕ} (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) (e : Fin r → M) :
    Matrix.det (heightGram ((2 : ℝ) • b) e) = (2 : ℝ) ^ r * Matrix.det (heightGram b e) :=
  heightGram_smul_det 2 b e

/-- Congruence law for the height Gram matrix under an integer change-of-basis matrix `U`. -/
theorem heightGram_change_of_basis {r : ℕ} (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ)
    (e₁ e₂ : Fin r → M) (U : Matrix (Fin r) (Fin r) ℤ)
    (hU : ∀ j, e₂ j = ∑ i : Fin r, U i j • e₁ i) :
    heightGram b e₂ =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * heightGram b e₁ * U.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [heightGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply]
  rw [hU i, hU j]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_zsmul, LinearMap.smul_apply,
    zsmul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Arbitrary-Rank BSD Regulator Basis Independence**:
For any two `ℤ`-linear equivalences `e₁ e₂ : (Fin r → ℤ) ≃ₗ[ℤ] M`, the regulator
determinant `det(b(e_i, e_j))` is strictly independent of the choice of `ℤ`-basis. -/
theorem bsd_regulator_basis_independent {r : ℕ} (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ)
    (e₁ e₂ : (Fin r → ℤ) ≃ₗ[ℤ] M) :
    Matrix.det (heightGram b (fun i => e₁ (Pi.single i 1))) =
      Matrix.det (heightGram b (fun i => e₂ (Pi.single i 1))) := by
  let f : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := e₂.trans e₁.symm
  let U : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => f (Pi.single j 1) i
  let V : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => f.symm (Pi.single j 1) i
  have hUV : U * V = 1 := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hvec : f.symm (Pi.single j 1) = ∑ k : Fin r, (f.symm (Pi.single j 1) k) • Pi.single k (1 : ℤ) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    have happly : f (f.symm (Pi.single j 1)) =
        ∑ k : Fin r, (f.symm (Pi.single j 1) k) • f (Pi.single k 1) := by
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => f.map_smul _ _
    have heval := congr_fun happly i
    rw [f.apply_symm_apply] at heval
    simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
    rw [heval]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hU_basis : ∀ j, e₂ (Pi.single j 1) = ∑ i : Fin r, U i j • e₁ (Pi.single i 1) := by
    intro j
    have hvec : f (Pi.single j 1) = ∑ i : Fin r, U i j • Pi.single i (1 : ℤ) := by
      ext m
      simp [U, Finset.sum_apply, Pi.single_apply]
    have h1 : e₁ (f (Pi.single j 1)) = ∑ i : Fin r, U i j • e₁ (Pi.single i 1) := by
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun i _ => e₁.map_smul _ _
    simpa [f] using h1
  have hCong := heightGram_change_of_basis b
    (fun i => e₁ (Pi.single i 1)) (fun i => e₂ (Pi.single i 1)) U hU_basis
  have hDetMul : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  have hDetSqZ : U.det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hDetMul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hDetMap : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det U).symm
  rw [hCong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hDetMap]
  have hSqR : (U.det : ℝ) * (U.det : ℝ) = 1 := by
    exact_mod_cast (by simpa [sq] using hDetSqZ : U.det * U.det = 1)
  symm
  calc
    (U.det : ℝ) * Matrix.det (heightGram b (fun i => e₁ (Pi.single i 1))) * (U.det : ℝ)
        = ((U.det : ℝ) * (U.det : ℝ)) * Matrix.det (heightGram b (fun i => e₁ (Pi.single i 1))) := by ring
    _ = Matrix.det (heightGram b (fun i => e₁ (Pi.single i 1))) := by rw [hSqR, one_mul]

/-- If the quadratic form induced by `b` on `e : Fin r → M` is strictly positive on
`ℝ^r \ {0}`, then the height Gram matrix is positive definite. -/
theorem heightGram_posDef_of_quad_pos {r : ℕ} {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (e : Fin r → M)
    (hpos : ∀ v : Fin r → ℝ, v ≠ 0 → 0 < ∑ i : Fin r, ∑ j : Fin r, v i * b (e i) (e j) * v j) :
    (heightGram b e).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simpa [Matrix.IsHermitian] using heightGram_isSymm hsym e
  · intro v hv
    have hq : star v ⬝ᵥ (heightGram b e).mulVec v =
        ∑ i : Fin r, ∑ j : Fin r, v i * b (e i) (e j) * v j := by
      simp only [dotProduct, Matrix.mulVec, heightGram, Matrix.of_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    exact hpos v hv

/-- **Strict Positivity of the Arbitrary-Rank BSD Regulator**:
Under positive-definiteness of the canonical height pairing on a rank-`r` lattice,
the BSD regulator determinant is strictly positive. -/
theorem bsd_regulator_pos {r : ℕ} {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (e : Fin r → M)
    (hpos : ∀ v : Fin r → ℝ, v ≠ 0 → 0 < ∑ i : Fin r, ∑ j : Fin r, v i * b (e i) (e j) * v j) :
    0 < Matrix.det (heightGram b e) :=
  (heightGram_posDef_of_quad_pos hsym e hpos).det_pos

/-- Rank-1 specialization: the `1 × 1` BSD regulator equals the canonical height `b (e 0) (e 0)`. -/
theorem heightGram_rankOne_det (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) (e : Fin 1 → M) :
    Matrix.det (heightGram b e) = b (e 0) (e 0) := by
  simp [heightGram]

end RegulatorTheory

/-! ## Section 2: Hardened Functional-Equation Root-Number Parity & Analytic Rank 1 -/

section ParityAndRankOne

/-- **Root-Number Involution**: If `L` satisfies the hardened functional equation with
root number `w` and `Λ(s₀) = Γ(s₀) L(s₀) ≠ 0` at some point `s₀`, then `w² = 1`. -/
theorem rootNumber_sq_eq_one {f L Γ : ℂ → ℂ} {w : ℂ}
    (hL : IsHasseWeilLFunctionHardened f L Γ w) {s₀ : ℂ} (hNe : Γ s₀ * L s₀ ≠ 0) :
    w ^ 2 = 1 := by
  have h1 := hL.2.2 s₀
  have h2 := hL.2.2 (2 - s₀)
  have hsub : (2 : ℂ) - (2 - s₀) = s₀ := by ring
  rw [hsub] at h2
  rw [h2] at h1
  have h3 : (1 - w ^ 2) * (Γ s₀ * L s₀) = 0 := by linear_combination h1
  have h4 : 1 - w ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_right hNe
  linear_combination -h4

/-- **Forced Vanishing at Odd Root Number**:
If `IsHasseWeilLFunctionHardened f L Γ (-1)` and `Γ 1 ≠ 0`, then `L 1 = 0`. -/
theorem functional_eq_odd_rootNumber_vanishes {f L Γ : ℂ → ℂ}
    (hL : IsHasseWeilLFunctionHardened f L Γ (-1)) (hΓ : Γ 1 ≠ 0) :
    L 1 = 0 := by
  have h1 := hL.2.2 1
  have h2 : (2 : ℂ) - 1 = 1 := by norm_num
  rw [h2] at h1
  have h3 : (2 : ℂ) * (Γ 1 * L 1) = 0 := by linear_combination h1
  have h4 : Γ 1 * L 1 = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
  exact (mul_eq_zero.mp h4).resolve_left hΓ

/-- **Even Root-Number Derivative Vanishing**:
If `IsHasseWeilLFunctionHardened f L Γ 1`, `Γ` is differentiable at `1`, `Γ 1 ≠ 0`,
and `L 1 = 0`, then `deriv L 1 = 0`. -/
theorem functional_eq_even_rootNumber_deriv_vanishes {f L Γ : ℂ → ℂ}
    (hL : IsHasseWeilLFunctionHardened f L Γ 1)
    (hΓdiff : DifferentiableAt ℂ Γ 1) (hΓ : Γ 1 ≠ 0) (hL0 : L 1 = 0) :
    deriv L 1 = 0 := by
  let Λ : ℂ → ℂ := fun s => Γ s * L s
  have hΛdiff : DifferentiableAt ℂ Λ 1 := hΓdiff.mul (hL.1 1)
  have hSym : (fun s : ℂ => Λ (2 - s)) = Λ := by
    funext s
    have hfe := hL.2.2 s
    simpa [Λ] using hfe.symm
  have hDerivComp : HasDerivAt (fun s : ℂ => Λ (2 - s)) (-deriv Λ 1) 1 := by
    have hInner : HasDerivAt (fun s : ℂ => (2 : ℂ) - s) (-1) 1 := by
      simpa using (hasDerivAt_const (1 : ℂ) (2 : ℂ)).sub (hasDerivAt_id (1 : ℂ))
    have hOuter : HasDerivAt Λ (deriv Λ ((2 : ℂ) - 1)) ((2 : ℂ) - 1) := by
      have h21 : (2 : ℂ) - 1 = 1 := by norm_num
      rw [h21]
      exact hΛdiff.hasDerivAt
    have hc := hOuter.comp (1 : ℂ) hInner
    have h21 : (2 : ℂ) - 1 = 1 := by norm_num
    rw [h21] at hc
    simpa using hc
  have hDerivEq : -deriv Λ 1 = deriv Λ 1 := by
    rw [← hDerivComp.deriv, hSym]
  have hΛderiv0 : deriv Λ 1 = 0 := by
    have h2 : (2 : ℂ) * deriv Λ 1 = 0 := by linear_combination -hDerivEq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hProd : deriv Λ 1 = deriv Γ 1 * L 1 + Γ 1 * deriv L 1 :=
    deriv_mul hΓdiff (hL.1 1)
  rw [hΛderiv0, hL0, mul_zero, zero_add] at hProd
  exact (mul_eq_zero.mp hProd.symm).resolve_left hΓ

/-- **Analytic Order 1 & Leading Taylor Coefficient at `s = 1`**:
If `L` satisfies `IsHasseWeilLFunctionHardened f L Γ w`, `L 1 = 0`, and `deriv L 1 ≠ 0`,
then `analyticOrderAt L 1 = 1` and `iteratedDeriv 1 L 1 / 1! = deriv L 1`. -/
theorem analyticOrderAt_eq_one_of_zero_deriv_ne_zero {f L Γ : ℂ → ℂ} {w : ℂ}
    (hL : IsHasseWeilLFunctionHardened f L Γ w) (h0 : L 1 = 0) (h1 : deriv L 1 ≠ 0) :
    analyticOrderAt L 1 = 1 ∧ iteratedDeriv 1 L 1 / (Nat.factorial 1 : ℂ) = deriv L 1 := by
  have hAn : AnalyticAt ℂ L 1 := hL.1.analyticAt 1
  have hNotZero : analyticOrderAt L 1 ≠ 0 := by
    intro hz
    exact (hAn.analyticOrderAt_eq_zero.mp hz) h0
  have hNotTop : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hEv : L =ᶠ[𝓝 (1 : ℂ)] (fun _ => (0 : ℂ)) := analyticOrderAt_eq_top.mp htop
    have hd : deriv L 1 = deriv (fun _ : ℂ => (0 : ℂ)) 1 := Filter.EventuallyEq.deriv_eq hEv
    rw [deriv_const] at hd
    exact h1 hd
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hNotTop
  have hn_pos : n ≠ 0 := by
    intro hnz
    subst hnz
    exact hNotZero hn.symm
  have hn_eq_one : n = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ n := by omega
    obtain ⟨g, hgAn, _, hEq⟩ := hAn.analyticOrderAt_eq_natCast.mp hn.symm
    have hDeriv0 : deriv L 1 = 0 := by
      have hEvDeriv : deriv L 1 = deriv (fun z => (z - 1) ^ n * g z) 1 :=
        Filter.EventuallyEq.deriv_eq (by simpa [smul_eq_mul] using hEq)
      rw [hEvDeriv]
      have hPow : HasDerivAt (fun z : ℂ => (z - 1) ^ n) ((n : ℂ) * ((1 : ℂ) - 1) ^ (n - 1)) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).pow n
      have hMul : HasDerivAt (fun z : ℂ => (z - 1) ^ n * g z)
          (((n : ℂ) * ((1 : ℂ) - 1) ^ (n - 1)) * g 1 + ((1 : ℂ) - 1) ^ n * deriv g 1) 1 :=
        hPow.mul hgAn.differentiableAt.hasDerivAt
      have hnm1 : n - 1 ≠ 0 := by omega
      rw [hMul.deriv]
      simp [zero_pow hnm1, zero_pow hn_pos]
    exact h1 hDeriv0
  refine ⟨by rw [← hn, hn_eq_one]; rfl, ?_⟩
  simp [iteratedDeriv_one]

/-- **Even-Parity Analytic Rank Lower Bound**:
If `IsHasseWeilLFunctionHardened f L Γ 1`, `Γ` is differentiable at `1`, `Γ 1 ≠ 0`,
and `L 1 = 0`, then `2 ≤ analyticOrderAt L 1` (in `ℕ∞`). -/
theorem analyticOrderAt_ge_two_of_even_rootNumber_and_zero {f L Γ : ℂ → ℂ}
    (hL : IsHasseWeilLFunctionHardened f L Γ 1)
    (hΓdiff : DifferentiableAt ℂ Γ 1) (hΓ : Γ 1 ≠ 0) (hL0 : L 1 = 0) :
    (2 : ℕ∞) ≤ analyticOrderAt L 1 := by
  have hAn : AnalyticAt ℂ L 1 := hL.1.analyticAt 1
  have hd0 : deriv L 1 = 0 :=
    functional_eq_even_rootNumber_deriv_vanishes hL hΓdiff hΓ hL0
  by_cases hTop : analyticOrderAt L 1 = ⊤
  · rw [hTop]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hTop
    rw [← hn]
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      exact (hAn.analyticOrderAt_eq_zero.mp hn.symm) hL0
    have hn1 : n ≠ 1 := by
      intro h1
      subst h1
      obtain ⟨g, hgAn, hgNe, hEq⟩ := hAn.analyticOrderAt_eq_natCast.mp hn.symm
      have hEvDeriv : deriv L 1 = deriv (fun z => (z - 1) * g z) 1 :=
        Filter.EventuallyEq.deriv_eq (by simpa [pow_one, smul_eq_mul] using hEq)
      have hMul : HasDerivAt (fun z : ℂ => (z - 1) * g z)
          ((1 : ℂ) * g 1 + ((1 : ℂ) - 1) * deriv g 1) 1 :=
        ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).mul hgAn.differentiableAt.hasDerivAt
      have hdEq : deriv L 1 = g 1 := by
        rw [hEvDeriv, hMul.deriv]
        ring
      exact hgNe (hdEq.symm.trans hd0)
    have hge2 : 2 ≤ n := by omega
    exact_mod_cast hge2

end ParityAndRankOne

/-! ## Section 3: Hardened Rank-1 Strong BSD Spine & Concrete `37a1` Model -/

section RankOneSpine

/-- Arithmetic and analytic invariants of an elliptic-curve BSD data package at rank 1. -/
structure RankOneBSDData where
  f : ℂ → ℂ
  L : ℂ → ℂ
  Γ : ℂ → ℂ
  w : ℂ
  Free : Type
  [instFree : AddCommGroup Free]
  basis : (Fin 1 → ℤ) ≃ₗ[ℤ] Free
  Tors : Type
  [instTors : AddCommGroup Tors]
  b : Free →ₗ[ℤ] Free →ₗ[ℤ] ℝ
  hbSym : ∀ x y, b x y = b y x
  Ω : ℝ
  cTam : ℕ
  shaOrder : ℕ
  hΩ : 0 < Ω
  hcTam : 0 < cTam
  hSha : 0 < shaOrder

attribute [instance] RankOneBSDData.instFree RankOneBSDData.instTors

/-- The canonical generator of `D.Free` associated to `D.basis`. -/
def RankOneBSDData.gen (D : RankOneBSDData) : D.Free :=
  D.basis (Pi.single 0 1)

/-- The `1 × 1` height-pairing regulator matrix for `D : RankOneBSDData`. -/
def RankOneBSDData.regulatorMatrix (D : RankOneBSDData) : Matrix (Fin 1) (Fin 1) ℝ :=
  heightGram D.b (fun i => D.basis (Pi.single i 1))

/-- Full hardened rank-1 Strong BSD statement for `D : RankOneBSDData`,
with explicit Mordell–Weil finite generation on `D.Free × D.Tors` and `1 × 1` regulator. -/
def HardenedRankOneBSD (D : RankOneBSDData) : Prop :=
  IsHasseWeilLFunctionHardened D.f D.L D.Γ D.w ∧
  analyticOrderAt D.L 1 = 1 ∧
  Hardened_BSD_ExplicitMW (D.Free × D.Tors) (fun _ => Finite D.Tors) ∧
  iteratedDeriv 1 D.L 1 / (Nat.factorial 1 : ℂ) =
    (((D.Ω * Matrix.det D.regulatorMatrix * (D.shaOrder : ℝ) * (D.cTam : ℝ)) /
      ((Nat.card D.Tors : ℝ) ^ 2) : ℝ) : ℂ)

/-- **Rank-1 Gross–Zagier–Kolyvagin Bridge Reduction**:
Isolates the exact five remaining analytic/arithmetic hypotheses for an elliptic curve
at rank 1 — (H1) global hardened `L`-continuation, (H2) vanishing `L(1) = 0`,
(H3) non-vanishing derivative `L'(1) ≠ 0`, (H4) finiteness of torsion `Finite D.Tors`,
and (H5) the exact leading-derivative ratio `L'(1) = Ω · ĥ(P) · |Sha| · c_tam / |Tors|²` —
and proves they are both sufficient and algebraically equivalent to `HardenedRankOneBSD D`. -/
theorem gzk_rankOne_bridge_reduction (D : RankOneBSDData) :
    HardenedRankOneBSD D ↔
      (IsHasseWeilLFunctionHardened D.f D.L D.Γ D.w ∧
       D.L 1 = 0 ∧
       deriv D.L 1 ≠ 0 ∧
       Finite D.Tors ∧
       deriv D.L 1 =
         (((D.Ω * D.b D.gen D.gen * (D.shaOrder : ℝ) * (D.cTam : ℝ)) /
           ((Nat.card D.Tors : ℝ) ^ 2) : ℝ) : ℂ)) := by
  constructor
  · rintro ⟨hL, hOrd, ⟨_, hFin⟩, hLead⟩
    have hAn : AnalyticAt ℂ D.L 1 := hL.1.analyticAt 1
    have hL0 : D.L 1 = 0 := by
      by_contra hNe
      have hz : analyticOrderAt D.L 1 = 0 := hAn.analyticOrderAt_eq_zero.mpr hNe
      rw [hz] at hOrd
      exact zero_ne_one hOrd
    have hDerivNe : deriv D.L 1 ≠ 0 := by
      obtain ⟨g, hgAn, hgNe, hEq⟩ := hAn.analyticOrderAt_eq_natCast.mp hOrd
      have hEvDeriv : deriv D.L 1 = deriv (fun z => (z - 1) * g z) 1 :=
        Filter.EventuallyEq.deriv_eq (by simpa [pow_one, smul_eq_mul] using hEq)
      have hMul : HasDerivAt (fun z : ℂ => (z - 1) * g z)
          ((1 : ℂ) * g 1 + ((1 : ℂ) - 1) * deriv g 1) 1 :=
        ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).mul hgAn.differentiableAt.hasDerivAt
      have hdEq : deriv D.L 1 = g 1 := by
        rw [hEvDeriv, hMul.deriv]
        ring
      rw [hdEq]
      exact hgNe
    have hReg : Matrix.det D.regulatorMatrix = D.b D.gen D.gen := by
      simpa [RankOneBSDData.regulatorMatrix, RankOneBSDData.gen] using
        heightGram_rankOne_det D.b (fun i => D.basis (Pi.single i 1))
    rw [hReg] at hLead
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hLead
    exact ⟨hL, hL0, hDerivNe, hFin, hLead⟩
  · rintro ⟨hL, hL0, hDerivNe, hFin, hVal⟩
    have hOrd := analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL hL0 hDerivNe
    have hFinFree : Module.Finite ℤ D.Free :=
      Module.Finite.equiv D.basis
    have hFinTors : Module.Finite ℤ D.Tors :=
      @module_finite_of_finite D.Tors D.instTors hFin
    have hFinProd : Module.Finite ℤ (D.Free × D.Tors) := inferInstance
    have hReg : Matrix.det D.regulatorMatrix = D.b D.gen D.gen := by
      simpa [RankOneBSDData.regulatorMatrix, RankOneBSDData.gen] using
        heightGram_rankOne_det D.b (fun i => D.basis (Pi.single i 1))
    refine ⟨hL, hOrd.1, ⟨hFinProd, hFin⟩, ?_⟩
    rw [hOrd.2, hReg]
    exact hVal

/-- Bilinear height pairing `(x, y) ↦ x · y` on `ℤ`. -/
noncomputable def intUnitHeightPairing : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℝ where
  toFun x :=
    { toFun := fun y => (x : ℝ) * (y : ℝ)
      map_add' := fun y₁ y₂ => by push_cast; ring
      map_smul' := fun m y => by simp only [zsmul_eq_mul, RingHom.id_apply]; push_cast; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    push_cast; ring
  map_smul' m x := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, zsmul_eq_mul, RingHom.id_apply]
    push_cast; ring

/-- Concrete algebraic rank-1 model modeled on Cremona `37a1`:
`w = -1`, `L(s) = s - 1`, `Γ(s) = 1`, `Free = ℤ`, `Tors = PUnit`,
`Ω = 1`, `R = 1`, `|Sha| = 1`, `c_37 = 1`. -/
noncomputable def concreteModel37a1 : RankOneBSDData where
  f := fun s => s - 1
  L := fun s => s - 1
  Γ := fun _ => 1
  w := -1
  Free := ℤ
  basis := LinearEquiv.funUnique (Fin 1) ℤ ℤ
  Tors := PUnit
  b := intUnitHeightPairing
  hbSym := fun x y => by simp [intUnitHeightPairing, mul_comm]
  Ω := 1
  cTam := 1
  shaOrder := 1
  hΩ := by norm_num
  hcTam := by norm_num
  hSha := by norm_num

/-- **Concrete Rank-1 Model Satisfiability**:
`HardenedRankOneBSD concreteModel37a1` holds unconditionally. -/
theorem concrete_rankOne_model_verified : HardenedRankOneBSD concreteModel37a1 := by
  rw [gzk_rankOne_bridge_reduction]
  have hDiff : Differentiable ℂ (fun s : ℂ => s - 1) :=
    differentiable_id.sub (differentiable_const 1)
  have hFE : ∀ s : ℂ, (1 : ℂ) * (s - 1) = (-1 : ℂ) * ((1 : ℂ) * ((2 - s) - 1)) := by
    intro s; ring
  have hDeriv : deriv (fun s : ℂ => s - 1) 1 = 1 :=
    ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).deriv
  have hCard : Nat.card PUnit = 1 := Nat.card_unique
  refine ⟨⟨hDiff, fun _ _ => rfl, hFE⟩, by norm_num [concreteModel37a1],
    by rw [show concreteModel37a1.L = fun s => s - 1 from rfl, hDeriv]; norm_num,
    (inferInstance : Finite PUnit.{1}), ?_⟩
  have hGen : concreteModel37a1.b concreteModel37a1.gen concreteModel37a1.gen = 1 := by
    simp [RankOneBSDData.gen, concreteModel37a1, intUnitHeightPairing]
  simp only [concreteModel37a1, hDeriv] at hGen ⊢
  rw [hGen, hCard]
  norm_num

end RankOneSpine

/-! ## Section 4: Explicit Cremona `11a1` and `37a1` Weierstrass Curves over `ℚ` -/

section ExplicitCurves

/-- Cremona `11a1`: `y² + y = x³ - x² - 10x - 20` over `ℚ` (smallest conductor, rank 0). -/
def curve11a1 : WeierstrassCurve ℚ :=
  ⟨0, -1, 1, -10, -20⟩

/-- Cremona `37a1`: `y² + y = x³ - x` over `ℚ` (smallest-conductor rank-1 elliptic curve). -/
def curve37a1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -1, 0⟩

/-- Exact discriminant of Cremona `11a1`: `Δ(11a1) = -161051 = -11^5`. -/
theorem curve11a1_discriminant : curve11a1.Δ = -161051 := by
  norm_num [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Cremona `11a1` is a nonsingular elliptic curve over `ℚ`. -/
theorem curve11a1_isElliptic : curve11a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve11a1_discriminant]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Exact discriminant of Cremona `37a1`: `Δ(37a1) = 37`. -/
theorem curve37a1_discriminant : curve37a1.Δ = 37 := by
  norm_num [curve37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Cremona `37a1` is a nonsingular elliptic curve over `ℚ`. -/
theorem curve37a1_isElliptic : curve37a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve37a1_discriminant]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The rational point `(0, 0)` lies on Cremona `37a1` and is nonsingular. -/
theorem curve37a1_origin_nonsingular : curve37a1.toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  norm_num [curve37a1]

/-- The explicit Mordell–Weil generator `P₀ = (0, 0) ∈ 37a1(ℚ)` as an affine group element. -/
def point37a1 : curve37a1.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some curve37a1_origin_nonsingular

/-- `P₀ = (0, 0)` is nonzero in the Mordell–Weil group `37a1(ℚ)`. -/
theorem point37a1_ne_zero : point37a1 ≠ 0 := by
  intro h
  simp [point37a1] at h

/-- `2 • P₀ ≠ 0` in `37a1(ℚ)` (equivalently `P₀ ≠ -P₀`), certifying order strictly `> 2`. -/
theorem point37a1_two_nsmul_ne_zero : point37a1 + point37a1 ≠ 0 := by
  intro h
  have hneg : point37a1 = -point37a1 := eq_neg_of_add_eq_zero_left h
  have hy : (0 : ℚ) = -(0 : ℚ) - curve37a1.a₁ * (0 : ℚ) - curve37a1.a₃ := by
    have hEq := congrArg (fun P => P) hneg
    simp [point37a1, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.negY, curve37a1] at hEq
  norm_num [curve37a1] at hy

end ExplicitCurves

end BsdHardened.HigherRankAndParity
