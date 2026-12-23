import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # The fixed normal axis of an orientation reversing motion

A linear isometry of space with determinant `-1` which fixes a unit vector `d` acts on the normal
plane of `d` as a line reflection. Hence it fixes exactly one line normal to `d`. -/

open scoped RealInnerProductSpace
open Matrix Module

namespace HearingTetrahedra.Wave.OrbitCover

theorem exists_fixed_normal_axis
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) = -1)
    {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1) (hAd : A d = d) :
    ∃ e, ‖e‖ = 1 ∧ A e = e ∧ ⟪e, d⟫ = 0 ∧
      ∀ w, A w = w → ⟪w, d⟫ = 0 → ∃ b : ℝ, w = b • e := by
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), B 0 = d := by
    have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 => d) := by
      refine ⟨fun _ => hd, fun i j hij => ?_⟩
      exact absurd (Subsingleton.elim i j) hij
    obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨B, hB 0 rfl⟩
  -- the matrix of `A`
  set m : Fin 3 → Fin 3 → ℝ := fun i j => ⟪B i, A (B j)⟫ with hm
  have hmat : LinearMap.toMatrix B.toBasis B.toBasis
      (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.of m := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, B.repr_apply_apply]
    rfl
  have hBB (i j : Fin 3) : ⟪B i, B j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp B.orthonormal i j
  have hcol (j k : Fin 3) : ∑ i, m i j * m i k = if j = k then 1 else 0 := by
    have h1 := B.sum_inner_mul_inner (A (B j)) (A (B k))
    rw [A.inner_map_map, hBB] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (B i) (A (B j))]
  have hm0 : ∀ i, m i 0 = if i = 0 then 1 else 0 := fun i => by
    simp only [hm]
    rw [hB, hAd, ← hB, hBB]
  have hrow (k : Fin 3) (hk : k ≠ 0) : m 0 k = 0 := by
    have h1 := hcol 0 k
    simp only [Fin.sum_univ_three, hm0, if_neg (Ne.symm hk)] at h1
    simpa using h1
  have h01 := hrow 1 (by decide)
  have h02 := hrow 2 (by decide)
  have h10 : m 1 0 = 0 := by rw [hm0]; simp
  have h20 : m 2 0 = 0 := by rw [hm0]; simp
  have h00 : m 0 0 = 1 := by rw [hm0]; simp
  have h11 := hcol 1 1
  have h22 := hcol 2 2
  have h12 := hcol 1 2
  simp only [Fin.sum_univ_three, h01, h02, mul_zero, zero_add, if_true] at h11 h22 h12
  rw [if_neg (by decide)] at h12
  have hD : m 1 1 * m 2 2 - m 1 2 * m 2 1 = -1 := by
    have h1 := LinearMap.det_toMatrix B.toBasis
      (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    rw [hmat, hdet, Matrix.det_fin_three] at h1
    simp only [Matrix.of_apply, h00, h01, h02, h10, h20] at h1
    linarith
  -- an orthogonal plane matrix of determinant `-1` is symmetric with trace zero
  have hsq : (m 1 1 + m 2 2) ^ 2 + (m 1 2 - m 2 1) ^ 2 = 0 := by nlinarith
  have htr : m 2 2 = -m 1 1 := by
    have h1 : (m 1 1 + m 2 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (m 1 2 - m 2 1), sq_nonneg (m 1 1 + m 2 2)]
    linarith [pow_eq_zero_iff two_ne_zero |>.mp h1]
  have hsym : m 1 2 = m 2 1 := by
    have h1 : (m 1 2 - m 2 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (m 1 2 - m 2 1), sq_nonneg (m 1 1 + m 2 2)]
    linarith [pow_eq_zero_iff two_ne_zero |>.mp h1]
  -- the action on the normal plane
  have hAB (j : Fin 3) : A (B j) = m 0 j • B 0 + m 1 j • B 1 + m 2 j • B 2 := by
    conv_lhs => rw [← B.sum_repr' (A (B j))]
    rw [Fin.sum_univ_three]
  have hact (x y : ℝ) : A (x • B 1 + y • B 2) =
      (m 1 1 * x + m 2 1 * y) • B 1 + (m 2 1 * x - m 1 1 * y) • B 2 := by
    rw [map_add, map_smul, map_smul, hAB, hAB, h01, h02, htr, hsym]
    module
  have hcoord (x y x' y' : ℝ) (h : x • B 1 + y • B 2 = x' • B 1 + y' • B 2) :
      x = x' ∧ y = y' := by
    have h1 := congrArg (fun z => ⟪B 1, z⟫) h
    have h2 := congrArg (fun z => ⟪B 2, z⟫) h
    simp only [inner_add_right, real_inner_smul_right, hBB] at h1 h2
    simp at h1 h2
    exact ⟨h1, h2⟩
  have hplane (w : EuclideanSpace ℝ (Fin 3)) (hw : ⟪w, d⟫ = 0) :
      w = ⟪B 1, w⟫ • B 1 + ⟪B 2, w⟫ • B 2 := by
    conv_lhs => rw [← B.sum_repr' w]
    rw [Fin.sum_univ_three, hB, real_inner_comm, hw, zero_smul, zero_add]
  -- a unit fixed vector of the plane
  have hunit : m 1 1 ^ 2 + m 2 1 ^ 2 = 1 := by linear_combination h11
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ m 1 1 * x + m 2 1 * y = x ∧
      m 2 1 * x - m 1 1 * y = y := by
    by_cases h1 : m 1 1 = -1
    · have h2 : m 2 1 = 0 := by
        have h3 : m 2 1 ^ 2 = 0 := by rw [h1] at hunit; linarith
        exact pow_eq_zero_iff two_ne_zero |>.mp h3
      exact ⟨0, 1, by norm_num, by rw [h2]; ring, by rw [h1, h2]; ring⟩
    · have h2 : 0 < 2 * (1 + m 1 1) := by
        have h3 : -1 ≤ m 1 1 := by nlinarith [sq_nonneg (m 2 1)]
        have h4 : -1 < m 1 1 := lt_of_le_of_ne h3 (Ne.symm h1)
        linarith
      set r := Real.sqrt (2 * (1 + m 1 1)) with hr
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
      have hr2 : r ^ 2 = 2 * (1 + m 1 1) := Real.sq_sqrt h2.le
      refine ⟨(1 + m 1 1) / r, m 2 1 / r, ?_, ?_, ?_⟩
      · field_simp
        linear_combination hunit - hr2
      · field_simp
        linear_combination hunit
      · field_simp
        ring
  have he1 : ⟪x • B 1 + y • B 2, x • B 1 + y • B 2⟫ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hBB]
    simp
    linear_combination hxy
  refine ⟨x • B 1 + y • B 2, ?_, ?_, ?_, fun w hAw hw => ?_⟩
  · rw [norm_eq_sqrt_real_inner, he1, Real.sqrt_one]
  · rw [hact, hx, hy]
  · rw [← hB]
    simp only [inner_add_left, real_inner_smul_left, hBB]
    simp
  · have hwp := hplane w hw
    set p := ⟪B 1, w⟫
    set q := ⟪B 2, w⟫
    have h1 := hact p q
    rw [← hwp, hAw] at h1
    have h2 := hcoord p q _ _ (hwp.symm.trans h1)
    -- the fixed vectors of the plane are proportional
    have h3 : p * y = q * x := by
      have h4 : (1 - m 1 1) * (p * y - q * x) = 0 := by
        linear_combination y * h2.1 + q * hx
      have h5 : (1 + m 1 1) * (p * y - q * x) = 0 := by
        linear_combination (-x) * h2.2 + (-p) * hy
      linear_combination (1/2 : ℝ) * h4 + (1/2 : ℝ) * h5
    refine ⟨p * x + q * y, ?_⟩
    have h6 : p = (p * x + q * y) * x := by linear_combination (-p) * hxy + y * h3
    have h7 : q = (p * x + q * y) * y := by linear_combination (-q) * hxy - x * h3
    rw [smul_add, smul_smul, smul_smul, ← h6, ← h7]
    exact hwp

end HearingTetrahedra.Wave.OrbitCover
