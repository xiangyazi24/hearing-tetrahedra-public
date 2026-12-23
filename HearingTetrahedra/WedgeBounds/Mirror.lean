import HearingTetrahedra.WedgeBounds.Cross
import HearingTetrahedra.WedgeBounds.CrossSection

/-!
# Reflected displacement about the trial axis

The reflection formula expresses the separation of two mirror images as twice the distance to
their common axis times the absolute sine of the dihedral angle.
-/

namespace HearingTetrahedra.WedgeBounds

open InnerProductGeometry Matrix WithLp
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear reflection in the plane perpendicular to a unit normal `n`. -/
noncomputable def mirror (n : E) : E →ₗ[ℝ] E where
  toFun x := x - (2 * ⟪n, x⟫) • n
  map_add' x y := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' t x := by
    simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]
    rw [mul_left_comm 2 t]

/-- Reflection subtracts twice the normal component. -/
theorem mirror_apply (n x : E) : mirror n x = x - (2 * ⟪n, x⟫) • n := rfl

/-- Vectors in the mirror plane are fixed. -/
theorem mirror_fixed {n x : E} (h : ⟪n, x⟫ = 0) : mirror n x = x := by
  rw [mirror_apply, h, mul_zero, zero_smul, sub_zero]

/-- Reflection with a unit normal preserves the inner product. -/
theorem mirror_inner {n : E} (hn : ‖n‖ = 1) (x y : E) :
    ⟪mirror n x, mirror n y⟫ = ⟪x, y⟫ := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [mirror_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x n, hnn, mul_one]
  ring

/-- Reflection with a unit normal preserves length. -/
theorem norm_mirror {n : E} (hn : ‖n‖ = 1) (x : E) : ‖mirror n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq (mirror n x), mirror_inner hn, real_inner_self_eq_norm_sq]

open HearingTetrahedra.TetraGram (Point)

/-- Exchanging the two unit directions in a weighted difference preserves its length. -/
private theorem norm_swap_units {n m : Point} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (s t : ℝ) : ‖s • m - t • n‖ = ‖s • n - t • m‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, hn, hm, mul_one, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm n m]

/-- Two reflections in planes containing `u` have displacement proportional to the
orthogonal distance from the axis and the absolute sine of the supplementary normal angle. -/
theorem mirror_displacement {n m u : Point} (x : Point) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0) (hmu : ⟪m, u⟫ = 0) :
    ‖mirror n x - mirror m x‖ = 2 * ‖transverse u x‖ * |Real.sin (Real.pi - angle n m)| := by
  let v := transverse u x
  let c := pointCross n m
  have hun : ⟪u, n⟫ = 0 := (real_inner_comm n u).trans hnu
  have hum : ⟪u, m⟫ = 0 := (real_inner_comm m u).trans hmu
  have hvu : ⟪v, u⟫ = 0 := (real_inner_comm u v).trans (inner_transverse u x)
  have huc : pointCross u c = 0 := by
    simp only [c, pointCross_triple, hun, hum, zero_smul, sub_zero]
  have hvc : ⟪v, c⟫ = 0 := by
    have h := inner_pointCross v u u c
    rw [huc, inner_zero_right, hvu, zero_mul, zero_sub, real_inner_self_eq_norm_sq] at h
    have hprod : ⟪v, c⟫ * ‖u‖ ^ 2 = 0 := by linarith only [h]
    exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  have hcv := pointCross_norm hvc
  have hc : ‖c‖ = |Real.sin (Real.pi - angle n m)| := by
    dsimp only [c, pointCross]
    rw [norm_ofLp_crossProduct, hn, hm, one_mul, one_mul, Real.sin_pi_sub,
      abs_of_nonneg (sin_angle_nonneg n m)]
  have hproject (z : Point) (hz : ⟪z, u⟫ = 0) : ⟪z, x⟫ = ⟪z, v⟫ := by
    simp only [v, transverse_apply, inner_sub_right, real_inner_smul_right, hz, mul_zero, sub_zero]
  have hdiff : mirror n x - mirror m x =
      (2 : ℝ) • (⟪v, m⟫ • m - ⟪v, n⟫ • n) := by
    rw [mirror_apply, mirror_apply, hproject n hnu, hproject m hmu, real_inner_comm v n,
      real_inner_comm v m, smul_sub, smul_smul, smul_smul]
    abel
  rw [hdiff, norm_smul, norm_swap_units hn hm, ← pointCross_triple, hcv, hc]
  norm_num only [v, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), ← mul_assoc]

end HearingTetrahedra.WedgeBounds
