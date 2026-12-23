import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Orthogonal sections of two lines

Distance formulas in the section normal to an edge. The axis has origin zero and direction `u`.
Its distance to the line through `y` parallel to `e` is the distance from `y` to the plane
spanned by `u,e`. Both minima below are over entire lines, without any segment restriction.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open InnerProductGeometry Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed coefficient of the foot of `x` on the axis in direction `u`. -/
def axial (u x : E) : ℝ := ⟪u, x⟫ / ‖u‖ ^ 2

/-- Orthogonal projection perpendicular to `u`, with the zero direction
giving the identity map. -/
def transverse (u : E) : E →ₗ[ℝ] E where
  toFun x := x - axial u x • u
  map_add' x y := by
    simp only [axial, inner_add_right, add_div, add_smul]
    module
  map_smul' t x := by
    simp only [axial, real_inner_smul_right, RingHom.id_apply, mul_div_assoc,
      mul_smul, smul_sub]

/-- Projection removes the component on the axis. -/
theorem transverse_apply (u x : E) : transverse u x = x - axial u x • u := rfl

/-- The axis projects to zero. -/
@[simp] theorem transverse_self (u : E) : transverse u u = 0 := by
  by_cases h : u = 0
  · rw [h, map_zero]
  rw [transverse_apply, axial, real_inner_self_eq_norm_sq, div_self
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)), one_smul, sub_self]

/-- The projected vector is perpendicular to the axis. -/
theorem inner_transverse (u x : E) : ⟪u, transverse u x⟫ = 0 := by
  by_cases h : u = 0
  · rw [h, inner_zero_left]
  rw [transverse_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    axial, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)), sub_self]

/-- Projection fixes vectors perpendicular to the axis. -/
theorem transverse_of_inner_zero {u x : E} (h : ⟪u, x⟫ = 0) : transverse u x = x := by
  rw [transverse_apply, axial, h, zero_div, zero_smul, sub_zero]

/-- The squared transverse length is determined by the Gram determinant,
in a form valid even on the zero axis. -/
theorem transverse_gram (u x : E) :
    ‖transverse u x‖ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
  by_cases h : u = 0
  · simp [h]
  have hu := norm_ne_zero_iff.mpr h
  rw [transverse_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, axial]
  field_simp
  ring

end HearingTetrahedra.WedgeBounds
