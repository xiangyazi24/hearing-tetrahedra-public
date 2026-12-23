import HearingTetrahedra.FirstActive.NonzeroPairReflection

/-!
# Active openings for the type `pair false`

Off the hinge `bd` is active: an obtuse opening is immediate, and an acute opening satisfies the
short-resultant certificate.  On the hinge `bd` is right and `ac` is active.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace NonzeroPairChart

variable {w : Face → Point} (C : NonzeroPairChart w)

/-- Orthogonal outward gradients give a right opening. -/
theorem dihedral_eq_right_of_inner_zero {z : Face → Point} (hz : AffineIndependent ℝ z)
    {a b : Face} (h : ⟪grad z a, grad z b⟫ = 0) : dihedral z a b = Real.pi / 2 := by
  rw [dihedral_eq_pi_sub_angle_grad hz, inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mp h]
  ring

/-- Away from the hinge, the cross edge `bd` is active. -/
theorem active_bd_off_hinge (hh : C.H ≠ C.u * C.v) : ActiveEdge w (C.σ 1) (C.σ 3) := by
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · apply activeEdge_of_short_resultant C.independent C.four_bd.ab
    · rw [C.dot_bd]
      dsimp only [u, v] at hlt
      linarith
    · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [C.norm_b, C.resultant_bd]
      exact C.U_gt_u
    · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [C.norm_d, C.resultant_bd]
      exact C.U_gt_v
  · apply activeEdge_of_cos_certificate C.independent C.four_bd.ab (Or.inl ?_)
    rw [cos_dihedral_grad C.independent, C.dot_bd]
    have hn₁ : 0 < ‖grad w (C.σ 1)‖ := norm_pos_iff.mpr (grad_ne_zero C.independent _)
    have hn₂ : 0 < ‖grad w (C.σ 3)‖ := norm_pos_iff.mpr (grad_ne_zero C.independent _)
    dsimp only [u, v] at hgt
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos hn₁ hn₂)

/-- On the hinge, the opposite cross edge `bd` is right. -/
theorem dihedral_bd_hinge (hh : C.H = C.u * C.v) :
    dihedral w (C.σ 1) (C.σ 3) = Real.pi / 2 := by
  apply dihedral_eq_right_of_inner_zero C.independent
  rw [C.dot_bd, hh]
  dsimp only [u, v]
  ring

/-- On the hinge, the cross edge `ac` is active. -/
theorem active_ac_hinge (hh : C.H = C.u * C.v) : ActiveEdge w (C.σ 0) (C.σ 2) := by
  apply activeEdge_of_short_resultant C.independent C.four_ac.ab
  · rw [C.dot_ac, hh]
    have hz := C.hinge_z_pos hh
    dsimp only [u, v] at hz ⊢
    nlinarith only [hz]
  · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [C.norm_a, C.resultant_ac]
    exact C.hinge_x_lt_U hh
  · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [C.norm_c, C.resultant_ac]
    exact C.hinge_y_lt_U hh

end NonzeroPairChart

end HearingTetrahedra.FirstActive
