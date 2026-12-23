import HearingTetrahedra.Wave.FirstArrival.ProductApexPhysicalRows

/-! # Frozen pole and active-area order for a product width tie -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint
open HearingTetrahedra.ActiveRow Geometry
open HearingTetrahedra.AreaNormals (len opening)
open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- On a width tie the smaller planar normal has strictly subunit norm,
and the active cosine is exactly half that norm. -/
theorem product_widthTie_cos {v : Face → Point} (G : ProductGeometry v)
    (h : ‖altitudeNormals v G.j‖^2 =
      2 * (-⟪altitudeNormals v G.j, altitudeNormals v G.k⟫)) :
    0 < ‖altitudeNormals v G.j‖ ∧ ‖altitudeNormals v G.j‖ < 1 ∧
      cos (dihedral v G.j.succ 0) = ‖altitudeNormals v G.j‖ / 2 := by
  have hj := altitudeNormal_pos G.independent G.j
  have hx := product_two_mul_X_le_norm_sq_k G
  rw [← real_inner_comm (altitudeNormals v G.k) (altitudeNormals v G.j)] at hx
  have hy := product_scale_sq_add_planar_sq G
  have hs : 0 < G.scale^2 := sq_pos_of_pos G.scale_pos
  have hJ2 : ‖altitudeNormals v G.j‖^2 < 1 := by linarith only [hx,h,hy,hs]
  have hJ : ‖altitudeNormals v G.j‖ < 1 := by
    nlinarith only [hJ2, sq_nonneg (‖altitudeNormals v G.j‖-1)]
  refine ⟨hj,hJ,?_⟩
  rw [cos_dihedral_grad G.independent]
  change -⟪altitudeNormals v G.j, grad v 0⟫ /
    (‖altitudeNormals v G.j‖ * ‖grad v 0‖) = _
  rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal],
    inner_neg_right,neg_neg,norm_neg,norm_altitudeBaseNormal G.height,mul_one,
    ← real_inner_comm (altitudeNormals v G.j) (altitudeBaseNormal v),product_projection_j G]
  field_simp [hj.ne']
  linarith only [h]

/-- A frozen angle read from the width-tie projection is a simple
frozen pole, not an ordinary positive-clearance retrace. -/
theorem widthTie_angular_pole {k : Key} {r : ℝ}
    (hpos : 0 < r) (hlt : r < 1) (hc : cos k.angle = r/2) :
    π/3 < k.angle ∧ k.angle < π/2 ∧
      arcsin (r/2) = π/2-k.angle ∧ k.den (tan (arcsin (r/2))) = 0 := by
  have hlo : π/3 < k.angle := by
    by_contra h
    have hcos := cos_le_cos_of_nonneg_of_le_pi k.anglePos.le
      (by linarith [pi_pos] : π/3 ≤ π) (le_of_not_gt h)
    rw [cos_pi_div_three,hc] at hcos
    linarith only [hcos,hlt]
  have hhi : k.angle < π/2 := by
    by_contra h
    have hcos := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2)
      k.angleLt.le (le_of_not_gt h)
    rw [cos_pi_div_two,hc] at hcos
    linarith only [hcos,hpos]
  have hf : arcsin (r/2) = π/2 - k.angle := by
    rw [← hc,← sin_pi_div_two_sub]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [k.anglePos])
  have ht : arctan (tan (π/2-k.angle)) = π/2-k.angle := by
    apply arctan_tan <;> linarith [pi_pos,k.anglePos]
  have hangle : 2*k.nu*(π/2-k.angle) = π*k.nu - 2*π := by
    unfold Key.nu
    field_simp [k.anglePos.ne']
  refine ⟨hlo,hhi,hf,?_⟩
  rw [hf,Key.den,ht,hangle,cos_sub_two_pi,sub_self]

end HearingTetrahedra.Wave.FirstArrival
