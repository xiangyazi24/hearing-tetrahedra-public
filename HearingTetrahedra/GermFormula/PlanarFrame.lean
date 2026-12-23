import HearingTetrahedra.GermFormula.CrossingEndpoint
import HearingTetrahedra.GermFormula.PlanarOpticalDenominator
import HearingTetrahedra.CrossMoment.OUPhysicalTransport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The planar block in its orthonormal wedge chart

The first coordinate is the inward unit normal to the first wall; the
second is the distinguished inward wall ray. The change of coordinates is
volume preserving. In these coordinates the wedge is exactly the
one used by the killed OU kernel.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set InnerProductGeometry
open CrossMoment
open WithLp
open scoped InnerProductSpace BigOperators

/-- The first face normal is nonzero by the positive two-label minor. -/
theorem planar_a_ne (D : PlanarBlock) : D.a ≠ 0 := by
  intro h
  have hp := D.area_pos
  simp [h] at hp

theorem planar_b_ne (D : PlanarBlock) : D.b ≠ 0 := by
  intro h
  have hp := D.area_pos
  simp [h] at hp

def firstUnitNormal (D : PlanarBlock) : BlockPlane := ‖D.a‖⁻¹ • D.a

theorem firstUnitNormal_norm (D : PlanarBlock) : ‖firstUnitNormal D‖ = 1 := by
  have h := norm_pos_iff.mpr (planar_a_ne D)
  rw [firstUnitNormal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    inv_mul_cancel₀ h.ne']

theorem firstUnitNormal_wall (D : PlanarBlock) : ⟪firstUnitNormal D,D.wall⟫_ℝ = 0 := by
  rw [firstUnitNormal,real_inner_smul_left,D.wall_first,mul_zero]

/-- The physical two-axis frame. -/
def wallFrameVec (D : PlanarBlock) : Fin 2 → BlockPlane := ![firstUnitNormal D,D.wall]

theorem wallFrame_orthonormal (D : PlanarBlock) : Orthonormal ℝ (wallFrameVec D) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [wallFrameVec,firstUnitNormal_norm]
  · simp [wallFrameVec,firstUnitNormal_wall]
  · simp [wallFrameVec]
    rw [real_inner_comm]
    exact firstUnitNormal_wall D
  · simp [wallFrameVec,D.wall_unit]

/-- Complete physical orthonormal basis, since the plane has
dimension two. -/
def wallBasis (D : PlanarBlock) : OrthonormalBasis (Fin 2) ℝ BlockPlane :=
  OrthonormalBasis.mk (wallFrame_orthonormal D)
    ((wallFrame_orthonormal D).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp)).ge

theorem wallBasis_apply (D : PlanarBlock) (i : Fin 2) :
    wallBasis D i = wallFrameVec D i := by simp [wallBasis]

/-- OU coordinates are the unbundled pair of physical orthonormal
components. -/
def wallCoords (D : PlanarBlock) : BlockPlane ≃ᵐ OUGaussianKernel.Plane :=
  (wallBasis D).measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm

theorem wallCoords_preserving (D : PlanarBlock) : MeasurePreserving (wallCoords D) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 2)).comp (wallBasis D).measurePreserving_measurableEquiv

theorem wallCoords_inner (D : PlanarBlock) (x : BlockPlane) (i : Fin 2) :
    wallCoords D x i = ⟪wallFrameVec D i,x⟫_ℝ := by
  change (wallBasis D).repr x i = _
  rw [OrthonormalBasis.repr_apply_apply,wallBasis_apply]

theorem wallCoords_zero (D : PlanarBlock) (x : BlockPlane) :
    wallCoords D x 0 = ‖D.a‖⁻¹ * ⟪D.a,x⟫_ℝ := by
  rw [wallCoords_inner]
  simp [wallFrameVec,firstUnitNormal,real_inner_smul_left]

theorem wallCoords_one (D : PlanarBlock) (x : BlockPlane) :
    wallCoords D x 1 = ⟪D.wall,x⟫_ℝ := by
  simp [wallCoords_inner,wallFrameVec]

/-- Coordinate dot and norm identities. -/
theorem wallCoords_dot (D : PlanarBlock) (x y : BlockPlane) :
    ⟪x,y⟫_ℝ = wallCoords D x 0 * wallCoords D y 0 +
      wallCoords D x 1 * wallCoords D y 1 := by
  have h := (wallBasis D).repr.inner_map_map x y
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_two] at h
  have h' : ⟪x,y⟫_ℝ = wallCoords D y 0 * wallCoords D x 0 +
      wallCoords D y 1 * wallCoords D x 1 := h.symm
  rw [h']
  ring

theorem wallCoords_norm_sq (D : PlanarBlock) (x : BlockPlane) :
    ‖x‖^2 = (wallCoords D x 0)^2+(wallCoords D x 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,wallCoords_dot]
  ring

/-- The first half-space is the positive first coordinate. -/
theorem first_wall_iff (D : PlanarBlock) (x : BlockPlane) :
    0 < ⟪D.a,x⟫_ℝ ↔ 0 < wallCoords D x 0 := by
  rw [wallCoords_zero]
  have hp := inv_pos.mpr (norm_pos_iff.mpr (planar_a_ne D))
  exact (mul_pos_iff_of_pos_left hp).symm

/-- The two coordinates of the second normal, expressed in the physical
opening. Its second coordinate is positive, fixing the sine sign. -/
theorem second_normal_coords (D : PlanarBlock) (U : OpticalWindows D) :
    wallCoords D D.b 0 = -‖D.b‖*cos D.theta ∧
    wallCoords D D.b 1 = ‖D.b‖*sin D.theta := by
  obtain ⟨ht,_,htπ,_,_⟩ := optical_opening U
  have hn := norm_pos_iff.mpr (planar_a_ne D)
  have hb : 0<‖D.b‖ := norm_pos_iff.mpr (planar_b_ne D)
  have h₀ : wallCoords D D.b 0 = -‖D.b‖*cos D.theta := by
    rw [wallCoords_zero,PlanarBlock.theta,cos_pi_sub]
    have hcos := cos_angle_mul_norm_mul_norm D.a D.b
    rw [← hcos]
    field_simp [hn.ne']
  have h₁ : 0 < wallCoords D D.b 1 := by
    rw [wallCoords_one,real_inner_comm]
    exact D.wall_inward
  have hs : 0 < sin D.theta := sin_pos_of_pos_of_lt_pi ht htπ
  have hsq := wallCoords_norm_sq D D.b
  rw [h₀,mul_pow,neg_sq] at hsq
  refine ⟨h₀,(pow_left_inj₀ h₁.le (mul_nonneg hb.le hs.le) two_ne_zero).mp ?_⟩
  rw [mul_pow]
  nlinarith [congrArg (fun t : ℝ => ‖D.b‖^2 * t) (sin_sq_add_cos_sq D.theta)]

/-- The physical wedge is the exact standard OU wedge under the
volume-preserving coordinate equivalence. -/
theorem block_wedge_iff (D : PlanarBlock) (U : OpticalWindows D) (x : BlockPlane) :
    0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ ↔ wallCoords D x ∈ OUKilledDyadic.wedge D.theta := by
  obtain ⟨h₀,h₁⟩ := second_normal_coords D U
  have hb := norm_pos_iff.mpr (planar_b_ne D)
  rw [OUKilledDyadic.wedge]
  change (0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ) ↔
    (0 < wallCoords D x 0 ∧ 0 < sin D.theta*wallCoords D x 1-cos D.theta*wallCoords D x 0)
  rw [first_wall_iff,wallCoords_dot D D.b x,h₀,h₁]
  have h : -‖D.b‖*cos D.theta*wallCoords D x 0 +
      ‖D.b‖*sin D.theta*wallCoords D x 1 =
    ‖D.b‖*(sin D.theta*wallCoords D x 1-cos D.theta*wallCoords D x 0) := by ring
  rw [h,mul_pos_iff_of_pos_left hb]

/-- Transport the exact killed-wedge area chart to the physical
block frame. Its radial coordinate is squared radius divided by two. -/
def blockPlaneChart (D : PlanarBlock) (p : ℝ × ℝ) : BlockPlane :=
  (wallCoords D).symm (OUPhysicalTransport.planeChart p)

theorem blockPlaneChart_preserving (D : PlanarBlock) (U : OpticalWindows D) :
    MeasurePreserving (blockPlaneChart D) (OUHalfStepTrace.polarArea D.theta)
      (volume.restrict {x : BlockPlane | 0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ}) := by
  obtain ⟨hθ,_,hπ,_,_⟩ := optical_opening U
  have h := (wallCoords_preserving D).symm (wallCoords D)
  let W : Set BlockPlane := {x | 0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ}
  have he : (wallCoords D).symm ⁻¹' W = OUKilledDyadic.wedge D.theta := by
    ext x
    simpa only [W,mem_preimage,Set.mem_ofPred_eq,MeasurableEquiv.apply_symm_apply] using
      block_wedge_iff D U ((wallCoords D).symm x)
  have hR := h.restrict_preimage_emb (wallCoords D).symm.measurableEmbedding W
  rw [he] at hR
  exact hR.comp (OUPhysicalTransport.planeChart_preserving hθ hπ)

end HearingTetrahedra.GermFormula.BlockAmplitude
