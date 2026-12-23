import HearingTetrahedra.BridgeLaw.Tetrahedron
import HearingTetrahedra.BridgeReading.CrossMoment
import HearingTetrahedra.HeatEdge

/-!
# The surface area and the edge coefficient of a tetrahedron

The mean of the bridge maximum of a tetrahedron is a multiple of the surface area,
and its second moment is a sum over the six edges.  With the value of the cross
moment, the area and edge readings of the cubic heat function are the surface area
and the heat edge coefficient.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory InnerProductGeometry
open HearingTetrahedra.HeatReadings HearingTetrahedra.TetraGram
open OpenProblems.QEDM009
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeLaw

/-- Almost surely the bridge maximum is the sum of the four projected maxima. -/
theorem tetraMax_ae_eq (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    tetraMax v =ᵐ[bridgeProb Point] fun ω => ∑ i, lineMax (HeatReadings.step v i) ω := by
  have h := ae_all_iff.mpr fun i => ae_tendsto_lineGridMax (HeatReadings.step v i)
  filter_upwards [(tetraGridMax_increases v hv).2, h] with ω h1 h2
  exact tendsto_nhds_unique h1 (tendsto_finsetSum _ fun i _ => h2 i)

/-- The length of a normalized face step. -/
theorem norm_faceStep (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (i : Fin 4) :
    ‖HeatReadings.step v i‖ = faceArea v i / (3 * TetraGram.volume v) := by
  have h0 : |signedContent v| ≠ 0 := abs_ne_zero.mpr (signedContent_ne_zero v hv)
  rw [step_eq v hv, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, faceArea, TetraGram.volume]
  field_simp
  ring

/-- The normalized face steps have sum zero. -/
theorem sum_faceStep (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∑ i, HeatReadings.step v i = 0 := by
  simp_rw [step_eq v hv]
  rw [← Finset.smul_sum, normal_sum, smul_zero]

/-- The inner product of two face steps in terms of the interior dihedral angle. -/
theorem inner_faceStep (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (i j : Fin 4) :
    ⟪HeatReadings.step v i, HeatReadings.step v j⟫ =
      -(‖HeatReadings.step v i‖ * ‖HeatReadings.step v j‖ * Real.cos (dihedral v i j)) := by
  have h := cos_angle_mul_norm_mul_norm (normal v i) (normal v j)
  rw [step_eq v hv, step_eq v hv, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, dihedral, Real.cos_pi_sub, ← h, Real.norm_eq_abs]
  linear_combination (-(Real.cos (angle (normal v i) (normal v j)) * ‖normal v i‖ * ‖normal v j‖)) *
    abs_mul_abs_self (-(signedContent v)⁻¹)

/-- The mean of the bridge maximum is a multiple of the surface area. -/
theorem integral_tetraMax (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∫ ω, tetraMax v ω ∂bridgeProb Point =
      √Real.pi * surfaceArea v / (6 * TetraGram.volume v) := by
  have hV := (volume_pos v hv).ne'
  rw [integral_congr_ae (tetraMax_ae_eq v hv),
    integral_finsetSum _ fun i _ => (integrable_lineMax (HeatReadings.step v i)).1]
  simp_rw [integral_lineMax, norm_faceStep v hv]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← surfaceArea]
  field_simp
  ring

/-- The second moment of the bridge maximum is the full sum of mixed moments. -/
theorem integral_tetraMax_sq_eq_sum (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∫ ω, tetraMax v ω ^ 2 ∂bridgeProb Point = ∑ i, ∑ j,
      ∫ ω, lineMax (HeatReadings.step v i) ω * lineMax (HeatReadings.step v j) ω
        ∂bridgeProb Point := by
  have h : (fun ω => tetraMax v ω ^ 2) =ᵐ[bridgeProb Point] fun ω =>
      ∑ i, ∑ j, lineMax (HeatReadings.step v i) ω * lineMax (HeatReadings.step v j) ω := by
    filter_upwards [tetraMax_ae_eq v hv] with ω hω
    rw [hω, sq, Finset.sum_mul_sum]
  rw [integral_congr_ae h, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_lineMax_mul _ _]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => integrable_lineMax_mul _ _

/-- The second moment of the bridge maximum is a sum over the six pairs of faces. -/
theorem integral_tetraMax_sq (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∫ ω, tetraMax v ω ^ 2 ∂bridgeProb Point =
      2 * (edges fun i j => ‖HeatReadings.step v i‖ * ‖HeatReadings.step v j‖ *
        (crossMoment (dihedral v i j) + Real.cos (dihedral v i j))).sum := by
  have hz : ∑ i, ∑ j, ⟪HeatReadings.step v i, HeatReadings.step v j⟫ = 0 := by
    simp_rw [← inner_sum, ← sum_inner]
    rw [sum_faceStep v hv, inner_zero_left]
  have hd (i : Fin 4) : ∫ ω, lineMax (HeatReadings.step v i) ω * lineMax (HeatReadings.step v i) ω
      ∂bridgeProb Point = ⟪HeatReadings.step v i, HeatReadings.step v i⟫ := by
    simp_rw [← sq]
    rw [integral_lineMax_sq, real_inner_self_eq_norm_sq]
  have hm (i j : Fin 4) := integral_lineMax_mul (inner_faceStep v hv i j)
  rw [integral_tetraMax_sq_eq_sum v hv]
  simp only [Fin.sum_univ_four, edges, Multiset.sum_cons, Multiset.sum_zero] at hz ⊢
  rw [hd 0, hd 1, hd 2, hd 3, hm 0 1, hm 0 2, hm 0 3, hm 1 0, hm 1 2, hm 1 3, hm 2 0, hm 2 1,
    hm 2 3, hm 3 0, hm 3 1, hm 3 2, dihedral_comm v 1 0, dihedral_comm v 2 0,
    dihedral_comm v 2 1, dihedral_comm v 3 0, dihedral_comm v 3 1, dihedral_comm v 3 2]
  rw [inner_faceStep v hv 0 1, inner_faceStep v hv 0 2, inner_faceStep v hv 0 3, inner_faceStep v hv 1 0,
    inner_faceStep v hv 1 2, inner_faceStep v hv 1 3, inner_faceStep v hv 2 0, inner_faceStep v hv 2 1,
    inner_faceStep v hv 2 3, inner_faceStep v hv 3 0, inner_faceStep v hv 3 1, inner_faceStep v hv 3 2,
    dihedral_comm v 1 0, dihedral_comm v 2 0, dihedral_comm v 2 1, dihedral_comm v 3 0,
    dihedral_comm v 3 1, dihedral_comm v 3 2] at hz
  linear_combination hz

/-- With the value of the cross moment, the second moment of the bridge maximum is
a multiple of the heat edge coefficient. -/
theorem integral_tetraMax_sq_eq_heatEdge (hB : BridgeCrossMoment) (v : Fin 4 → Point)
    (hv : AffineIndependent ℝ v) :
    ∫ ω, tetraMax v ω ^ 2 ∂bridgeProb Point = heatEdge v / (18 * TetraGram.volume v) := by
  have hV := (volume_pos v hv).ne'
  have h (i j : Fin 4) (hij : i ≠ j) : ‖HeatReadings.step v i‖ * ‖HeatReadings.step v j‖ *
      (crossMoment (dihedral v i j) + Real.cos (dihedral v i j)) =
        edgeLength v i j * ((Real.pi ^ 2 - dihedral v i j ^ 2) / dihedral v i j) /
          (36 * TetraGram.volume v) := by
    have hθ := dihedral_mem_Ioo v hv i j hij
    have hθ0 := hθ.1.ne'
    have hs := faceArea_mul_sin v i j hij
    rw [hB _ hθ.1 hθ.2, sub_add_cancel, norm_faceStep v hv, norm_faceStep v hv]
    field_simp
    linear_combination (36 * (Real.pi ^ 2 - dihedral v i j ^ 2)) * hs
  rw [integral_tetraMax_sq v hv]
  simp only [heatEdge, edges, Multiset.sum_cons, Multiset.sum_zero]
  rw [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
    h 1 3 (by decide), h 2 3 (by decide)]
  field_simp
  ring

/-- The bridge maximum of a tetrahedron has finite first and second moments. -/
theorem integrable_tetraMax (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    Integrable (tetraMax v) (bridgeProb Point) ∧
      Integrable (fun ω => tetraMax v ω ^ 2) (bridgeProb Point) := by
  obtain ⟨c, hc, h⟩ := tetraMax_tail v hv
  exact integrable_moments_of_tail (measurable_tetraMax v hv) (tetraMax_nonneg v hv) hc
    (by norm_num) h

/-- The area reading of the cubic heat function of a tetrahedron is its surface area. -/
theorem readArea_eq_surfaceArea (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) {h : ℝ → ℝ}
    (hh : IsCubicHeat h (TetraGram.volume v) (bridgeProb Point) (tetraMax v)) :
    readArea h = surfaceArea v := by
  have hV := (volume_pos v hv).ne'
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [readArea_eq (measurable_tetraMax v hv) (tetraMax_nonneg v hv) (integrable_tetraMax v hv).1 hh,
    integral_tetraMax v hv]
  field_simp

/-- With the value of the cross moment, the edge reading of the cubic heat function
of a tetrahedron is its heat edge coefficient. -/
theorem readEdges_eq_heatEdge (hB : BridgeCrossMoment) (v : Fin 4 → Point)
    (hv : AffineIndependent ℝ v) {h : ℝ → ℝ}
    (hh : IsCubicHeat h (TetraGram.volume v) (bridgeProb Point) (tetraMax v)) :
    readEdges h = heatEdge v := by
  have hV := (volume_pos v hv).ne'
  rw [readEdges_eq (measurable_tetraMax v hv) (tetraMax_nonneg v hv) (integrable_tetraMax v hv).1
    (integrable_tetraMax v hv).2 hh, integral_tetraMax_sq_eq_heatEdge hB v hv]
  field_simp

end HearingTetrahedra.BridgeLaw
