import HearingTetrahedra.FourFacePaths.Width
import HearingTetrahedra.SkewLines
import HearingTetrahedra.AreaNormals.Volume

/-!
# The common scale of opposite-edge returns

The scale of the shape is expressed by the volume and the product of the four face areas. The
skew sine is computed from the directions of the two opposite edges.
-/

noncomputable section

namespace HearingTetrahedra.CumulativeOrders

open TetraGram FourFacePaths SkewLines Matrix WithLp InnerProductGeometry
open scoped BigOperators

/-- The Cartesian vector of the outward gradient of a barycentric coordinate. -/
def outwardGradient (v : Face → Point) (i : Face) : Fin 3 → ℝ :=
  ofLp (-grad v i)

/-- The product of the four physical face areas. -/
def faceAreaProduct (v : Face → Point) : ℝ := ∏ i, faceArea v i

/-- The common scale supplied by the volume and the product of the face areas. -/
def heatScale (v : Face → Point) : ℝ :=
  (3 * volume v) ^ 4 / (6 * volume v * faceAreaProduct v)

/-- The common scale is strictly positive for every nondegenerate tetrahedron. -/
theorem heatScale_pos (v : Face → Point) (hv : AffineIndependent ℝ v) :
    0 < heatScale v := by
  have hV := volume_pos v hv
  have hP : 0 < faceAreaProduct v := Finset.prod_pos fun i _ => faceArea_pos v hv i
  unfold heatScale
  positivity

/-- Euclidean Cartesian length is homogeneous with absolute scale. -/
theorem cartesianLength_smul (c : ℝ) (u : Fin 3 → ℝ) :
    length (c • u) = |c| * length u := by
  rw [length_eq_norm, toLp_smul, norm_smul, Real.norm_eq_abs, ← length_eq_norm]

/-- A simultaneous dilation of three vectors scales their determinant cubically. -/
theorem tripleProduct_smul (c : ℝ) (u v w : Fin 3 → ℝ) :
    (c • u) ⬝ᵥ ((c • v) ⨯₃ (c • w)) = c ^ 3 * (u ⬝ᵥ (v ⨯₃ w)) := by
  rw [LinearMap.map_smul₂, map_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- The outward gradient is a common signed rescaling of the oriented area vector. -/
theorem outwardGradient_eq_areaVector (v : Face → Point) (i : Face) :
    outwardGradient v i = (-2 / signedContent v) • AreaNormals.areaVector v i := by
  simp only [outwardGradient, grad, ofLp_smul, normal,
    AreaNormals.areaVector, smul_smul, ← neg_smul]
  congr 1
  ring

/-- The Euclidean norm of an outward gradient is the face area divided by three
times the tetrahedral volume. -/
theorem length_outwardGradient (v : Face → Point) (hv : AffineIndependent ℝ v) (i : Face) :
    length (outwardGradient v i) = faceArea v i / (3 * volume v) := by
  have h := abs_ne_zero.mpr (signedContent_ne_zero v hv)
  rw [outwardGradient_eq_areaVector, AreaNormals.areaVector, cartesianLength_smul,
    cartesianLength_smul, abs_div, length_eq_norm, faceArea, volume, normal]
  norm_num
  field_simp [h]
  ring

/-- The four outward gradients balance in every order. -/
theorem outwardGradient_balance (v : Face → Point) (σ : Equiv.Perm Face) :
    outwardGradient v (σ 0) + outwardGradient v (σ 1) +
      outwardGradient v (σ 2) + outwardGradient v (σ 3) = 0 := by
  have h := (Equiv.sum_comp σ (grad v)).trans (grad_sum v)
  have hn := congrArg (fun x : Point => ofLp (-x)) h
  simpa only [Fin.sum_univ_four, outwardGradient, ofLp_neg, ofLp_add, ofLp_zero,
    neg_zero, ← neg_add] using hn

/-- The absolute determinant of any three distinct outward gradients is
the reciprocal of six times the volume. -/
theorem outwardGradient_abs_det (v : Face → Point) (hv : AffineIndependent ℝ v)
    {h i j : Face} (hhi : h ≠ i) (hhj : h ≠ j) (hij : i ≠ j) :
    |outwardGradient v h ⬝ᵥ (outwardGradient v i ⨯₃ outwardGradient v j)| =
      (6 * volume v)⁻¹ := by
  have h := abs_ne_zero.mpr (signedContent_ne_zero v hv)
  rw [outwardGradient_eq_areaVector, outwardGradient_eq_areaVector, outwardGradient_eq_areaVector,
    tripleProduct_smul, abs_mul, abs_pow, AreaNormals.areaVector_det v hhi hhj hij,
    abs_div, volume]
  norm_num
  field_simp [h]
  ring

/-- The gradient determinant divided by the four gradient
lengths equals the common scale from the physical area product. -/
theorem heatScale_eq_gradient_ratio (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    |outwardGradient v (σ 0) ⬝ᵥ (outwardGradient v (σ 1) ⨯₃ outwardGradient v (σ 2))| /
      (∏ i, length (outwardGradient v i)) = heatScale v := by
  have hV := (volume_pos v hv).ne'
  have hprod : (∏ i, length (outwardGradient v i)) =
      faceAreaProduct v / (3 * volume v) ^ 4 := by
    simp only [faceAreaProduct, length_outwardGradient v hv, Fin.prod_univ_four]
    field_simp [hV]
  have hP : faceAreaProduct v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (faceArea_pos v hv i).ne'
  rw [outwardGradient_abs_det v hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
    (σ.injective.ne (by decide : (0 : Face) ≠ 2)) (σ.injective.ne (by decide : (1 : Face) ≠ 2)),
    hprod, heatScale]
  field_simp [hV, hP]

end HearingTetrahedra.CumulativeOrders
