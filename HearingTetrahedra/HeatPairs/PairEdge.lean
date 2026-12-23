import HearingTetrahedra.HeatPairs.OrthogonalSingleton
import HearingTetrahedra.HeatPairs.ZeroPair
import HearingTetrahedra.HeatPairs.ShapeComparison
import HearingTetrahedra.HeatEdge

/-!
# The heat edge coefficient separates the two zero-defect diameters

After multiplication by `3V/2`, each edge contributes the product of its two face areas times
the edge heat profile at the cosine of the interior dihedral angle.  A zero-defect partition and
an all-zero singleton with common volume, surface area, and radius then have different heat edge
coefficients.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes
open scoped RealInnerProductSpace

/-- The scaled heat contribution of a face pair, in the outward area vectors. -/
def pairHeat (v : Face → Point) (i j : Face) : ℝ :=
  faceArea v i * faceArea v j *
    PairedAreas.edgeProfile (-⟪steps v i, steps v j⟫ / (faceArea v i * faceArea v j))

/-- The scaled heat contribution is symmetric in the two faces. -/
theorem pairHeat_comm (v : Face → Point) (i j : Face) : pairHeat v i j = pairHeat v j i := by
  rw [pairHeat, pairHeat, mul_comm (faceArea v i), real_inner_comm]

/-- The geometric contribution of one edge equals its area-vector expression. -/
theorem scaled_edge_eq_pairHeat (v : Face → Point) (hv : AffineIndependent ℝ v)
    {i j : Face} (hij : i ≠ j) :
    3 / 2 * volume v * (edgeLength v i j *
        ((Real.pi ^ 2 - dihedral v i j ^ 2) / dihedral v i j)) = pairHeat v i j := by
  have hprod := mul_pos (faceArea_pos v hv i) (faceArea_pos v hv j)
  have hθ := dihedral_mem_Ioo v hv i j hij
  have hg : ⟪steps v i, steps v j⟫ = (areaGram v hv).gram i j := StrictTie.Outward.outward_inner v i j
  have hc : -⟪steps v i, steps v j⟫ / (faceArea v i * faceArea v j) =
      Real.cos (dihedral v i j) := by
    rw [hg, areaGram_entry v hv, normalGram_eq_neg_cos v hv, mul_neg, neg_neg,
      mul_div_cancel_left₀ _ hprod.ne']
  rw [pairHeat, hc, PairedAreas.edgeProfile, Real.arccos_cos hθ.1.le hθ.2.le, ← mul_assoc,
    ← faceArea_mul_sin v i j hij, mul_assoc]

/-- The scaled heat edge coefficient in any labelling of the faces. -/
theorem scaled_heatEdge (v : Face → Point) (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    3 / 2 * volume v * heatEdge v =
      pairHeat v (σ 0) (σ 1) + pairHeat v (σ 0) (σ 2) + pairHeat v (σ 0) (σ 3) +
        pairHeat v (σ 1) (σ 2) + pairHeat v (σ 1) (σ 3) + pairHeat v (σ 2) (σ 3) := by
  have hr := congrArg Multiset.sum (edges_reindex (pairHeat v) (pairHeat_comm v) σ)
  have hs : 3 / 2 * volume v * heatEdge v = (edges (pairHeat v)).sum := by
    simp only [heatEdge, edges, Multiset.sum_cons, Multiset.sum_zero, mul_add, mul_zero,
      scaled_edge_eq_pairHeat v hv (by decide : (0 : Face) ≠ 1),
      scaled_edge_eq_pairHeat v hv (by decide : (0 : Face) ≠ 2),
      scaled_edge_eq_pairHeat v hv (by decide : (0 : Face) ≠ 3),
      scaled_edge_eq_pairHeat v hv (by decide : (1 : Face) ≠ 2),
      scaled_edge_eq_pairHeat v hv (by decide : (1 : Face) ≠ 3),
      scaled_edge_eq_pairHeat v hv (by decide : (2 : Face) ≠ 3)]
  rw [hs, ← hr]
  simp only [edges, Multiset.sum_cons, Multiset.sum_zero]
  ring

/-- An orthogonal pair of faces contributes the profile at a right angle. -/
theorem pairHeat_of_orthogonal {v : Face → Point} {i j : Face}
    (h : ⟪steps v i, steps v j⟫ = 0) :
    pairHeat v i j = faceArea v i * faceArea v j * PairedAreas.edgeProfile 0 := by
  rw [pairHeat, h, neg_zero, zero_div]

/-- A cross pair of a zero-defect partition has cosine equal to its area
product over the squared diameter. -/
theorem pairHeat_of_cross {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face} {t : ℝ}
    (h : ⟪steps v i, steps v j⟫ = -(faceArea v i) ^ 2 * (faceArea v j) ^ 2 / t ^ 2) :
    pairHeat v i j =
      faceArea v i * faceArea v j * PairedAreas.edgeProfile (faceArea v i * faceArea v j / t ^ 2) := by
  have hi := (faceArea_pos v hv i).ne'
  have hj := (faceArea_pos v hv j).ne'
  rw [pairHeat, h]
  congr 2
  field_simp

/-- A long-short pair of an all-zero singleton has cosine equal to the ratio
of the two areas. -/
theorem pairHeat_of_long {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face}
    (h : ⟪steps v i, steps v j⟫ = -(faceArea v j) ^ 2) :
    pairHeat v i j =
      faceArea v i * faceArea v j * PairedAreas.edgeProfile (faceArea v j / faceArea v i) := by
  have hi := (faceArea_pos v hv i).ne'
  have hj := (faceArea_pos v hv j).ne'
  rw [pairHeat, h]
  congr 2
  field_simp

/-- At common volume, surface area, and radius, a zero-defect partition has a strictly larger
heat edge coefficient than an all-zero singleton. -/
theorem singleton_heatEdge_lt_pair {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hvP : Pair v true) (hwO : Single w true)
    (hV : volume v = volume w) (hS : surfaceArea v = surfaceArea w)
    (hR : rawMaximum v = rawMaximum w) : heatEdge w < heatEdge v := by
  obtain ⟨σ, C⟩ := pairChart_of_pair hv hvP
  obtain ⟨τ, D⟩ := orthogonalChart_of_singleton hw hwO
  have ht : ‖steps v (σ 0) + steps v (σ 1)‖ = faceArea w (τ 0) := by
    have h₁ := C.radius
    have h₂ := D.radius
    linarith
  have ht0 := faceArea_pos w hw (τ 0)
  have hd₁ := C.diameter_first
  have hd₂ := C.diameter_second
  have hp := C.area_product
  have c02 := C.cross_first
  have c03 := C.cross_second
  have c12 := C.cross_third
  have c13 := C.cross_fourth
  rw [ht] at hd₁ hd₂ hp c02 c03 c12 c13
  have hlong : faceArea w (τ 0) ^ 2 =
      faceArea w (τ 1) ^ 2 + faceArea w (τ 2) ^ 2 + faceArea w (τ 3) ^ 2 := by
    simpa only [Fin.sum_univ_three, face_one_eq, face_two_eq, face_three_eq] using D.long_sq
  have hsmall : faceArea w (τ 1) * faceArea w (τ 2) * faceArea w (τ 3) =
      9 * volume w ^ 2 / 2 := by
    simpa only [Fin.prod_univ_three, face_one_eq, face_two_eq, face_three_eq] using D.small_prod
  have hsum : faceArea v (σ 0) + faceArea v (σ 1) + faceArea v (σ 2) + faceArea v (σ 3) =
      faceArea w (τ 0) + faceArea w (τ 1) + faceArea w (τ 2) + faceArea w (τ 3) := by
    have h₁ := Equiv.sum_comp σ (faceArea v)
    have h₂ := Equiv.sum_comp τ (faceArea w)
    simp only [Fin.sum_univ_four] at h₁ h₂
    rw [h₁, h₂]
    simpa only [surfaceArea, Fin.sum_univ_four] using hS
  have hlt := scaled_edge_sum_lt ht0
    (faceArea_pos v hv (σ 0)) (faceArea_pos v hv (σ 1))
    (faceArea_pos v hv (σ 2)) (faceArea_pos v hv (σ 3))
    (faceArea_pos w hw (τ 1)) (faceArea_pos w hw (τ 2)) (faceArea_pos w hw (τ 3))
    hd₁ hd₂ hlong (by rw [hp, hsmall, hV]) hsum
  have hEv := scaled_heatEdge v hv σ
  have hEw := scaled_heatEdge w hw τ
  rw [pairHeat_of_orthogonal C.within_first, pairHeat_of_cross hv c02,
    pairHeat_of_cross hv c03, pairHeat_of_cross hv c12, pairHeat_of_cross hv c13,
    pairHeat_of_orthogonal C.within_second] at hEv
  have l₁ : ⟪steps w (τ 0), steps w (τ 1)⟫ = -(faceArea w (τ 1)) ^ 2 := D.long_small 0
  have l₂ : ⟪steps w (τ 0), steps w (τ 2)⟫ = -(faceArea w (τ 2)) ^ 2 := D.long_small 1
  have l₃ : ⟪steps w (τ 0), steps w (τ 3)⟫ = -(faceArea w (τ 3)) ^ 2 := D.long_small 2
  have o₁ : ⟪steps w (τ 1), steps w (τ 2)⟫ = 0 := D.small_orthogonal 0 1 (by decide)
  have o₂ : ⟪steps w (τ 1), steps w (τ 3)⟫ = 0 := D.small_orthogonal 0 2 (by decide)
  have o₃ : ⟪steps w (τ 2), steps w (τ 3)⟫ = 0 := D.small_orthogonal 1 2 (by decide)
  rw [pairHeat_of_long hw l₁, pairHeat_of_long hw l₂, pairHeat_of_long hw l₃,
    pairHeat_of_orthogonal o₁, pairHeat_of_orthogonal o₂, pairHeat_of_orthogonal o₃] at hEw
  have hpos : 0 < 3 / 2 * volume v := mul_pos (by norm_num) (volume_pos v hv)
  apply (mul_lt_mul_iff_right₀ hpos).mp
  rw [hEv, hV, hEw]
  linarith

end HearingTetrahedra.HeatPairs
