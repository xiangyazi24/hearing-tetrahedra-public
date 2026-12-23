import HearingTetrahedra.Wave.FirstArrival.WinningOrdinaryCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Matching Cartesian row normals to physical dihedral angles -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.AreaNormals (Vec len opening len_sq len_nonneg cos_opening)
open Matrix WithLp InnerProductGeometry
open scoped RealInnerProductSpace Pointwise

namespace HearingTetrahedra.Wave.FirstArrival

/-- Both outward-normal conventions are the same Cartesian vector. -/
theorem baryNormal_eq_outwardGradient (w : Face → Point)
    (hw : AffineIndependent ℝ w) (i : Face) :
    baryNormal w i = outwardGradient w i :=
  (outwardGradient_eq_outwardArea w hw i).symm

/-- Cartesian length equals the Hilbert norm of the corresponding vector. -/
theorem len_toLp_norm (x : Vec) : len x = ‖(toLp 2 x : Point)‖ := by
  have he : len x ^ 2 = ‖(toLp 2 x : Point)‖ ^ 2 := by
    rw [len_sq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, ofLp_toLp]
  exact le_antisymm ((sq_le_sq₀ (len_nonneg _) (norm_nonneg _)).mp he.le)
    ((sq_le_sq₀ (norm_nonneg _) (len_nonneg _)).mp he.ge)

/-- Dot products of the row normals are the physical barycentric dot products. -/
theorem baryNormal_dot (w : Face → Point) (hw : AffineIndependent ℝ w) (i j : Face) :
    baryNormal w i ⬝ᵥ baryNormal w j = ⟪grad w i,grad w j⟫ := by
  rw [baryNormal_eq_outwardGradient w hw, baryNormal_eq_outwardGradient w hw]
  simp only [outwardGradient, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact dotProduct_comm _ _

/-- The row-normal length equals the physical barycentric gradient norm. -/
theorem len_baryNormal_norm (w : Face → Point) (hw : AffineIndependent ℝ w) (i : Face) :
    len (baryNormal w i) = ‖grad w i‖ := by
  rw [len_toLp_norm,baryNormal_eq_outwardGradient w hw,outwardGradient,toLp_ofLp,norm_neg]

/-- The Cartesian opening equals the interior dihedral, without an
orientation restriction on the vertex labeling. -/
theorem opening_baryNormal_eq_dihedral (w : Face → Point)
    (hw : AffineIndependent ℝ w) {i j : Face} (hij : i ≠ j) :
    opening (baryNormal w i) (baryNormal w j) = dihedral w i j := by
  have ha : dihedral w i j ∈ Set.Ioo 0 Real.pi := dihedral_mem_Ioo w hw _ _ hij
  have hg : angle (grad w i) (grad w j) = angle (normal w i) (normal w j) := by
    unfold grad
    exact angle_smul_smul (inv_ne_zero (signedContent_ne_zero w hw)) _ _
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  · exact ⟨ha.1.le,ha.2.le⟩
  · rw [cos_opening, baryNormal_dot w hw, len_baryNormal_norm w hw,
      len_baryNormal_norm w hw, dihedral, Real.cos_pi_sub, ← hg, cos_angle, neg_div]

/-- The active-edge hypothesis supplies exactly the integer opening guard used
by the computed physical key. -/
theorem active_opening_guard (w : Face → Point) (hw : AffineIndependent ℝ w)
    {i j : Face} (h : ActiveEdge w i j) :
    ∀ z : ℤ, Real.pi / opening (baryNormal w i) (baryNormal w j) ≠ (z : ℝ) := by
  rw [opening_baryNormal_eq_dihedral w hw h.1]
  intro z hz
  have hγ := (dihedral_mem_Ioo w hw _ _ h.1).1
  have hzpos : 0 < z := by exact_mod_cast (hz ▸ div_pos Real.pi_pos hγ)
  have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hzpos.le
  apply h.2
  refine ⟨z.toNat,by omega,?_⟩
  rw [hcast]
  have hn : (z : ℝ) ≠ 0 := by exact_mod_cast hzpos.ne'
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact ((div_eq_iff hγ.ne').mp hz).symm

/-- After dilating the original first clock to two, the matched mirror
resultant has length equal to the sine of the mirror opening. -/
theorem period_mirror_rate {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face)
    (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (hL' : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = L) :
    let w := Rigidity.periodVertices v L hL
    len (baryNormal w (ρ 2) + baryNormal w (ρ 3)) =
      Real.sin (opening (baryNormal w (ρ 2)) (baryNormal w (ρ 3))) := by
  dsimp only
  let c : ℝ := 2/L
  have hc : 0 < c := div_pos (by norm_num) hL
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  have hes : w = c • v := rfl
  have hm : markedChartLength w (ρ 0) (ρ 1) (ρ 2) (ρ 3) = 2 := by
    unfold markedChartLength
    rw [hes, dihedral_smul v hv hc, pairWidth_smul v hv hc]
    have hg : c * markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = 2 := by
      rw [hL']
      dsimp [c]
      field_simp
    unfold markedChartLength at hg
    linear_combination hg
  have hs : ‖grad w (ρ 0)+grad w (ρ 1)‖ = Real.sin (dihedral w (ρ 2) (ρ 3)) := by
    have hp : 0 < ‖grad w (ρ 0)+grad w (ρ 1)‖ :=
      inv_pos.mp (pairWidth_pos w hw (ρ 0) (ρ 1) hf.ab)
    unfold markedChartLength pairWidth at hm
    field_simp [hp.ne'] at hm
    linarith only [hm]
  rw [len_toLp_norm, opening_baryNormal_eq_dihedral w hw hf.cd,
    baryNormal_eq_outwardGradient w hw, baryNormal_eq_outwardGradient w hw,
    toLp_add, outwardGradient, outwardGradient, toLp_ofLp,toLp_ofLp,
    ← neg_add, ← NonzeroPairChart.active_resultant_eq (w := w) hf]
  exact hs

end HearingTetrahedra.Wave.FirstArrival
