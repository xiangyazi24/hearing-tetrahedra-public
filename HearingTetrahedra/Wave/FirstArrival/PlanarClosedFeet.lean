import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge
import HearingTetrahedra.Wave.FirstArrival.OrdinaryFeet
import HearingTetrahedra.FirstActive.PlanarHinges
import Mathlib.Tactic

/-! # The auxiliary closed foot and the planar frozen angle

The auxiliary foot in a planar chart can be a vertex. No strict interval
hypothesis is used for its radial identity, measured chord, or determinant.
The orientation is auxiliary minus marked, as in `AreaNormals.footDisplacement`.
-/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.ActiveRow Real Matrix WithLp
open HearingTetrahedra.AreaNormals (len opening)
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- Parameter of the physical mark on the line through vertices two and three. -/
def markedLineParam (v : Face → Point) (ρ : Equiv.Perm Face) : ℝ :=
  ⟪grad v (ρ 3), grad v (ρ 2) + grad v (ρ 3)⟫ / ‖grad v (ρ 2) + grad v (ρ 3)‖^2

/-- Parameter of the perpendicular projection on the other supporting line;
the endpoints are allowed and the parameter is not clipped to an interval. -/
def oppositeLineParam (v : Face → Point) (ρ : Equiv.Perm Face) : ℝ :=
  bary v (ρ 1) (markedFoot v (ρ 0) (ρ 1) (ρ 2) (ρ 3) -
    (‖grad v (ρ 2) + grad v (ρ 3)‖^2)⁻¹ • (grad v (ρ 2) + grad v (ρ 3)))

/-- The signed displacement between the two computed feet is radial even
when the auxiliary parameter is an endpoint. -/
theorem closedMark_radial (w : Face → Point) (hw : AffineIndependent ℝ w)
    (ρ : Equiv.Perm Face) (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3)) :
    ∃ μ : ℝ, AreaNormals.footDisplacement w ρ (markedLineParam w ρ) (oppositeLineParam w ρ) =
      μ • (baryNormal w (ρ 2) + baryNormal w (ρ 3)) := by
  let X := markedFoot w (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  let M := grad w (ρ 2) + grad w (ρ 3)
  let P := X - (‖M‖^2)⁻¹ • M
  have ho : Rigidity.activeFoot w ρ (oppositeLineParam w ρ) = P :=
    (markedFoot.opposite_line_form hw hf).symm
  have hs : Rigidity.mirrorFoot w ρ (markedLineParam w ρ) = X := rfl
  refine ⟨(‖M‖^2)⁻¹, ?_⟩
  change ofLp (Rigidity.activeFoot w ρ (oppositeLineParam w ρ) -
    Rigidity.mirrorFoot w ρ (markedLineParam w ρ)) = _
  rw [ho, hs, baryNormal_eq_outwardGradient w hw, baryNormal_eq_outwardGradient w hw]
  have hdiff : P - X = -((‖M‖^2)⁻¹ • M) := by dsimp only [P]; abel
  rw [hdiff]
  simp only [M, outwardGradient, ofLp_neg, ofLp_smul, ofLp_add, ← neg_add, smul_neg]

/-- The length of the developed chord is the first active length of the normalized tetrahedron, also when the auxiliary foot is a vertex. -/
theorem closedMark_measured {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face) (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (hclock : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = L) :
    let w := Rigidity.periodVertices v L hL
    len (mirrorChord (unitVec (baryNormal w (ρ 2))) (unitVec (baryNormal w (ρ 3)))
      (AreaNormals.footDisplacement w ρ (markedLineParam w ρ) (oppositeLineParam w ρ))) = 2 := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  apply measured_of_mirror_rate
  · rw [len_baryNormal_norm w hw]; exact norm_pos_iff.mpr (FirstActive.grad_ne_zero hw _)
  · rw [len_baryNormal_norm w hw]; exact norm_pos_iff.mpr (FirstActive.grad_ne_zero hw _)
  · exact foot_level w hw ρ _ _
  · exact closedMark_radial w hw ρ hf
  · exact period_mirror_rate hv hL ρ hf hclock

/-- The determinant law needs no open-foot certificate once the radial and
measured chord have been proved. -/
theorem key_law_of_radial_chord {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face) (s t : ℝ)
    (hr : let w := Rigidity.periodVertices v L hL
          ∃ μ : ℝ, AreaNormals.footDisplacement w ρ s t =
            μ • (baryNormal w (ρ 2) + baryNormal w (ρ 3)))
    (hm : let w := Rigidity.periodVertices v L hL
          len (mirrorChord (unitVec (baryNormal w (ρ 2))) (unitVec (baryNormal w (ρ 3)))
            (AreaNormals.footDisplacement w ρ s t)) = 2)
    (ha : let w := Rigidity.periodVertices v L hL
          ∀ z : ℤ, π / opening (baryNormal w (ρ 0)) (baryNormal w (ρ 1)) ≠ (z : ℝ)) :
    let w := Rigidity.periodVertices v L hL
    let k := keyOfMark w (Rigidity.affineIndependent_periodVertices hv L hL) ρ s t hr hm ha
    k.skew * sin k.angle = (2/L)*Rigidity.normalizedKeyScale v := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  have hk := (tetrahedron_key w hw ρ s t hr hm).2
  rw [normalProduct_eq_normalizedAreaProduct w hw ρ] at hk
  change _ = Rigidity.normalizedKeyScale w at hk
  exact hk.trans (Rigidity.normalizedKeyScale_dilate (div_pos (by norm_num) hL) v)

private theorem right_grad_zero {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b : Face} (h : dihedral v a b = π / 2) : ⟪grad v a, grad v b⟫ = 0 := by
  have hh := cos_dihedral_grad hv a b
  rw [h, cos_pi_div_two] at hh
  have hn := mul_ne_zero (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv a)).ne'
    (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv b)).ne'
  have hz := (div_eq_iff hn).mp hh.symm
  simpa using hz

/-- On the shared planar face the smaller-area numerator of the frozen angle
vanishes exactly. -/
theorem planar_sorted_area_identity {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (hf : Four a b c d)
    (hc : dihedral v a c = π/2) (hd : dihedral v a d = π/2) :
    faceArea v a = faceArea v b * cos (dihedral v a b) ∧ faceArea v a ≤ faceArea v b := by
  have hsum := grad_sum v
  rw [sum_four_eq hf] at hsum
  have hs := congrArg (fun z : Point => ⟪grad v a,z⟫) hsum
  simp only [inner_add_right, inner_zero_right, right_grad_zero hv hc, right_grad_zero hv hd,
    add_zero, real_inner_self_eq_norm_sq] at hs
  have hA : 0 < ‖grad v a‖ := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv a)
  have hB : 0 < ‖grad v b‖ := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv b)
  have hn : ‖grad v a‖ = ‖grad v b‖ * cos (dihedral v a b) := by
    rw [cos_dihedral_grad hv, show -⟪grad v a,grad v b⟫ = ‖grad v a‖^2 by linarith only [hs]]
    field_simp [hA.ne',hB.ne']
  have hnorm (i : Face) : ‖grad v i‖ = faceArea v i / (3 * volume v) :=
    (len_baryNormal_norm v hv i).symm.trans (len_bary v hv i)
  have hvpos : 0 < 3 * volume v := mul_pos (by norm_num) (volume_pos v hv)
  rw [hnorm a, hnorm b] at hn
  have he : faceArea v a = faceArea v b * cos (dihedral v a b) := by
    calc faceArea v a = (3 * volume v) * (faceArea v a / (3 * volume v)) := by
           field_simp [(volume_pos v hv).ne']
         _ = (3 * volume v) * ((faceArea v b / (3 * volume v)) * cos (dihedral v a b)) :=
           congrArg (fun t : ℝ => (3 * volume v) * t) hn
         _ = faceArea v b * cos (dihedral v a b) := by field_simp [(volume_pos v hv).ne']
  refine ⟨he, ?_⟩
  have hbpos : 0 ≤ faceArea v b := by
    by_contra hb
    have hnneg := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hvpos.le
    rw [← hnorm b] at hnneg
    exact (not_lt_of_ge hnneg) hB
  calc faceArea v a = faceArea v b * cos (dihedral v a b) := he
       _ ≤ faceArea v b * 1 := mul_le_mul_of_nonneg_left (cos_le_one _) hbpos
       _ = faceArea v b := mul_one _

/-- At the normalized planar physical mark, the frozen angle computed from
the area formula is zero, with no denominator, branch, or pole assumption. -/
theorem planar_frozen_from_contact {v : Face → Point} {ρ : Equiv.Perm Face}
    {x y z : Point} (cfg : PlanarHingeConfig v (ρ 0) (ρ 1) (ρ 2) (ρ 3) x y z)
    {L : ℝ} (hL : 0 < L) (K : Key) (hangle : K.angle = dihedral v (ρ 0) (ρ 1)) :
    faceArea v (ρ 0) ≤ faceArea v (ρ 1) ∧ Rigidity.areaFrozenAngle v L hL ρ K = 0 := by
  have C := cfg.planar_hinge_certificate
  have h₀ := planar_sorted_area_identity cfg.hv cfg.four C.right_ac C.right_ad
  refine ⟨h₀.2, ?_⟩
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices cfg.hv L hL
  have hscale (i j : Face) : dihedral w i j = dihedral v i j :=
    dihedral_smul v cfg.hv (div_pos (by norm_num : (0 : ℝ) < 2) hL) i j
  have h₁ := planar_sorted_area_identity hw cfg.four
    ((hscale _ _).trans C.right_ac) ((hscale _ _).trans C.right_ad)
  have hz : faceArea w (ρ 0) - faceArea w (ρ 1) * cos K.angle = 0 := by
    rw [hangle, ← hscale (ρ 0) (ρ 1), ← h₁.1, sub_self]
  change arcsin ((faceArea w (ρ 0) - faceArea w (ρ 1) * cos K.angle) / _) = 0
  rw [hz, zero_div, arcsin_zero]

end HearingTetrahedra.Wave.FirstArrival
