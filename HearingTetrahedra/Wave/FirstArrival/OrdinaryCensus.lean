import HearingTetrahedra.Wave.FirstArrival.OrdinaryAngleGuards
import HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport
import HearingTetrahedra.Wave.FirstArrival.TwoInsertionCharts
import HearingTetrahedra.Wave.FirstArrival.DiameterGap

/-! # Complete geometric first-arrival rows on strict ties and the two-touch triangle -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow
open HearingTetrahedra.AreaNormals (len opening)
open Real Matrix WithLp
open scoped RealInnerProductSpace Pointwise

namespace HearingTetrahedra.Wave.FirstArrival

open ProductEndpoint

private theorem sortedChart {v : Face → Point} {L : ℝ} {S : Set Point}
    (c : WinningOrdinaryChart v L S) :
    ∃ c' : WinningOrdinaryChart v L S, faceArea v c'.faces.1 ≤ faceArea v c'.faces.2.1 := by
  by_cases h : faceArea v c.faces.1 ≤ faceArea v c.faces.2.1
  · exact ⟨c,h⟩
  · have ha : ActiveEdge v c.faces.2.1 c.faces.1 := by
      refine ⟨c.active.1.symm,fun x => c.active.2 ?_⟩
      rwa [dihedral_comm v c.faces.1 c.faces.2.1]
    let c' : WinningOrdinaryChart v L S := {
      faces := (c.faces.2.1,c.faces.1,c.faces.2.2.1,c.faces.2.2.2)
      kind := c.kind, cycle := c.cycle,
      marked := MarkedTriangle.swapMark c.marked,
      active := ha, contact := c.contact,
      reflected := by simpa [markedChartLength,pairWidth,add_comm (grad v c.faces.2.1)] using c.reflected
      length_eq := c.length_eq
      commonFoot := c.commonFoot
      mirrorKind := c.mirrorKind }
    exact ⟨c', le_of_lt (lt_of_not_ge h)⟩

private theorem markedNewContact {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face)
    (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (hc : 0 < ⟪grad (Rigidity.periodVertices v L hL) (ρ 2),
               grad (Rigidity.periodVertices v L hL) (ρ 2) + grad (Rigidity.periodVertices v L hL) (ρ 3)⟫)
    (hd : 0 < ⟪grad (Rigidity.periodVertices v L hL) (ρ 3),
               grad (Rigidity.periodVertices v L hL) (ρ 2) + grad (Rigidity.periodVertices v L hL) (ρ 3)⟫)
    (ha : ⟪grad (Rigidity.periodVertices v L hL) (ρ 0),
               grad (Rigidity.periodVertices v L hL) (ρ 2) + grad (Rigidity.periodVertices v L hL) (ρ 3)⟫ < 0)
    (hb : ⟪grad (Rigidity.periodVertices v L hL) (ρ 1),
               grad (Rigidity.periodVertices v L hL) (ρ 2) + grad (Rigidity.periodVertices v L hL) (ρ 3)⟫ < 0) :
    let _w := Rigidity.periodVertices v L hL
    let hw := Rigidity.affineIndependent_periodVertices hv L hL
    let f := canonicalFeet hw ρ hf hc hd ha hb
    Rigidity.mirrorFoot v ρ f.s = markedFoot v (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  dsimp only
  change Rigidity.mirrorFoot v ρ (bary (Rigidity.periodVertices v L hL) (ρ 3)
    (markedFoot (Rigidity.periodVertices v L hL) (ρ 0) (ρ 1) (ρ 2) (ρ 3))) = _
  have hp : 0 < 2/L := div_pos (by norm_num) hL
  change Rigidity.mirrorFoot v ρ (bary ((2/L) • v) (ρ 3)
    (markedFoot ((2/L) • v) (ρ 0) (ρ 1) (ρ 2) (ρ 3))) = _
  rw [markedFoot_smul v hv hp, marked_bary_smul v hv hp,
    markedFoot.bary_d hv hf]
  rfl

/-- Every realized least ordinary hull has a physical row. Geometry chooses
the owner before the analytic row is formed. -/
theorem physicalRow_of_sparseHull {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : NonDiametral v) (hs : SparseRightAngles (grad v))
    {L : ℝ} (hL : 0 < L) (hclock : firstActive v = (L : WithTop ℝ))
    {S : Set Point} (hS : Rigidity.MinimizingContactSet v L S) :
    ∃ r : Rigidity.PhysicalRow v hv L hL, r.contact = S := by
  obtain ⟨c⟩ := winningOrdinaryChart_of_hull hv hs hS
  obtain ⟨c, hsort⟩ := sortedChart c
  let ρ := Four.permutation c.marked.four
  have hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3) := c.marked.four
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  have hrate : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = L := c.reflected
  have hactive : ActiveEdge v (ρ 0) (ρ 1) := c.active
  have hp : 0 < 2/L := div_pos (by norm_num) hL
  have hwact : ActiveEdge w (ρ 0) (ρ 1) := by
    refine ⟨hf.ab, ?_⟩
    change ¬ ImageAngle (dihedral ((2/L) • v) (ρ 0) (ρ 1))
    rw [dihedral_smul v hv hp]
    exact hactive.2
  obtain ⟨g₁,g₂,g₃,g₄⟩ := ordinary_cross_projections hf (period_sparse hv hL hs)
  let f : Inverse.OpenOppositeFeet w ρ := canonicalFeet hw ρ hf g₁ g₂ g₃ g₄
  have hr := radial_of_normalizedFeet w hw ρ f
  have hC : 0 < len (baryNormal w (ρ 2)) := by rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
  have hD : 0 < len (baryNormal w (ρ 3)) := by rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
  have hm := measured_of_mirror_rate _ _ _ hC hD (foot_level w hw ρ f.s f.t)
    hr (period_mirror_rate hv hL ρ hf hrate)
  have ha := active_opening_guard w hw hwact
  let k := keyOfMark w hw ρ f.s f.t hr hm ha
  have hQ := period_mirror_rate hv hL ρ hf hrate
  have hclear := firstClock_strict_altitude hv hn hs hclock
  obtain ⟨hφ,hchart,hguard⟩ := ordinary_frozen_guards hv hL hclear ρ hf hs hactive hsort hrate k rfl rfl
  have hshape : match c.kind with
      | .openMirrors => k.Q < 1
      | .orthogonalRetrace => k.Q = 1 ∧ π/3 < k.angle ∧ k.angle < π/2 ∧
          k.den (tan (Rigidity.areaFrozenAngle v L hL ρ k)) ≠ 0 := by
    have hq : k.Q = sin (dihedral v (ρ 2) (ρ 3)) := by
      change len (baryNormal w (ρ 2)+baryNormal w (ρ 3)) = _
      rw [hQ, opening_baryNormal_eq_dihedral w hw hf.cd]
      change sin (dihedral ((2/L) • v) (ρ 2) (ρ 3)) = _
      rw [dihedral_smul v hv hp]
    cases hkind : c.kind with
    | orthogonalRetrace =>
      have hd := c.mirrorKind
      rw [hkind] at hd
      have hright : sin (dihedral v (ρ 2) (ρ 3)) = 1 := by
        change sin (dihedral v c.faces.2.2.1 c.faces.2.2.2) = 1
        rw [NonzeroPairChart.dihedral_eq_right_of_inner_zero hv hd, sin_pi_div_two]
      have ht : k.Q = 1 := by rw [hq,hright]
      exact ⟨ht,hguard ht⟩
    | openMirrors =>
      have hd := c.mirrorKind
      rw [hkind] at hd
      have hd' := normalizedDot_lt hv hL hd
      have ht : 0 < cos (opening (baryNormal w (ρ 2)) (baryNormal w (ρ 3))) := by
        apply pos_of_mul_pos_left _ (mul_pos hC hD).le
        rw [mul_comm, dot_cos _ _ hC hD,baryNormal_dot w hw]
        exact neg_pos.mpr hd'
      have he : cos (opening (baryNormal w (ρ 2)) (baryNormal w (ρ 3))) =
          cos (dihedral v (ρ 2) (ρ 3)) := by
        rw [opening_baryNormal_eq_dihedral w hw hf.cd]
        change cos (dihedral ((2/L) • v) (ρ 2) (ρ 3)) = _
        rw [dihedral_smul v hv hp]
      rw [he] at ht
      have hj := dihedral_mem_Ioo v hv _ _ hf.cd
      have hβ : dihedral v (ρ 2) (ρ 3) < π/2 := by
        by_contra h
        have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hj.2.le (le_of_not_gt h)
        rw [Real.cos_pi_div_two] at hh
        exact (not_le_of_gt ht) hh
      rw [hq, ← sin_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hj.1,pi_pos]) le_rfl hβ
  have hfirst : c.cycle.1 = Rigidity.mirrorFoot v ρ f.s :=
    c.commonFoot.trans (markedNewContact hv hL ρ hf g₁ g₂ g₃ g₄).symm
  have hfeas := feasible_of_faces c.marked.four c.cycle.1 c.cycle.2.1 c.cycle.2.2
    c.active c.marked.insideX c.marked.insideY c.marked.insideZ
      c.marked.xa c.marked.xb c.marked.yc c.marked.zd
  have hmin (q : Triple) (hq : FeasibleTriangle v q) :
      trianglePerimeter c.cycle ≤ trianglePerimeter q := by
    have hh := firstActive_le_of_feasibleTriangle hv hq _ (le_refl (trianglePerimeter q))
    rw [hclock] at hh
    rw [c.length_eq]
    exact WithTop.coe_le_coe.mp hh
  let r := ordinaryRowOfChord hv hL ρ f hm ha c.kind c.cycle hfeas hmin
    c.length_eq hfirst hsort ⟨hφ,hchart⟩ hshape
  exact ⟨r,c.contact⟩

/-- Sparse-right physical geometry and a finite first clock yield an exhaustive
ordinary physical census with between one and six occurrences. -/
theorem completeOrdinaryCensus {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : NonDiametral v) (hs : SparseRightAngles (grad v))
    {L : ℝ} (hL : 0 < L) (hclock : firstActive v = (L : WithTop ℝ)) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows :=
  enumerateOrdinaryHullRows hv hL hclock (fun _ h => physicalRow_of_sparseHull hv hn hs hL hclock h)

/-- A tetrahedron of type `interior 1` or `interior 2` has a complete list of rows at its positive first active length. -/
theorem completeStrictTieCensus {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i : Fin 3} (hi : i = 1 ∨ i = 2) (hs : (SupportLabel.interior i).Holds v)
    {L : ℝ} (hL : 0 < L) (hclock : firstActive v = (L : WithTop ℝ)) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows :=
by
  have hn := HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv i hs
  have ha : AllGradientPairsNegative v := by
    rcases hi with rfl | rfl
    · exact allGradientPairsNegative_of_strict hv (m := 2) (by decide) hs
    · exact allGradientPairsNegative_of_strict hv (m := 3) (by decide) hs
  exact completeOrdinaryCensus hv hn (sparse_of_all_acute ha) hL hclock

/-- A tetrahedron of type `triangle true` has a complete list of rows at its positive first active length. A retraced perpendicular may be one of them. -/
theorem completeTwoInsertionCensus {v : Face → Point} (hv : AffineIndependent ℝ v)
    (ht : Triangle v true) {L : ℝ} (hL : 0 < L)
    (hclock : firstActive v = (L : WithTop ℝ)) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows :=
  completeOrdinaryCensus hv (HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv ht)
    (triangle_sparse_gradient hv ht) hL hclock

end HearingTetrahedra.Wave.FirstArrival
