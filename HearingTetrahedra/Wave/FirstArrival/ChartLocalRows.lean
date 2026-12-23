import HearingTetrahedra.Wave.FirstArrival.OrdinaryCensus
import HearingTetrahedra.Wave.FirstArrival.NonzeroPairNormalization
import HearingTetrahedra.Wave.FirstArrival.NonzeroPairCharts

/-! # Physical rows from a single chart's normal projections

The running angle of an open-mirror chart need not be acute.  The strict
clearance and nonobtuseness test belongs only to the orthogonal retrace.
-/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow
open HearingTetrahedra.AreaNormals (len opening)
open Real Matrix WithLp InnerProductGeometry
open scoped RealInnerProductSpace Pointwise

namespace HearingTetrahedra.Wave.FirstArrival
open ProductEndpoint

/-- The four signs for open opposite feet, in this label order only. -/
def LocalProjections (v : Face → Point) (f : Face × Face × Face × Face) : Prop :=
  let M := grad v f.2.2.1 + grad v f.2.2.2
  0 < ⟪grad v f.2.2.1,M⟫ ∧ 0 < ⟪grad v f.2.2.2,M⟫ ∧
    ⟪grad v f.1,M⟫ < 0 ∧ ⟪grad v f.2.1,M⟫ < 0

/-- The two active normals are shorter than the mirror resultant, and the
active opening is nonobtuse; required only at an ordinary right retrace. -/
def RetraceClearance (v : Face → Point) (f : Face × Face × Face × Face) : Prop :=
  let M := grad v f.2.2.1 + grad v f.2.2.2
  ⟪grad v f.1,grad v f.2.1⟫ ≤ 0 ∧ ‖grad v f.1‖ < ‖M‖ ∧ ‖grad v f.2.1‖ < ‖M‖

private theorem scaleProjections {v : Face → Point} (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0 < s) {f} (h : LocalProjections v f) : LocalProjections (s • v) f := by
  have h' := inv_pos.mpr hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  dsimp only [LocalProjections]
  simp only [grad_smul v hv hs,← smul_add,real_inner_smul_left,real_inner_smul_right]
  exact ⟨mul_pos h' (mul_pos h' h₁),mul_pos h' (mul_pos h' h₂),
    mul_neg_of_pos_of_neg h' (mul_neg_of_pos_of_neg h' h₃),
    mul_neg_of_pos_of_neg h' (mul_neg_of_pos_of_neg h' h₄)⟩

private theorem sortedLocalChart {v : Face → Point} {L : ℝ} {S : Set Point}
    (c : WinningOrdinaryChart v L S)
    (p : LocalProjections v c.faces)
    (g : c.kind = .orthogonalRetrace → RetraceClearance v c.faces) :
    ∃ c' : WinningOrdinaryChart v L S, faceArea v c'.faces.1 ≤ faceArea v c'.faces.2.1 ∧
      LocalProjections v c'.faces ∧ (c'.kind = .orthogonalRetrace → RetraceClearance v c'.faces) := by
  by_cases h : faceArea v c.faces.1 ≤ faceArea v c.faces.2.1
  · exact ⟨c,h,p,g⟩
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
    refine ⟨c', le_of_lt (lt_of_not_ge h), ⟨p.1,p.2.1,p.2.2.2,p.2.2.1⟩,?_⟩
    intro hr
    obtain ⟨hdot,ha,hb⟩ := g hr
    exact ⟨(real_inner_comm _ _).le.trans hdot,hb,ha⟩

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

/-- Only the selected active projection is needed for the sorted half angle.
The final implication requires additional physical data at an ordinary retrace. -/
theorem frozenAngle_atLocalChart {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face)
    (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (hprojA : ⟪grad (Rigidity.periodVertices v L hL) (ρ 0),grad (Rigidity.periodVertices v L hL) (ρ 2) + grad (Rigidity.periodVertices v L hL) (ρ 3)⟫ < 0)
    (_hActive : ActiveEdge v (ρ 0) (ρ 1))
    (hsort : faceArea v (ρ 0) ≤ faceArea v (ρ 1))
    (_hrate : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3)=L)
    (k : Key)
    (hQ : k.Q = len (baryNormal (Rigidity.periodVertices v L hL) (ρ 2) +
      baryNormal (Rigidity.periodVertices v L hL) (ρ 3)))
    (hβ : k.angle = opening (baryNormal (Rigidity.periodVertices v L hL) (ρ 0))
      (baryNormal (Rigidity.periodVertices v L hL) (ρ 1))) :
    let φ := Rigidity.areaFrozenAngle v L hL ρ k
    φ ≤ k.angle/2 ∧ |φ| < π/2 ∧
      (0 ≤ cos k.angle → ‖grad (Rigidity.periodVertices v L hL) (ρ 1)‖ < k.Q → π/3 < k.angle ∧ k.angle < π/2 ∧ k.den (tan φ) ≠ 0) := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  let A := len (baryNormal w (ρ 0))
  let B := len (baryNormal w (ρ 1))
  let c := cos k.angle
  let Q := k.Q
  let u := (A-B*c)/Q
  have hAB : A ≤ B := by
    rw [show A = _ from len_bary w hw (ρ 0), show B = _ from len_bary w hw (ρ 1)]
    apply div_le_div_of_nonneg_right _ (by positivity [volume_pos w hw])
    change faceArea (CumulativeOrders.dilate (2/L) v) (ρ 0) ≤
      faceArea (CumulativeOrders.dilate (2/L) v) (ρ 1)
    rw [faceArea_dilate,faceArea_dilate]
    exact mul_le_mul_of_nonneg_left hsort (sq_nonneg _)
  have ha : 0 < A := by unfold A; rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
  have hb : 0 < B := by unfold B; rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
  have qpos : 0 < Q := k.Qpos
  have hφ : Rigidity.areaFrozenAngle v L hL ρ k = arcsin u := by
    unfold Rigidity.areaFrozenAngle u A B c Q
    change arcsin ((faceArea w (ρ 0) - faceArea w (ρ 1) * cos k.angle) / ((3*volume w)*k.Q)) =
      arcsin ((len (baryNormal w (ρ 0)) - len (baryNormal w (ρ 1)) * cos k.angle)/k.Q)
    rw [len_bary w hw,len_bary w hw]
    congr 1
    have hv' := (volume_pos w hw).ne'
    field_simp [hv',k.Qpos.ne']
  have hcos : A*B*c = -⟪grad w (ρ 0),grad w (ρ 1)⟫ := by
    unfold A B c
    rw [hβ,dot_cos _ _ ha hb,baryNormal_dot w hw]
  have hc1 : c < 1 := by
    unfold c
    simpa using cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ (0:ℝ) by norm_num) k.angleLt.le k.anglePos
  have hqp : Q = ‖grad w (ρ 0)+grad w (ρ 1)‖ := by
    change k.Q = _
    rw [hQ,len_toLp_norm,baryNormal_eq_outwardGradient w hw,baryNormal_eq_outwardGradient w hw,
      toLp_add,outwardGradient,outwardGradient,toLp_ofLp,toLp_ofLp,← neg_add,norm_neg,
      NonzeroPairChart.active_resultant_eq (w := w) hf,norm_neg]
  have hAi : A = ‖grad w (ρ 0)‖ := len_baryNormal_norm w hw _
  have hBi : B = ‖grad w (ρ 1)‖ := len_baryNormal_norm w hw _
  have hqdef : Q^2=A^2+B^2-2*A*B*c := by
    rw [hqp,norm_add_sq_real,← hAi,← hBi]
    linear_combination 2*hcos
  have hproj : 0 < A-B*c := by
    have he : grad w (ρ 0)+grad w (ρ 1) = -(grad w (ρ 2)+grad w (ρ 3)) :=
      NonzeroPairChart.active_resultant_eq (w := w) hf
    have hg := hprojA
    have hh : 0 < ⟪grad w (ρ 0),grad w (ρ 0)+grad w (ρ 1)⟫ := by
      rw [he,inner_neg_right]
      exact neg_pos.mpr hg
    rw [inner_add_right,real_inner_self_eq_norm_sq,← hAi] at hh
    have hp : 0 < A*(A-B*c) := by nlinarith only [hcos,hh]
    exact pos_of_mul_pos_right hp ha.le
  have hu : 0 < u := div_pos hproj qpos
  have hcn : -1 ≤ c := Real.neg_one_le_cos _
  have hpoly : 0 ≤ (1+c)*(B-A)*(A+(1-2*c)*B) := by
    apply mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hAB))
    nlinarith only [hproj,mul_pos (sub_pos.mpr hc1) hb]
  have hbound : u^2 ≤ (1-c)/2 := by
    dsimp only [u]
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos qpos),hqdef]
    nlinarith only [hpoly]
  obtain ⟨hf1,hf2⟩ := frozenAngle_half_chart k.anglePos k.angleLt hu hbound
  dsimp only
  rw [hφ]
  refine ⟨hf1,hf2,?_⟩
  intro hc0 hBsmall
  have hQB : B < Q := by rw [hBi]; exact hBsmall
  obtain ⟨hcos12,hcu⟩ := retrace_frozen_ratio_gt_cos ha hb hAB hc0 hc1 hQB hqdef
  have hβ1 : π/3 < k.angle := by
    by_contra h
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi k.anglePos.le (by linarith [pi_pos])
      (le_of_not_gt h)
    rw [Real.cos_pi_div_three] at hh
    exact (not_le_of_gt hcos12) hh
  have hβ2 : k.angle < π/2 := by
    have hnonimage : k.angle ≠ π/2 := by
      intro h
      apply k.active 2
      rw [h]
      field_simp [Real.pi_ne_zero]
      norm_num
    by_contra h
    have hgt : π/2 < k.angle := lt_of_le_of_ne (le_of_not_gt h) hnonimage.symm
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) k.angleLt.le hgt
    rw [Real.cos_pi_div_two] at hh
    exact (not_lt_of_ge hc0) hh
  have hu1 : u ≤ 1 := by
    have hhh : (1-c)/2 ≤ 1 := by linarith
    nlinarith [hbound.trans hhh]
  have hl : π/2-k.angle < arcsin u := by
    by_contra h
    have hb0 : -(π/2) ≤ arcsin u := neg_pi_div_two_le_arcsin _
    have hh := sin_le_sin_of_le_of_le_pi_div_two hb0 (by linarith [k.anglePos])
      (le_of_not_gt h)
    rw [sin_arcsin (by linarith) hu1,sin_pi_div_two_sub] at hh
    exact (not_le_of_gt hcu) hh
  exact ⟨hβ1,hβ2,ordinaryHA_denom_ne k hβ1 hβ2 hl hf1⟩

/-- Construct a physical row using just the selected chart and its own
projections, with no global restrictions on other normal pairings. -/
theorem physicalRow_of_localChart {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (hclock : firstActive v = (L : WithTop ℝ))
    {S : Set Point} (c : WinningOrdinaryChart v L S)
    (hlocal : LocalProjections v c.faces)
    (hretrace : c.kind = .orthogonalRetrace → RetraceClearance v c.faces) :
    ∃ r : Rigidity.PhysicalRow v hv L hL, r.contact = S := by
  obtain ⟨c,hsort,hlocal,hretrace⟩ := sortedLocalChart c hlocal hretrace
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
  have hloc : LocalProjections w c.faces := scaleProjections hv hp hlocal
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hloc
  let f : Inverse.OpenOppositeFeet w ρ := canonicalFeet hw ρ hf g₁ g₂ g₃ g₄
  have hr := radial_of_normalizedFeet w hw ρ f
  have hC : 0 < len (baryNormal w (ρ 2)) := by rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
  have hD : 0 < len (baryNormal w (ρ 3)) := by rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
  have hm := measured_of_mirror_rate _ _ _ hC hD (foot_level w hw ρ f.s f.t)
    hr (period_mirror_rate hv hL ρ hf hrate)
  have ha := active_opening_guard w hw hwact
  let k := keyOfMark w hw ρ f.s f.t hr hm ha
  have hQ := period_mirror_rate hv hL ρ hf hrate
  obtain ⟨hφ,hchart,hguard⟩ := frozenAngle_atLocalChart hv hL ρ hf g₃ hactive hsort hrate k rfl rfl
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
      obtain ⟨hneg,_,hsm⟩ := hretrace hkind
      have hn : ⟪grad w (ρ 0),grad w (ρ 1)⟫ ≤ 0 := by
        change ⟪grad ((2/L) • v) _,grad ((2/L) • v) _⟫ ≤ 0
        rw [grad_smul v hv hp,grad_smul v hv hp,real_inner_smul_left,real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) hneg)
      have hcos : 0 ≤ cos k.angle := by
        change 0 ≤ cos (opening (baryNormal w (ρ 0)) (baryNormal w (ρ 1)))
        have hA : 0 < len (baryNormal w (ρ 0)) := by rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
        have hB : 0 < len (baryNormal w (ρ 1)) := by rw [len_bary w hw]; exact div_pos (faceArea_pos w hw _) (by positivity [volume_pos w hw])
        apply nonneg_of_mul_nonneg_right _ (mul_pos hA hB)
        rw [dot_cos _ _ hA hB,baryNormal_dot w hw]
        exact neg_nonneg.mpr hn
      have hsmall : ‖grad w (ρ 1)‖ < k.Q := by
        change ‖grad w (ρ 1)‖ < len (baryNormal w (ρ 2) + baryNormal w (ρ 3))
        rw [len_toLp_norm,baryNormal_eq_outwardGradient w hw,baryNormal_eq_outwardGradient w hw,
            toLp_add,outwardGradient,outwardGradient,toLp_ofLp,toLp_ofLp,← neg_add,norm_neg]
        change ‖grad ((2/L) • v) _‖ < ‖grad ((2/L) • v) _ + grad ((2/L) • v) _‖
        simp only [grad_smul v hv hp,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
        exact mul_lt_mul_of_pos_left hsm (inv_pos.mpr hp)
      exact ⟨ht,hguard hcos hsmall⟩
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

end HearingTetrahedra.Wave.FirstArrival
