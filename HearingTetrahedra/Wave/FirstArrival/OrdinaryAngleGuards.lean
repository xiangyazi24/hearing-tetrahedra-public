import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge

/-! # The measured, sorted ordinary chart produces a physical row -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow.Geometry HearingTetrahedra.ActiveRow
open HearingTetrahedra.AreaNormals (len opening)
open HearingTetrahedra.ContactTypes (SparseRightAngles)
open Matrix WithLp Real InnerProductGeometry
open scoped BigOperators RealInnerProductSpace Pointwise

namespace HearingTetrahedra.Wave.FirstArrival

/-- Every ordered list of the four different face labels is a permutation. -/
def Four.permutation {a b c d : Face} (h : Four a b c d) :
    Equiv.Perm Face := by
  let f : Face → Face := ![a,b,c,d]
  have hi : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp_all [f,h.ab,h.ac,h.ad,h.bc,h.bd,h.cd,Ne.symm h.ab,Ne.symm h.ac,Ne.symm h.ad,
        Ne.symm h.bc,Ne.symm h.bd,Ne.symm h.cd]
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

/-- A negative pairing stays negative in common-period units. -/
theorem normalizedDot_lt {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) {i j : Face} (h : ⟪grad v i, grad v j⟫ < 0) :
    ⟪grad (Rigidity.periodVertices v L hL) i,grad (Rigidity.periodVertices v L hL) j⟫ < 0 := by
  have hs : 0 < 2/L := div_pos (by norm_num) hL
  change ⟪grad ((2/L) • v) i,grad ((2/L) • v) j⟫ < 0
  rw [grad_smul v hv hs,grad_smul v hv hs,real_inner_smul_left,real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) (mul_neg_of_pos_of_neg (inv_pos.mpr hs) h)

/-- Transport sparse pairings to the common period units. -/
theorem period_sparse {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (hs : SparseRightAngles (grad v)) :
    SparseRightAngles (grad (Rigidity.periodVertices v L hL)) := by
  obtain ⟨mate,hm⟩ := hs
  have hp : 0 < 2/L := div_pos (by norm_num) hL
  refine ⟨mate,fun i j hij => ?_⟩
  change ⟪grad ((2/L) • v) i,grad ((2/L) • v) j⟫ ≤ 0 ∧ _
  rw [grad_smul v hv hp,grad_smul v hv hp,real_inner_smul_left,real_inner_smul_right]
  have h := hm i j hij
  have hz : 0 < (2/L)⁻¹ := inv_pos.mpr hp
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hz.le (mul_nonpos_of_nonneg_of_nonpos hz.le h.1),
    fun e => h.2 (by
      change ⟪grad ((2/L) • v) i,grad ((2/L) • v) j⟫ = 0 at e
      rw [grad_smul v hv hp,grad_smul v hv hp,real_inner_smul_left,real_inner_smul_right] at e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hz.ne')).resolve_left hz.ne')⟩

/-- The common-period normal of any face has norm less than one
when the clock has strict altitude clearance. -/
theorem period_grad_lt_one {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (hclear : L < 2*minAltitude v) (i : Face) :
    ‖grad (Rigidity.periodVertices v L hL) i‖ < 1 := by
  have hs : 0 < 2/L := div_pos (by norm_num) hL
  have hi : minAltitude v ≤ altitude v i := Finset.inf'_le _ (Finset.mem_univ _)
  have h : L < 2 * (‖grad v i‖)⁻¹ := hclear.trans_le (mul_le_mul_of_nonneg_left hi (by norm_num))
  have hp : 0 < ‖grad v i‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro e
    rw [← e, _root_.inv_zero, mul_zero] at h
    exact (not_lt_of_ge hL.le) h
  have hx : L*‖grad v i‖ < 2 := (lt_div_iff₀ hp).mp (by simpa [div_eq_mul_inv] using h)
  change ‖grad ((2/L) • v) i‖ < 1
  rw [grad_smul v hv hs,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
    inv_div]
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa using hx)

/-- The pair's smaller frozen angle in the normalized chart, both for
the acute pair and for an ordinary retrace. -/
theorem ordinary_frozen_guards {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (hclear : L < 2*minAltitude v) (ρ : Equiv.Perm Face)
    (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (hSparse : SparseRightAngles (grad v))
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
      (k.Q = 1 → π/3 < k.angle ∧ k.angle < π/2 ∧ k.den (tan φ) ≠ 0) := by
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
  have hs := period_sparse hv hL hSparse
  have hdots : ⟪grad w (ρ 0),grad w (ρ 1)⟫ ≤ 0 := by
    obtain ⟨mate,hm⟩ := hs
    exact (hm _ _ hf.ab).1
  have hc0 : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
    rw [hcos]
    exact neg_nonneg.mpr hdots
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
    have hg := (ordinary_cross_projections hf hs).2.2.1
    have hh : 0 < ⟪grad w (ρ 0),grad w (ρ 0)+grad w (ρ 1)⟫ := by
      rw [he,inner_neg_right]
      exact neg_pos.mpr hg
    rw [inner_add_right,real_inner_self_eq_norm_sq,← hAi] at hh
    have hp : 0 < A*(A-B*c) := by nlinarith only [hcos,hh]
    exact pos_of_mul_pos_right hp ha.le
  have hu : 0 < u := div_pos hproj qpos
  have hbound := frozen_ratio_sq_le_half ha hb hAB hc0 hc1 qpos hqdef hproj
  obtain ⟨hf1,hf2⟩ := frozenAngle_half_chart k.anglePos k.angleLt hu hbound
  dsimp only
  rw [hφ]
  refine ⟨hf1,hf2,?_⟩
  intro h1
  have hQB : B < Q := by
    change B < k.Q
    rw [h1,hBi]
    exact period_grad_lt_one hv hL hclear _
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

end HearingTetrahedra.Wave.FirstArrival
