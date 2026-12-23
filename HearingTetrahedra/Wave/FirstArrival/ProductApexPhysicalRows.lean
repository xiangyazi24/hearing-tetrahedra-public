import HearingTetrahedra.Wave.FirstArrival.ProductCapPhysicalRows

/-! # The product vertex row at clock two -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint
open HearingTetrahedra.ActiveRow Geometry
open HearingTetrahedra.AreaNormals (len opening)
open Matrix Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

private theorem apex_edgeSkew_one {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d)
    (hac : dihedral v a c = π/2) (hbc : dihedral v b c = π/2) :
    edgeSkew (baryNormal v a) (baryNormal v b) (baryNormal v c) (baryNormal v d) = 1 := by
  let N := baryNormal v
  let U := N a ⨯₃ N b
  let V := N c ⨯₃ N d
  have hN : ∀ i, 0 < len (N i) := by
    intro i
    rw [len_baryNormal_norm v hv]
    exact norm_pos_iff.mpr (FirstActive.grad_ne_zero hv i)
  have hU : 0 < len U := by
    dsimp only [U]
    rw [cross_open _ _ (hN _) (hN _), opening_baryNormal_eq_dihedral v hv f.ab]
    exact mul_pos (mul_pos (hN _) (hN _)) (sin_dihedral_pos v hv a b f.ab)
  have hV : 0 < len V := by
    dsimp only [V]
    rw [cross_open _ _ (hN _) (hN _), opening_baryNormal_eq_dihedral v hv f.cd]
    exact mul_pos (mul_pos (hN _) (hN _)) (sin_dihedral_pos v hv c d f.cd)
  have hUV : U ⬝ᵥ V = 0 := by
    dsimp only [U,V,N]
    rw [cross_dot_cross, baryNormal_dot v hv a c, baryNormal_dot v hv b c,
      inner_grad_eq_zero_of_right hv hac, inner_grad_eq_zero_of_right hv hbc, zero_mul, mul_zero, sub_zero]
  have hc : cos (opening U V) = 0 := by
    have hw := dot_cos U V hU hV
    rw [hUV] at hw
    have hp : len U * len V ≠ 0 := (mul_pos hU hV).ne'
    have hh : (len U*len V)*cos (opening U V) = 0 := by linarith only [hw]
    exact (mul_eq_zero.mp hh).resolve_left hp
  have ho : opening U V = π/2 := by
    apply strictAntiOn_cos.injOn
    · exact ⟨arccos_nonneg _,arccos_le_pi _⟩
    · exact ⟨by positivity,by linarith [pi_pos]⟩
    · rw [hc,cos_pi_div_two]
  change len (U ⨯₃ V) / (len U * len V) = 1
  rw [cross_open U V hU hV, ho, sin_pi_div_two, mul_one, div_self (mul_pos hU hV).ne']

/-- The vertex row exists for an active planar pair at the product
clock. The smaller active normal is given by sorting the physical areas. -/
theorem physicalRow_of_sorted_product_apex {v : Face → Point} (G : ProductGeometry v)
    (clock : firstActive v = 2)
    (act : ActiveEdge v G.j.succ G.k.succ)
    (hsort : faceArea v G.j.succ ≤ faceArea v G.k.succ)
    {X Y Z : Point}
    (m : MarkedTriangle v G.j.succ G.k.succ G.i.succ 0 X Y Z)
    (hp : trianglePerimeter (X,Y,Z) = 2) :
    ∃ r : Rigidity.PhysicalRow v G.independent 2 (by norm_num),
      r.row.owner = .apex ∧ r.contact = Rigidity.contactSet (X,Y,Z) := by
  let hv := G.independent
  let hL : (0:ℝ) < 2 := by norm_num
  let ρ := Four.permutation m.four
  let w := Rigidity.periodVertices v 2 hL
  have hw := Rigidity.affineIndependent_periodVertices hv 2 hL
  have hwv : w = v := by
    funext i
    change (2/2:ℝ) • v i = v i
    norm_num
  have hrate : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = 2 := by
    change 2 * sin (dihedral v G.i.succ 0) * pairWidth v G.j.succ G.k.succ = 2
    rw [dihedral_comm v G.i.succ 0,product_sin_zero_axial G,pairWidth_planar G]
    field_simp [(norm_pos_iff.mpr (product_planar_ne_zero G)).ne']
  have hactw : ActiveEdge w (ρ 0) (ρ 1) := hwv.symm ▸ act
  let s := markedLineParam w ρ
  let t := oppositeLineParam w ρ
  have hr := closedMark_radial w hw ρ m.four
  have hm := closedMark_measured hv hL ρ m.four hrate
  have ha := active_opening_guard w hw hactw
  let k := keyOfMark w hw ρ s t hr hm ha
  have hpr : ⟪grad w (ρ 0), grad w (ρ 2) + grad w (ρ 3)⟫ < 0 := by
    rw [hwv]
    change ⟪altitudeNormals v G.j,altitudeNormals v G.i + grad v 0⟫ < 0
    rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal], ← sub_eq_add_neg]
    rw [inner_sub_right,← real_inner_comm (altitudeNormals v G.j) (altitudeNormals v G.i),
      product_inner_i_j G, zero_sub, real_inner_comm, product_projection_j G]
    linarith only [product_two_mul_X_le_norm_sq_j G,G.planar_inner_neg]
  obtain ⟨hhalf,hchart,_⟩ := frozenAngle_atLocalChart hv hL ρ m.four hpr act hsort hrate k rfl rfl
  have hQ : k.Q < 1 := by
    change len (baryNormal w (ρ 2)+baryNormal w (ρ 3)) < 1
    rw [period_mirror_rate hv hL ρ m.four hrate,opening_baryNormal_eq_dihedral w hw (show ρ 2 ≠ ρ 3 from m.four.cd),hwv]
    exact sin_lt_one_of_not_right (dihedral_mem_Ioo v hv _ _ m.four.cd)
      (product_nonright_base_axial G).symm.2
  have hj : dihedral w (ρ 0) (ρ 2) = π/2 := by
    rw [hwv]
    change dihedral v G.j.succ G.i.succ = π/2
    rw [dihedral_comm]
    exact product_right_axial_other G G.j (Or.inl rfl)
  have hk : dihedral w (ρ 1) (ρ 2) = π/2 := by
    rw [hwv]
    change dihedral v G.k.succ G.i.succ = π/2
    rw [dihedral_comm]
    exact product_right_axial_other G G.k (Or.inr rfl)
  have hsk : k.skew = 1 := apex_edgeSkew_one hw m.four hj hk
  have hβ : k.angle = dihedral v G.j.succ G.k.succ := by
    change opening (baryNormal w (ρ 0)) (baryNormal w (ρ 1)) = _
    rw [opening_baryNormal_eq_dihedral w hw (show ρ 0 ≠ ρ 1 from m.four.ab),hwv]; rfl
  have hlo : π/3 < k.angle := by
    rw [hβ]
    rcases product_beta_active_or_eq_third G with hh | hh
    · exact hh.1
    · exfalso
      exact act.2 ⟨3,by norm_num,by simpa using hh⟩
  have hhi : k.angle < π/2 := by
    rw [hβ]
    have hz := (product_cos_beta_bounds G).1
    have hu := (dihedral_mem_Ioo v hv _ _ m.four.ab).2
    by_contra h
    have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2) hu.le
      (le_of_not_gt h)
    rw [cos_pi_div_two] at hc
    exact (not_le_of_gt hz) hc
  have hcontact : X = Rigidity.mirrorFoot v ρ s := by
    have hx := mark_of_chart_perimeter hv m (hp.trans hrate.symm)
    change X = Rigidity.mirrorFoot v ρ (markedLineParam w ρ)
    rw [hwv]
    exact hx
  have hfeasible := feasible_of_faces m.four X Y Z act m.insideX m.insideY m.insideZ
    m.xa m.xb m.yc m.zd
  have hmin (q : Triple) (hq : FeasibleTriangle v q) :
      trianglePerimeter (X,Y,Z) ≤ trianglePerimeter q := by
    have hh := firstActive_le_of_feasibleTriangle hv hq _ le_rfl
    rw [clock] at hh
    rw [hp]
    exact WithTop.coe_le_coe.mp hh
  let r := PhysicalRowConstruction.ofContact (hv := hv) (hL := hL) ρ s t hr hm ha .apex hsort (X,Y,Z)
    hfeasible hmin hp hcontact k rfl (key_law_of_radial_chord hv hL ρ s t hr hm ha)
    hhalf hchart ⟨hQ,hsk,hlo,hhi⟩ (by intro h; cases h)
  exact ⟨r,rfl,rfl⟩

/-- Sorting the active areas does not change the vertex carrier. -/
theorem physicalRow_of_product_apex {v : Face → Point} (G : ProductGeometry v)
    (clock : firstActive v = 2)
    (act : ActiveEdge v G.j.succ G.k.succ)
    {X Y Z : Point}
    (m : MarkedTriangle v G.j.succ G.k.succ G.i.succ 0 X Y Z)
    (hp : trianglePerimeter (X,Y,Z) = 2) :
    ∃ r : Rigidity.PhysicalRow v G.independent 2 (by norm_num),
      r.row.owner = .apex ∧ r.contact = Rigidity.contactSet (X,Y,Z) := by
  by_cases hs : faceArea v G.j.succ ≤ faceArea v G.k.succ
  · exact physicalRow_of_sorted_product_apex G clock act hs m hp
  · have hact : ActiveEdge v G.k.succ G.j.succ := ⟨act.1.symm, fun e =>
      act.2 (by rw [dihedral_comm v G.j.succ G.k.succ]; exact e)⟩
    exact physicalRow_of_sorted_product_apex G.swapPlanar clock hact
      (le_of_lt (lt_of_not_ge hs)) (MarkedTriangle.swapMark m) hp

end HearingTetrahedra.Wave.FirstArrival
