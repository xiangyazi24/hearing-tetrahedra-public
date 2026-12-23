import HearingTetrahedra.Wave.FirstArrival.MixedCensus

/-! # Physical rows for the product cap at its own reflected clock -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint
open HearingTetrahedra.ActiveRow Geometry
open HearingTetrahedra.AreaNormals (len opening)
open Matrix Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

private theorem planar_edgeSkew_one {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d)
    (hac : dihedral v a c = π/2) (had : dihedral v a d = π/2) :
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
    rw [cross_dot_cross, baryNormal_dot v hv a c, baryNormal_dot v hv a d,
      inner_grad_eq_zero_of_right hv hac, inner_grad_eq_zero_of_right hv had, zero_mul, zero_mul, sub_zero]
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

private theorem frozen_zero_of_angle_zero {v : Face → Point} {L : ℝ}
    (hL : 0 < L) (ρ : Equiv.Perm Face) (k : Key)
    (hz : Rigidity.areaFrozenAngle v L hL ρ k = 0)
    (hc : |Rigidity.areaFrozenAngle v L hL ρ k| < π/2) :
    (Rigidity.areaFrozen v L hL ρ k hc).isZeroAngle := by
  have hden : k.den (tan (Rigidity.areaFrozenAngle v L hL ρ k)) ≠ 0 := by
    rw [hz, tan_zero]
    intro h
    have hcos : cos (π*k.nu) = 1 := by
      have h' : 1-cos (π*k.nu) = 0 := by simpa [Key.den] using h
      exact (sub_eq_zero.mp h').symm
    obtain ⟨n, hn⟩ := (sin_eq_zero_iff).mp ((sin_eq_zero_iff_cos_eq).mpr (Or.inl hcos))
    have he : k.nu = (n : ℝ) := by
      apply mul_left_cancel₀ pi_ne_zero
      linarith only [hn]
    exact k.active n he
  have h0 : k.den 0 ≠ 0 := by rwa [hz, tan_zero] at hden
  simp [Rigidity.areaFrozen,Rigidity.frozenOfAngle,Frozen.isZeroAngle,hz,h0,tan_zero]

/-- Equality in the supporting-line lower bound recovers the common foot from a marked
triangle; no minimal-ray hypothesis is used. -/
theorem mark_of_chart_perimeter {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {X Y Z : Point}
    (m : MarkedTriangle v a b c d X Y Z)
    (hp : trianglePerimeter (X,Y,Z) = markedChartLength v a b c d) :
    X = markedFoot v a b c d := by
  let F := oppositeFoot v a b X
  obtain ⟨_,hF,hX⟩ := markedTriangle_common_perpendicular hv m
    (sin_dihedral_pos v hv c d m.four.cd) hp
  have hxline := point_eq_two_vertices_line hv m.four m.xa m.xb
  have hfline : F = v a + axial (v b-v a) (X-v a) • (v b-v a) := rfl
  have he : ⟪X-F,v d-v c⟫ = 0 := by
    have h := hX (v d-v c) (by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact grad_inner_vertex_sub hv m.four.ad m.four.ac
      · rw [Finset.mem_singleton] at hl
        subst l
        exact grad_inner_vertex_sub hv m.four.bd m.four.bc)
    change ⟪v d-v c,F-X⟫ = 0 at h
    rw [show F-X = -(X-F) by abel, inner_neg_right, neg_eq_zero, real_inner_comm] at h
    exact h
  let M := markedFoot v a b c d
  have hmline : M = v c + (⟪grad v d,grad v c+grad v d⟫/‖grad v c+grad v d‖^2) • (v d-v c) := rfl
  have hpline := markedFoot.opposite_line_form hv m.four
  exact (common_foot_unique hv m.four hxline hfline hmline hpline ⟨he,hF⟩
    ⟨markedFoot.displacement_perp_mirror hv m.four,
      markedFoot.displacement_perp_active hv m.four⟩).1.symm

/-- The shared right face is put first even when the active labels were
initially specified in the opposite order. The strict cap and a cap tied at
two use the same normalized row construction. -/
def capPhysicalRow_of_ordered_mark {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face) {X Y Z : Point}
    (mark : MarkedTriangle v (ρ 0) (ρ 1) (ρ 2) (ρ 3) X Y Z)
    (act : ActiveEdge v (ρ 0) (ρ 1))
    (right₂ : dihedral v (ρ 0) (ρ 2) = π/2)
    (right₃ : dihedral v (ρ 0) (ρ 3) = π/2)
    (nonright : dihedral v (ρ 2) (ρ 3) ≠ π/2)
    (hclock : firstActive v = (L : WithTop ℝ))
    (hper : trianglePerimeter (X,Y,Z) = L)
    (hrate : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = L) :
    Rigidity.PhysicalRow v hv L hL := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  have hp : 0 < 2/L := div_pos (by norm_num) hL
  have hs (i j : Face) : dihedral w i j = dihedral v i j := dihedral_smul v hv hp i j
  have hwact : ActiveEdge w (ρ 0) (ρ 1) := by
    refine ⟨mark.four.ab, ?_⟩
    rw [hs]
    exact act.2
  have hx := mark_of_chart_perimeter hv mark (hper.trans hrate.symm)
  let s := markedLineParam w ρ
  let t := oppositeLineParam w ρ
  have hr := closedMark_radial w hw ρ mark.four
  have hm := closedMark_measured hv hL ρ mark.four hrate
  have ha := active_opening_guard w hw hwact
  let k := keyOfMark w hw ρ s t hr hm ha
  have hβ : k.angle = dihedral w (ρ 0) (ρ 1) :=
    opening_baryNormal_eq_dihedral w hw mark.four.ab
  have hsort := (planar_sorted_area_identity hv mark.four right₂ right₃).2
  have hA := (planar_sorted_area_identity hw mark.four
    ((hs _ _).trans right₂) ((hs _ _).trans right₃)).1
  have hφ : Rigidity.areaFrozenAngle v L hL ρ k = 0 := by
    change arcsin ((faceArea w (ρ 0)-faceArea w (ρ 1)*cos k.angle) / _) = 0
    rw [hβ, ← hA,sub_self,zero_div,arcsin_zero]
  have half : Rigidity.areaFrozenAngle v L hL ρ k ≤ k.angle/2 := by
    rw [hφ]
    exact div_nonneg k.anglePos.le (by norm_num)
  have chart : |Rigidity.areaFrozenAngle v L hL ρ k| < π/2 := by
    rw [hφ,abs_zero]
    positivity
  have hQ : k.Q < 1 := by
    change len (baryNormal w (ρ 2)+baryNormal w (ρ 3)) < 1
    rw [period_mirror_rate hv hL ρ mark.four hrate, opening_baryNormal_eq_dihedral w hw mark.four.cd,
      hs]
    exact sin_lt_one_of_not_right (dihedral_mem_Ioo v hv _ _ mark.four.cd) nonright
  have hsk : k.skew = 1 := planar_edgeSkew_one hw mark.four
    ((hs _ _).trans right₂) ((hs _ _).trans right₃)
  have hparam : s = markedLineParam v ρ := by
    have hw' : w = (2/L) • v := rfl
    dsimp only [s, markedLineParam]
    rw [hw', grad_smul v hv hp, grad_smul v hv hp, ← smul_add,
      real_inner_smul_left,real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    have hg : ‖grad v (ρ 2) + grad v (ρ 3)‖ ≠ 0 :=
      (inv_pos.mp (pairWidth_pos v hv (ρ 2) (ρ 3) mark.four.cd)).ne'
    field_simp [hp.ne',hg]
  have hcontact : X = Rigidity.mirrorFoot v ρ s := by
    rw [hparam]
    exact hx
  have hf := feasible_of_faces mark.four X Y Z act mark.insideX mark.insideY mark.insideZ
    mark.xa mark.xb mark.yc mark.zd
  have hmin (q : Triple) (hq : FeasibleTriangle v q) :
      trianglePerimeter (X,Y,Z) ≤ trianglePerimeter q := by
    have h := firstActive_le_of_feasibleTriangle hv hq _ le_rfl
    rw [hclock] at h
    rw [hper]
    exact WithTop.coe_le_coe.mp h
  exact PhysicalRowConstruction.ofContact ρ s t hr hm ha .capPlanar hsort
    (X,Y,Z) hf hmin hper hcontact k rfl
    (key_law_of_radial_chord hv hL ρ s t hr hm ha) half chart
    ⟨hQ,hsk,frozen_zero_of_angle_zero hL ρ k hφ chart⟩ (by intro h; cases h)

/-- A least cap triangle supplies a cap row in the canonical
area order, with the same contact hull. -/
theorem physicalRow_of_product_cap_carrier {v : Face → Point} (G : ProductGeometry v)
    {L : ℝ} (hL : 0 < L) (hcap : capScore G = L)
    (clock : firstActive v = (L : WithTop ℝ)) {S : Set Point}
    (h : CarriedByEdge v L (productCapCarrier G) S) :
    ∃ r : Rigidity.PhysicalRow v G.independent L hL, r.row.owner = .capPlanar ∧ r.contact = S := by
  obtain ⟨c,d,X,Y,Z,ha,hm,hh,hp,_⟩ := h
  change ActiveEdge v 0 G.i.succ at ha
  change MarkedTriangle v 0 G.i.succ c d X Y Z at hm
  have ff : Four 0 G.i.succ G.j.succ G.k.succ :=
    ⟨(Fin.succ_ne_zero G.i).symm,(Fin.succ_ne_zero G.j).symm,(Fin.succ_ne_zero G.k).symm,
      by simpa using G.hij,by simpa using G.hik,by simpa using G.hjk⟩
  have produce {P Q R : Point}
      (m : MarkedTriangle v 0 G.i.succ G.j.succ G.k.succ P Q R)
      (hh' : Rigidity.contactSet (P,Q,R) = S) (hf' : trianglePerimeter (P,Q,R) = L) :
      ∃ r : Rigidity.PhysicalRow v G.independent L hL, r.row.owner = .capPlanar ∧ r.contact = S := by
    have a' : ActiveEdge v G.i.succ 0 := ⟨ha.1.symm, fun e => ha.2 (by
      rw [dihedral_comm v 0 G.i.succ]; exact e)⟩
    have m' := MarkedTriangle.swapMark m
    let ρ := Four.permutation m'.four
    have hrate : markedChartLength v G.i.succ 0 G.j.succ G.k.succ = L := by
      unfold markedChartLength
      have he : pairWidth v G.i.succ 0 = pairWidth v 0 G.i.succ := by
        unfold pairWidth
        rw [add_comm]
      rw [he, pairWidth_zero_axial G]
      exact hcap
    have hn : dihedral v G.j.succ G.k.succ ≠ π/2 := by
      intro e
      have hcos := (product_cos_beta_bounds G).1
      rw [e,cos_pi_div_two] at hcos
      exact lt_irrefl _ hcos
    let r := capPhysicalRow_of_ordered_mark G.independent hL ρ m' a'
      (product_right_axial_other G G.j (Or.inl rfl))
      (product_right_axial_other G G.k (Or.inr rfl)) hn clock hf' hrate
    exact ⟨r,rfl,hh'⟩
  rcases Four.complement_eq_or_swap hm.four ff with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact produce hm hh hp
  · exact produce (MarkedTriangle.swapMirrors hm)
      ((Rigidity.SameContactCycle.flip (X,Y,Z)).contactSet_eq.symm.trans hh)
      ((trianglePerimeter_mirror_swap (X,Y,Z)).trans hp)

/-- The earlier cap has a complete first-active physical census, without requiring any endpoint
construction at clock two. -/
theorem completeStrictProductCapCensus {v : Face → Point} (G : ProductGeometry v)
    {L : ℝ} (hL : 0 < L) (hcap : capScore G = L)
    (hsmall : sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v G.independent L hL,
      Rigidity.CompleteFirstActiveCensus v G.independent L hL rows := by
  have clock := earlier_cap_clock G hsmall
  rw [hcap] at clock
  apply enumerateOrdinaryHullRows G.independent hL clock
  intro S hS
  obtain ⟨e,he⟩ := exists_edge_carrier hS
  have hce := earlier_product_cap_only_carrier G hsmall he
  subst e
  obtain ⟨r,_,hr⟩ := physicalRow_of_product_cap_carrier G hL hcap clock he
  exact ⟨r,hr⟩

end HearingTetrahedra.Wave.FirstArrival
