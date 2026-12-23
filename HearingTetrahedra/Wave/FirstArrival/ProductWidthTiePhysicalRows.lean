import HearingTetrahedra.Wave.FirstArrival.ProductWidthTiePole

/-! # Physical rows for both open product width ties -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint
open HearingTetrahedra.ActiveRow Geometry
open HearingTetrahedra.AreaNormals (len opening)
open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- The label selects which product endpoint is being represented. The
geometry, including the pole rather than a strict retrace guard, is
computed from the marked width triangle in that chart. To obtain
the second family use the swapped planar indices in the product frame. -/
theorem physicalRow_of_product_width_tie {v : Face → Point} (G : ProductGeometry v)
    (second : Bool) (clock : firstActive v = 2)
    (act : ActiveEdge v 0 G.j.succ)
    {X Y Z : Point}
    (m : MarkedTriangle v 0 G.j.succ G.i.succ G.k.succ X Y Z)
    (hp : trianglePerimeter (X,Y,Z) = 2) :
    ∃ r : Rigidity.PhysicalRow v G.independent 2 (by norm_num),
      r.row.owner = (if second then .tieK else .tieI) ∧ r.contact = Rigidity.contactSet (X,Y,Z) := by
  have he := planar_norm_sq_eq_of_width_triangle G G.j G.k (Or.inl rfl) (Or.inr rfl) m hp
  obtain ⟨hpos,hsmall,hcos⟩ := product_widthTie_cos G he
  let hv := G.independent
  let hL : (0:ℝ) < 2 := by norm_num
  have act' : ActiveEdge v G.j.succ 0 := ⟨act.1.symm,fun h =>
    act.2 (by rw [dihedral_comm v 0 G.j.succ]; exact h)⟩
  have m' := MarkedTriangle.swapMark m
  let ρ := Four.permutation m'.four
  let w := Rigidity.periodVertices v 2 hL
  have hw := Rigidity.affineIndependent_periodVertices hv 2 hL
  have hwv : w = v := by
    funext i
    change (2/2:ℝ) • v i = v i
    norm_num
  have haW : ActiveEdge w (ρ 0) (ρ 1) := hwv.symm ▸ act'
  let I := altitudeNormals v G.i
  let J := altitudeNormals v G.j
  let K := altitudeNormals v G.k
  have hIJ : ⟪I,J⟫ = 0 := product_inner_i_j G
  have hIK : ⟪I,K⟫ = 0 := product_inner_i_k G
  have hN : grad v 0 = -(I+J+K) := by
    change grad v 0 = -(altitudeNormals v G.i + altitudeNormals v G.j + altitudeNormals v G.k)
    rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal],
      G.base_decomposition, G.axial_normal]
    abel
  have hM : I+K = altitudeBaseNormal v-J := by
    dsimp only [I,J,K]
    rw [G.base_decomposition,G.axial_normal]
    abel
  have hnorm := norm_difference_eq_one_of_width_triangle G G.j G.k (Or.inl rfl) (Or.inr rfl) m hp
  have hM1 : ‖I+K‖ = 1 := by rw [hM]; exact hnorm
  have hI0 : 0 < ⟪I,I+K⟫ := by
    rw [inner_add_right,hIK,add_zero,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (altitudeNormal_pos hv G.i)
  have hK0 : 0 < ⟪K,I+K⟫ := by
    rw [inner_add_right,← real_inner_comm K I,hIK,zero_add,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (altitudeNormal_pos hv G.k)
  have hJM : ⟪J,I+K⟫ = ⟪J,K⟫ := by
    rw [inner_add_right,← real_inner_comm J I,hIJ,zero_add]
  have hJ0 : ⟪J,I+K⟫ < 0 := by rw [hJM]; exact G.planar_inner_neg
  have hB0 : ⟪grad v 0,I+K⟫ < 0 := by
    rw [hN,show I+J+K = (I+K)+J by abel,inner_neg_left,inner_add_left,
      real_inner_self_eq_norm_sq,hM1,hJM]
    have hR : 0 < (1-‖J‖)*(1+‖J‖) :=
      mul_pos (sub_pos.mpr hsmall) (by positivity)
    change ‖J‖^2 = 2 * (-⟪J,K⟫) at he
    nlinarith only [he,hR]
  have g₂ : 0 < ⟪grad w (ρ 2),grad w (ρ 2)+grad w (ρ 3)⟫ := by rw [hwv]; exact hI0
  have g₃ : 0 < ⟪grad w (ρ 3),grad w (ρ 2)+grad w (ρ 3)⟫ := by rw [hwv]; exact hK0
  have g₀ : ⟪grad w (ρ 0),grad w (ρ 2)+grad w (ρ 3)⟫ < 0 := by rw [hwv]; exact hJ0
  have g₁ : ⟪grad w (ρ 1),grad w (ρ 2)+grad w (ρ 3)⟫ < 0 := by rw [hwv]; exact hB0
  let f := canonicalFeet hw ρ m'.four g₂ g₃ g₀ g₁
  have hright := product_right_axial_other G G.k (Or.inr rfl)
  have hrate : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = 2 := by
    change 2*sin (dihedral v G.i.succ G.k.succ)*pairWidth v G.j.succ 0 = 2
    have hw' : pairWidth v G.j.succ 0 = pairWidth v 0 G.j.succ := by
      unfold pairWidth
      rw [add_comm]
    rw [hright,sin_pi_div_two,hw',pairWidth_zero_succ,hnorm,inv_one]
    norm_num
  have hr := radial_of_normalizedFeet w hw ρ f
  have hC : 0 < len (baryNormal w (ρ 2)) := by
    rw [len_baryNormal_norm w hw]; exact norm_pos_iff.mpr (FirstActive.grad_ne_zero hw _)
  have hD : 0 < len (baryNormal w (ρ 3)) := by
    rw [len_baryNormal_norm w hw]; exact norm_pos_iff.mpr (FirstActive.grad_ne_zero hw _)
  have hm := measured_of_mirror_rate _ _ _ hC hD (foot_level w hw ρ f.s f.t)
    hr (period_mirror_rate hv hL ρ m'.four hrate)
  have ha := active_opening_guard w hw haW
  let k := keyOfMark w hw ρ f.s f.t hr hm ha
  have hQ : k.Q = 1 := by
    change len (baryNormal w (ρ 2)+baryNormal w (ρ 3)) = 1
    rw [period_mirror_rate hv hL ρ m'.four hrate,opening_baryNormal_eq_dihedral w hw (show ρ 2 ≠ ρ 3 from m'.four.cd),hwv]
    change sin (dihedral v G.i.succ G.k.succ) = 1
    rw [hright,sin_pi_div_two]
  have hβ : k.angle = dihedral v G.j.succ 0 := by
    change opening (baryNormal w (ρ 0)) (baryNormal w (ρ 1)) = _
    rw [opening_baryNormal_eq_dihedral w hw (show ρ 0 ≠ ρ 1 from m'.four.ab),hwv]; rfl
  have hβcos : cos k.angle = ‖J‖/2 := by rw [hβ]; exact hcos
  obtain ⟨hlo,hhi,hφ',hden⟩ := widthTie_angular_pole hpos hsmall hβcos
  have hArea (i : Face) : faceArea v i / (3*volume v) = ‖grad v i‖ :=
    (len_bary v hv i).symm.trans (len_baryNormal_norm v hv i)
  have hbase : ‖grad v 0‖ = 1 := by
    rw [show grad v 0 = -altitudeBaseNormal v by simp [altitudeBaseNormal],
      norm_neg,norm_altitudeBaseNormal G.height]
  have hvpos : 0 < 3*volume v := by positivity [volume_pos v hv]
  have hsort : faceArea v (ρ 0) ≤ faceArea v (ρ 1) := by
    change faceArea v G.j.succ ≤ faceArea v 0
    apply (div_le_div_iff_of_pos_right hvpos).mp
    rw [hArea,hArea,hbase]
    exact hsmall.le
  have hφ : Rigidity.areaFrozenAngle v 2 hL ρ k = arcsin (‖J‖/2) := by
    change arcsin ((faceArea w (ρ 0)-faceArea w (ρ 1)*cos k.angle) /
      ((3*volume w)*k.Q)) = _
    rw [hwv,hQ,mul_one,sub_div]
    rw [show faceArea v (ρ 1)*cos k.angle/(3*volume v) =
      (faceArea v (ρ 1)/(3*volume v))*cos k.angle by ring, hArea,hArea]
    change arcsin (‖J‖-‖grad v 0‖*cos k.angle) = _
    rw [hbase,one_mul,hβcos]
    congr 1
    ring
  obtain ⟨hhalf,hchart,_⟩ := frozenAngle_atLocalChart hv hL ρ m'.four g₀ act' hsort hrate k rfl rfl
  have hPole : (Rigidity.areaFrozen v 2 hL ρ k hchart).isPole := by
    have hden' : k.den (tan (Rigidity.areaFrozenAngle v 2 hL ρ k)) = 0 := by rw [hφ]; exact hden
    simp [Rigidity.areaFrozen,Rigidity.frozenOfAngle,hden',Frozen.isPole]
  have hcontact : X = Rigidity.mirrorFoot v ρ f.s := by
    have hx := mark_of_chart_perimeter hv m' (hp.trans hrate.symm)
    change X = Rigidity.mirrorFoot v ρ (bary w (ρ 3) (markedFoot w (ρ 0) (ρ 1) (ρ 2) (ρ 3)))
    rw [hwv]
    refine hx.trans ?_
    exact congrArg (Rigidity.mirrorFoot v ρ) (markedFoot.bary_d hv m'.four).symm
  have hmf := feasible_of_faces m'.four X Y Z act' m'.insideX m'.insideY m'.insideZ
    m'.xa m'.xb m'.yc m'.zd
  have hmin (q : Triple) (hq : FeasibleTriangle v q) :
      trianglePerimeter (X,Y,Z) ≤ trianglePerimeter q := by
    have hh := firstActive_le_of_feasibleTriangle hv hq _ le_rfl
    rw [clock] at hh
    rw [hp]
    exact WithTop.coe_le_coe.mp hh
  let owner : Slot := if second then .tieK else .tieI
  have hshape : match owner with
      | .c3 => k.Q < 1
      | .ordinaryPlanar | .capPlanar => k.Q < 1 ∧ k.skew = 1 ∧ (Rigidity.areaFrozen v 2 hL ρ k hchart).isZeroAngle
      | .ordinaryHA => k.Q = 1 ∧ π/3 < k.angle ∧ k.angle < π/2 ∧ (Rigidity.areaFrozen v 2 hL ρ k hchart).isRegular
      | .apex => k.Q < 1 ∧ k.skew = 1 ∧ π/3 < k.angle ∧ k.angle < π/2
      | .tieI | .tieK => k.Q = 1 ∧ π/3 < k.angle ∧ k.angle < π/2 ∧ (Rigidity.areaFrozen v 2 hL ρ k hchart).isPole := by
    cases second <;> exact ⟨hQ,hlo,hhi,hPole⟩
  let r := PhysicalRowConstruction.ofContact (hv := hv) (hL := hL) ρ f.s f.t hr hm ha owner hsort
    (X,Y,Z) hmf hmin hp hcontact k rfl (computedKey_law hv hL ρ f hm ha)
    hhalf hchart hshape (fun _ => f)
  exact ⟨r,rfl,rfl⟩

end HearingTetrahedra.Wave.FirstArrival
