import HearingTetrahedra.Wave.FirstArrival.PlanarOrderedDevelopment
import HearingTetrahedra.Wave.FirstArrival.MarkedRowConstruction
import HearingTetrahedra.Wave.FirstArrival.OrdinaryCensus
import HearingTetrahedra.Wave.FirstArrival.HullCount

/-! # Ordinary planar rows with a closed auxiliary foot -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open HearingTetrahedra.ActiveRow Geometry
open HearingTetrahedra.AreaNormals (len opening)
open Matrix Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

private theorem bary_on_segment (v : Face → Point) (i : Face) (A B : Point) (t : ℝ) :
    bary v i ((1-t) • A + t • B) = (1-t)*bary v i A+t*bary v i B := by
  rw [show (1-t) • A + t • B = A+t • (B-A) by module, bary_add_smul]
  have h := bary_sub v i B A
  nlinarith only [h, congrArg (fun u : ℝ => t*u) h]

/-- The two distinct ordered contacts exclude a right complementary pair:
in a right pair both zeroes on the developed line occur at its midpoint. -/
theorem planar_complement_not_right {v : Face → Point} {a b c d : Face}
    {X Y Z : Point} (cfg : PlanarHingeConfig v a b c d X Y Z) :
    dihedral v c d ≠ π/2 := by
  intro hright
  obtain ⟨_,_,hy,hz,_⟩ := planar_two_mirror_ordered cfg.hv cfg
  let A := faceMirror v c X
  let B := faceMirror v d X
  change Y ∈ openSegment ℝ A B at hy
  change Z ∈ openSegment ℝ A B at hz
  rw [openSegment_eq_image] at hy hz
  obtain ⟨s,_,hs⟩ := hy
  obtain ⟨t,_,ht⟩ := hz
  have hCA : bary v c A = -bary v c X := bary_faceMirror_self cfg.hv c X
  have hDB : bary v d B = -bary v d X := bary_faceMirror_self cfg.hv d X
  have hCB : bary v c B = bary v c X := by
    dsimp only [B]
    rw [bary_faceMirror_eq, inner_grad_eq_zero_of_right cfg.hv hright, mul_zero, sub_zero]
  have hDA : bary v d A = bary v d X := by
    dsimp only [A]
    rw [bary_faceMirror_eq, real_inner_comm (grad v c) (grad v d), inner_grad_eq_zero_of_right cfg.hv hright,
      mul_zero, sub_zero]
  have hsy := congrArg (bary v c) hs
  change bary v c ((1-s) • A + s • B) = bary v c Y at hsy
  rw [bary_on_segment,hCA,hCB,mem_faces.mp cfg.yc] at hsy
  have htz := congrArg (bary v d) ht
  change bary v d ((1-t) • A + t • B) = bary v d Z at htz
  rw [bary_on_segment,hDA,hDB,mem_faces.mp cfg.zd] at htz
  have hsc : (2*s-1)*bary v c X = 0 := by linarith only [hsy]
  have htd : (1-2*t)*bary v d X = 0 := by linarith only [htz]
  have hs' := (mul_eq_zero.mp hsc).resolve_right cfg.xc_pos.ne'
  have ht' := (mul_eq_zero.mp htd).resolve_right cfg.xd_pos.ne'
  have hst : s = t := by linarith only [hs',ht']
  apply cfg.Y_ne_Z
  exact hs.symm.trans ((congrArg (fun r : ℝ => (1-r) • A + r • B) hst).trans ht)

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

/-- The marked ordinary planar minimizer itself supplies every field of its
physical row. The auxiliary foot may be a vertex and never enters the
open-foot inverse branch. -/
def ordinaryPlanarPhysicalRow
    {v : Face → Point} {L : ℝ} (hL : 0 < L)
    (ρ : Equiv.Perm Face) {X Y Z : Point}
    (cfg : PlanarHingeConfig v (ρ 0) (ρ 1) (ρ 2) (ρ 3) X Y Z)
    (hclock : firstActive v = (L : WithTop ℝ))
    (hper : trianglePerimeter (X,Y,Z) = L) :
    Rigidity.PhysicalRow v cfg.hv L hL := by
  let hv := cfg.hv
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  have cert := cfg.planar_hinge_certificate
  have hp : 0 < 2/L := div_pos (by norm_num) hL
  have hs (i j : Face) : dihedral w i j = dihedral v i j :=
    dihedral_smul v hv hp i j
  have hwact : ActiveEdge w (ρ 0) (ρ 1) := by
    refine ⟨cfg.four.ab, ?_⟩
    rw [hs]
    exact cfg.active.2
  have hx := (planar_mark_and_clock cfg).1
  have hL' := (planar_mark_and_clock cfg).2
  have hrate : markedChartLength v (ρ 0) (ρ 1) (ρ 2) (ρ 3) = L := hL'.symm.trans hper
  let s := markedLineParam w ρ
  let t := oppositeLineParam w ρ
  have hr := closedMark_radial w hw ρ cfg.four
  have hm := closedMark_measured hv hL ρ cfg.four hrate
  have ha := active_opening_guard w hw hwact
  let k := keyOfMark w hw ρ s t hr hm ha
  have hβ : k.angle = dihedral v (ρ 0) (ρ 1) :=
    (opening_baryNormal_eq_dihedral w hw cfg.four.ab).trans (hs _ _)
  have hsort := (planar_frozen_from_contact cfg hL k hβ).1
  have hφ := (planar_frozen_from_contact cfg hL k hβ).2
  have half : Rigidity.areaFrozenAngle v L hL ρ k ≤ k.angle/2 := by
    rw [hφ]
    exact div_nonneg k.anglePos.le (by norm_num)
  have chart : |Rigidity.areaFrozenAngle v L hL ρ k| < π/2 := by
    rw [hφ,abs_zero]
    positivity
  have hQ : k.Q < 1 := by
    change len (baryNormal w (ρ 2)+baryNormal w (ρ 3)) < 1
    rw [period_mirror_rate hv hL ρ cfg.four hrate, opening_baryNormal_eq_dihedral w hw cfg.four.cd,
      hs]
    exact sin_lt_one_of_not_right (dihedral_mem_Ioo v hv _ _ cfg.four.cd) (planar_complement_not_right cfg)
  have hsk : k.skew = 1 := planar_edgeSkew_one hw cfg.four
    ((hs _ _).trans cert.right_ac) ((hs _ _).trans cert.right_ad)
  have hparam : s = markedLineParam v ρ := by
    have hw' : w = (2/L) • v := rfl
    dsimp only [s, markedLineParam]
    rw [hw', grad_smul v hv hp, grad_smul v hv hp, ← smul_add,
      real_inner_smul_left,real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    have hg : ‖grad v (ρ 2) + grad v (ρ 3)‖ ≠ 0 := by
      exact (inv_pos.mp (pairWidth_pos v hv (ρ 2) (ρ 3) cfg.four.cd)).ne'
    field_simp [hp.ne',hg]
  have hcontact : X = Rigidity.mirrorFoot v ρ s := by
    rw [hparam]
    exact hx
  have hmin (q : Triple) (hq : FeasibleTriangle v q) : trianglePerimeter (X,Y,Z) ≤ trianglePerimeter q := by
    have h := firstActive_le_of_feasibleTriangle hv hq _ le_rfl
    rw [hclock] at h
    rw [hper]
    exact WithTop.coe_le_coe.mp h
  exact PhysicalRowConstruction.ofContact ρ s t hr hm ha .ordinaryPlanar hsort
    (X,Y,Z) cfg.feasible hmin hper hcontact k rfl
    (key_law_of_radial_chord hv hL ρ s t hr hm ha) half chart
    ⟨hQ,hsk,frozen_zero_of_angle_zero hL ρ k hφ chart⟩ (by intro h; cases h)

/-- A planar row supplies the minimizing contact hull, not just its
analytic key. -/
theorem physicalRow_of_planar_hinge
    {v : Face → Point} {a b c d : Face} {L : ℝ} (hL : 0 < L)
    {X Y Z : Point} (cfg : PlanarHingeConfig v a b c d X Y Z)
    (hclock : firstActive v = (L : WithTop ℝ))
    (hper : trianglePerimeter (X,Y,Z) = L) :
    ∃ row : Rigidity.PhysicalRow v cfg.hv L hL,
      row.row.owner = .ordinaryPlanar ∧ row.contact = Rigidity.contactSet (X,Y,Z) :=
  ⟨ordinaryPlanarPhysicalRow hL (Four.permutation cfg.four) cfg hclock hper, rfl, rfl⟩

end HearingTetrahedra.Wave.FirstArrival
