import HearingTetrahedra.Wave.FirstArrival.ChartLocalRows

/-! # Physical first-arrival census on the partition comparison domain

The edge attaining the first clock is determined before constructing its row.
The clock on the hinge is distinct from its off-hinge limiting competitor.
-/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.ContactTypes
open InnerProductGeometry
open scoped RealInnerProductSpace Pointwise

namespace HearingTetrahedra.Wave.FirstArrival
open ProductEndpoint

private abbrev GoodHull (w : Face → Point) (L : ℝ) (S : Set Point) : Prop :=
  ∃ c : WinningOrdinaryChart w L S, LocalProjections w c.faces ∧
    (c.kind = .orthogonalRetrace → RetraceClearance w c.faces)

private abbrev Fits (w : Face → Point) (L : ℝ) (S : Set Point) (a b c d : Face) : Prop :=
  ∃ X Y Z, MarkedTriangle w a b c d X Y Z ∧ Rigidity.contactSet (X,Y,Z)=S ∧
    trianglePerimeter (X,Y,Z)=L

private theorem reorientFits {w : Face → Point} {L} {S} {a b c d i j : Face}
    (f : Four a b i j) {x y z : Point} (m : MarkedTriangle w a b c d x y z)
    (hs : Rigidity.contactSet (x,y,z)=S) (hp : trianglePerimeter (x,y,z)=L) : Fits w L S a b i j := by
  rcases Four.complement_eq_or_swap m.four f with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · subst h₁ h₂; exact ⟨x,y,z,m,hs,hp⟩
  · subst h₁ h₂
    exact ⟨x,z,y,MarkedTriangle.swapMirrors m,(Rigidity.SameContactCycle.flip (x,y,z)).contactSet_eq.symm.trans hs,
      (trianglePerimeter_mirror_swap (x,y,z)).trans hp⟩

private theorem fitsRealizes {w : Face → Point} {L S a b c d}
    (e : ActiveEdge w a b) (m : Fits w L S a b c d) : chartRealizes w a b c d L := by
  obtain ⟨x,y,z,hm,_,hp⟩ := m
  exact ⟨e,x,y,z,hm,hp⟩

private theorem opened {w : Face → Point} {L S a b c d}
    (G : MirrorSigns w a b c d (markedFoot w a b c d)) (m : Fits w L S a b c d)
    (hm : ∀ t, FeasibleTriangle w t → L ≤ trianglePerimeter t) : GoodHull w L S := by
  let X := markedFoot w a b c d
  obtain ⟨x,y,z,old,hs,hp⟩ := m
  have f := G.contacts_open
  have nm : MarkedTriangle w a b c d X G.Y G.Z :=
    ⟨G.four,G.inside_X,f.1,f.2.1,G.xa,G.xb,mem_faces.mpr G.bary_c_Y,mem_faces.mpr G.bary_d_Z⟩
  have hper : trianglePerimeter (X,G.Y,G.Z)=markedChartLength w a b c d := by
    rw [G.feasible_and_perimeter.2,NonzeroPairChart.dist_markedFoot_oppositeFoot G.independent G.four,
      markedChartLength,pairWidth,NonzeroPairChart.active_resultant_eq (w:=w) G.four,norm_neg]
  have hl : markedChartLength w a b c d = L :=
    le_antisymm ((markedTriangle_perimeter_lower_bound G.independent old).trans hp.le)
      (by rw [← hper]; exact hm _ G.feasible_and_perimeter.1)
  have pl := hper.trans hl
  have hS := (contactSet_eq_of_marked_least G.independent G.active nm old pl hp hm).trans hs
  refine ⟨⟨(a,b,c,d),.openMirrors,(X,G.Y,G.Z),nm,G.active,hS,hl,pl,rfl,G.mirror_inner⟩,
    ⟨G.projection_c,G.projection_d,?_,?_⟩,by intro h; cases h⟩
  · rw [inner_add_right]
    rcases G.a_strict with h|h
    · exact add_neg_of_neg_of_nonpos h G.a_d
    · exact add_neg_of_nonpos_of_neg G.a_c h
  · rw [inner_add_right]
    rcases G.b_strict with h|h
    · exact add_neg_of_neg_of_nonpos h G.b_d
    · exact add_neg_of_nonpos_of_neg G.b_c h

private theorem hingeRate {w : Face → Point} (C : NonzeroPairChart w) (hh : C.H = C.u * C.v) :
    markedChartLength w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) = 2*C.dHinge := by
  rw [markedChartLength,C.dihedral_bd_hinge hh,Real.sin_pi_div_two,mul_one]
  have he := C.hinge_perimeter
  unfold trianglePerimeter at he
  dsimp only at he
  rw [dist_self,add_zero,dist_comm (oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot) C.hingeFoot,
    C.hinge_distance] at he
  rw [pairWidth,NonzeroPairChart.active_resultant_eq (w:=w) C.four_ac,norm_neg]
  linarith only [he]

private theorem retraced {w : Face → Point} (C : NonzeroPairChart w)
    (hh : C.H = C.u * C.v) {S}
    (m : Fits w (2*C.dHinge) S (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3))
    (hm : ∀ t, FeasibleTriangle w t → 2*C.dHinge ≤ trianglePerimeter t) :
    GoodHull w (2*C.dHinge) S := by
  let P := oppositeFoot w (C.σ 0) (C.σ 2) C.hingeFoot
  have act := C.active_ac_hinge hh
  have nm : MarkedTriangle w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) C.hingeFoot P P :=
    ⟨C.four_ac,(C.hinge_feasible act).1,C.hinge_opposite_inside,C.hinge_opposite_inside,
      markedFoot.mem_a C.independent C.four_ac,markedFoot.mem_b C.independent C.four_ac,
      mem_faces.mpr C.hinge_opposite_bary_b,mem_faces.mpr C.hinge_opposite_bary_d⟩
  obtain ⟨x,y,z,old,hS,hp⟩ := m
  have hHull := (contactSet_eq_of_marked_least C.independent act nm old C.hinge_perimeter hp hm).trans hS
  have hdot : ⟪grad w (C.σ 1), grad w (C.σ 3)⟫ = 0 := by
    simp [C.dot_bd,hh,NonzeroPairChart.u,NonzeroPairChart.v]
  have hrate := hingeRate C hh
  refine ⟨⟨(C.σ 0,C.σ 2,C.σ 1,C.σ 3),.orthogonalRetrace,(C.hingeFoot,P,P),nm,act,hHull,hrate,C.hinge_perimeter,rfl,hdot⟩,
    ⟨C.projection_b,C.projection_d,?_,?_⟩,?_⟩
  · rw [NonzeroPairChart.active_resultant_eq (w:=w) C.four_bd,inner_neg_right]
    exact neg_neg_of_pos C.projection_a
  · rw [NonzeroPairChart.active_resultant_eq (w:=w) C.four_bd,inner_neg_right]
    exact neg_neg_of_pos C.projection_c
  · intro _
    refine ⟨C.dot_ac_neg.le,?_,?_⟩
    · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [C.norm_a,C.resultant_bd]; exact C.hinge_x_lt_U hh
    · apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [C.norm_c,C.resultant_bd]; exact C.hinge_y_lt_U hh

private theorem reversedActive {w : Face → Point} {a b : Face} (ha : ActiveEdge w a b) :
    ActiveEdge w b a := ⟨ha.1.symm,fun h => ha.2 (by rw [dihedral_comm w a b]; exact h)⟩

private theorem pairSelected {w : Face → Point} (C : NonzeroPairChart w)
    {L : ℝ} {S} (hclock : firstActive w=(L : WithTop ℝ)) (hS : Rigidity.MinimizingContactSet w L S) :
    GoodHull w L S := by
  obtain ⟨a,b,c,d,x,y,z,ha,old,hs,hp,hm⟩ := minimizingContactSet_iff_marked.mp hS
  let A := C.σ 0; let B := C.σ 1; let K := C.σ 2; let D := C.σ 3
  have cover {P : Prop}
      (bd : ActiveEdge w B D → Fits w L S B D A K → P)
      (ac : ActiveEdge w A K → Fits w L S A K B D → P)
      (ad : ActiveEdge w A D → Fits w L S A D B K → P)
      (bc : ActiveEdge w B K → Fits w L S B K A D → P) : P := by
    rcases C.nonright_cross_pairs (ActiveEdge.nonRightFacePair ha) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bd ha (reorientFits C.four_bd old hs hp)
    · exact bd (reversedActive ha) (reorientFits C.four_bd (MarkedTriangle.swapMark old) hs hp)
    · exact ac ha (reorientFits C.four_ac old hs hp)
    · exact ac (reversedActive ha) (reorientFits C.four_ac (MarkedTriangle.swapMark old) hs hp)
    · exact ad ha (reorientFits C.four_ad old hs hp)
    · exact ad (reversedActive ha) (reorientFits C.four_ad (MarkedTriangle.swapMark old) hs hp)
    · exact bc ha (reorientFits C.four_bc old hs hp)
    · exact bc (reversedActive ha) (reorientFits C.four_bc (MarkedTriangle.swapMark old) hs hp)
  by_cases hh : C.H=C.u*C.v
  · obtain ⟨clock,_,noBD,noAD,noBC⟩ := C.hinge_realizing_charts hh
    have e : L=2*C.dHinge := WithTop.coe_injective (hclock.symm.trans clock)
    subst e
    exact cover (fun act m => (noBD (fitsRealizes act m)).elim) (fun _ m => retraced C hh m hm)
      (fun act m => (noAD (fitsRealizes act m)).elim) (fun act m => (noBC (fitsRealizes act m)).elim)
  · obtain ⟨clock,_,acIff,noAD,noBC⟩ := C.off_hinge_realizing_charts hh
    have e : L=2*C.dOff := WithTop.coe_injective (hclock.symm.trans clock)
    subst e
    exact cover (fun act m => opened (C.offMirrorSigns act) m hm)
      (fun act m => opened (C.boundaryMirrorSigns (acIff.mp (fitsRealizes act m))) m hm)
      (fun act m => (noAD (fitsRealizes act m)).elim) (fun act m => (noBC (fitsRealizes act m)).elim)

private theorem scaleGoodHull {v : Face → Point} (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0<s) {L S} (seed : GoodHull v L S) :
    GoodHull (s • v) (s*L) ((fun x : Point => s • x) '' S) := by
  obtain ⟨c,hp,hr⟩ := seed
  have hi := inv_pos.mpr hs
  have ps {i j : Face} : ⟪grad (s • v) i,grad (s • v) j⟫ =
      s⁻¹*(s⁻¹*⟪grad v i,grad v j⟫) := by
    rw [grad_smul v hv hs,grad_smul v hv hs,real_inner_smul_left,real_inner_smul_right]
  have mark : MarkedTriangle (s • v) c.faces.1 c.faces.2.1 c.faces.2.2.1 c.faces.2.2.2
      (s • c.cycle.1) (s • c.cycle.2.1) (s • c.cycle.2.2) :=
    ⟨c.marked.four,(inside_smul v hv hs _).mpr c.marked.insideX,
      (inside_smul v hv hs _).mpr c.marked.insideY,(inside_smul v hv hs _).mpr c.marked.insideZ,
      (faces_smul v hv hs _ _).mpr c.marked.xa,(faces_smul v hv hs _ _).mpr c.marked.xb,
      (faces_smul v hv hs _ _).mpr c.marked.yc,(faces_smul v hv hs _ _).mpr c.marked.zd⟩
  let d : WinningOrdinaryChart (s • v) (s*L) ((fun x : Point => s • x) '' S) := {
    faces := c.faces, kind := c.kind, cycle := s • c.cycle
    marked := mark
    active := by simpa only [ActiveEdge,dihedral_smul v hv hs] using c.active
    contact := (Rigidity.contactSet_smul s c.cycle).trans (congrArg _ c.contact)
    reflected := by
      have h : markedChartLength (s • v) c.faces.1 c.faces.2.1 c.faces.2.2.1 c.faces.2.2.2 =
          s * markedChartLength v c.faces.1 c.faces.2.1 c.faces.2.2.1 c.faces.2.2.2 := by
        rw [markedChartLength,markedChartLength,pairWidth_smul v hv hs,dihedral_smul v hv hs]
        ring
      exact h.trans (congrArg (s * ·) c.reflected)
    length_eq := by rw [trianglePerimeter_smul c.cycle hs,c.length_eq]
    commonFoot := by
      change s • c.cycle.1 = _
      rw [c.commonFoot,markedFoot_smul v hv hs]
    mirrorKind := by
      have hm := c.mirrorKind
      cases he : c.kind <;> rw [he] at hm <;> dsimp only <;> rw [ps]
      · exact mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg hi hm)
      · simp only [hm,mul_zero] }
  refine ⟨d,?_,?_⟩
  · change LocalProjections (s • v) c.faces
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
    dsimp only [LocalProjections]
    simp only [grad_smul v hv hs,← smul_add,real_inner_smul_left,real_inner_smul_right]
    exact ⟨mul_pos hi (mul_pos hi h₁),mul_pos hi (mul_pos hi h₂),
      mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg hi h₃),
      mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg hi h₄)⟩
  · intro hkind
    obtain ⟨h₁,h₂,h₃⟩ := hr hkind
    change RetraceClearance (s • v) c.faces
    dsimp only [RetraceClearance]
    rw [ps]
    simp only [grad_smul v hv hs,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos hi]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hi.le (mul_nonpos_of_nonneg_of_nonpos hi.le h₁),
      mul_lt_mul_of_pos_left h₂ hi,mul_lt_mul_of_pos_left h₃ hi⟩

/-- On the partition comparison domain every globally least hull has a
physical row. Normalization is only used to decide which marks win;
before building a row its chart is returned to the original vertices. -/
theorem completeNonzeroPairCensus {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : Pair v false) (hc : Rigidity.NonzeroPairComparisonDomain v) {L : ℝ}
    (hL : 0<L) (clock : firstActive v=(L : WithTop ℝ)) :
    ∃ n, 0<n ∧ n≤6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  apply enumerateOrdinaryHullRows hv hL clock
  intro S hS
  obtain ⟨s,hs,⟨C⟩⟩ := NonzeroPairTransport.nonzeroPairChartTransport v hv h hc
  have finiteClock : firstActive (s • v) = ((s*L : ℝ) : WithTop ℝ) := by
    have nonempty : {q | FeasibleTriangle v q}.Nonempty := by
      obtain ⟨q,_,hq,_,_⟩ := hS
      exact ⟨q,hq⟩
    rw [firstActive_smul v hv hs nonempty,clock]
    rfl
  have sc := pairSelected C finiteClock (Rigidity.minimizingContactSet_smul hv hs hS)
  have ret := scaleGoodHull C.independent (inv_pos.mpr hs) sc
  rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul,Set.image_image] at ret
  have raw : GoodHull v L S := by
    simpa [Function.comp_def,smul_smul,hs.ne'] using ret
  obtain ⟨d,hp,hr⟩ := raw
  exact physicalRow_of_localChart hv hL clock d hp hr

end HearingTetrahedra.Wave.FirstArrival
