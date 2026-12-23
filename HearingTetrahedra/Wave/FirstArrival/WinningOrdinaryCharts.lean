import HearingTetrahedra.Wave.FirstArrival.FirstArrivalClearance
import HearingTetrahedra.Wave.FirstArrival.OrdinaryFeet
import HearingTetrahedra.Wave.FirstArrival.OrdinaryFrozen

/-! # Canonical charts for the ordinary first-arrival census -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive
open HearingTetrahedra.ContactTypes (SparseRightAngles)
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

private theorem strict_cross {g : Face → Point} (hs : SparseRightAngles g)
    {i j k : Face} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪g i,g j⟫ < 0 ∨ ⟪g i,g k⟫ < 0 := by
  obtain ⟨mate,hm⟩ := id hs
  by_cases hz : ⟪g i,g j⟫ = 0
  · right
    apply lt_of_le_of_ne (hm i k hik).1
    intro e
    exact hjk (((hm i j hij).2 hz).trans ((hm i k hik).2 e).symm)
  · exact Or.inl (lt_of_le_of_ne (hm i j hij).1 hz)

private theorem cross_sum {g : Face → Point} (hs : SparseRightAngles g)
    {i j k : Face} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪g i,g j+g k⟫ < 0 := by
  obtain ⟨m,hm⟩ := id hs
  rw [inner_add_right]
  rcases strict_cross hs hij hik hjk with h | h
  · exact add_neg_of_neg_of_nonpos h (hm i k hik).1
  · exact add_neg_of_nonpos_of_neg (hm i j hij).1 h

/-- The canonical pair resultants project strictly into both opposite edges. -/
theorem ordinary_cross_projections {w : Face → Point} {a b c d : Face}
    (h : Four a b c d) (hs : SparseRightAngles (grad w)) :
    0 < ⟪grad w c,grad w c+grad w d⟫ ∧ 0 < ⟪grad w d,grad w c+grad w d⟫ ∧
    ⟪grad w a,grad w c+grad w d⟫ < 0 ∧ ⟪grad w b,grad w c+grad w d⟫ < 0 := by
  have he : grad w c+grad w d = -(grad w a+grad w b) := by
    rw [NonzeroPairChart.active_resultant_eq (w := w) h, neg_neg]
  refine ⟨?_,?_,cross_sum hs h.ac h.ad h.cd,cross_sum hs h.bc h.bd h.cd⟩
  · rw [he,inner_neg_right]
    exact neg_pos.mpr (cross_sum hs h.ac.symm h.bc.symm h.ab)
  · rw [he,inner_neg_right]
    exact neg_pos.mpr (cross_sum hs h.ad.symm h.bd.symm h.ab)

open ProductEndpoint

/-- Data of a winning ordered chart, before analytic tags or the frozen value
are assigned. The cycle may retrace, but its marked foot is fixed. -/
structure WinningOrdinaryChart (w : Face → Point) (L : ℝ) (S : Set Point) where
  /-- Four distinct face labels. -/
  faces : Face × Face × Face × Face
  /-- Whether the geometric reflection involves two open faces or an orthogonal retrace. -/
  kind : OrdinaryContactKind
  /-- The selected contact triangle. -/
  cycle : Triple
  /-- The carrier is certified by face incidence. -/
  marked : MarkedTriangle w faces.1 faces.2.1 faces.2.2.1 faces.2.2.2
    cycle.1 cycle.2.1 cycle.2.2
  /-- The first pair is active. -/
  active : ActiveEdge w faces.1 faces.2.1
  /-- The selected hull is the hull of this cycle. -/
  contact : Rigidity.contactSet cycle = S
  /-- The normalized reflection-length formula in original units. -/
  reflected : markedChartLength w faces.1 faces.2.1 faces.2.2.1 faces.2.2.2 = L
  /-- The cycle realizes the clock. -/
  length_eq : trianglePerimeter cycle = L
  /-- The marked point is geometrically the common foot. -/
  commonFoot : cycle.1 = markedFoot w faces.1 faces.2.1 faces.2.2.1 faces.2.2.2
  /-- The kind is established by the geometry of the mirror pair. -/
  mirrorKind : match kind with
    | .openMirrors => ⟪grad w faces.2.2.1,grad w faces.2.2.2⟫ < 0
    | .orthogonalRetrace => ⟪grad w faces.2.2.1,grad w faces.2.2.2⟫ = 0

/-- Build the canonical marked realizer on each active edge without assuming
that the given original minimizing representative has three distinct corners. -/
theorem canonical_chart_realizer {w : Face → Point} (hw : AffineIndependent ℝ w)
    {a b c d : Face} (hf : Four a b c d) (hs : SparseRightAngles (grad w))
    (ha : ActiveEdge w a b) :
    ∃ X Y Z : Point, X = markedFoot w a b c d ∧ MarkedTriangle w a b c d X Y Z ∧
      trianglePerimeter (X,Y,Z) = markedChartLength w a b c d := by
  obtain ⟨pc,pd,pa,pb⟩ := ordinary_cross_projections hf hs
  obtain ⟨mate,hm⟩ := id hs
  let X := markedFoot w a b c d
  have hX := markedFoot.inside hw hf pc pd
  have hx := markedFoot.coordinates_pos hw hf pc pd
  rcases lt_or_eq_of_le (hm c d hf.cd).1 with hcd | hcd
  · let g : MirrorSigns w a b c d X :=
      ⟨hw, hf, ha, markedFoot.mem_a hw hf, markedFoot.mem_b hw hf,
        hx.1,hx.2,hcd,pc,pd,(hm a c hf.ac).1,(hm a d hf.ad).1,
        strict_cross hs hf.ac hf.ad hf.cd,(hm b c hf.bc).1,
        (hm b d hf.bd).1,strict_cross hs hf.bc hf.bd hf.cd⟩
    have H := g.feasible_and_perimeter
    have F := g.contacts_open
    have hz := NonzeroPairChart.dist_markedFoot_oppositeFoot hw hf
    -- The generic realization lemma already computes the reflected length
    -- on these precise feet; retain the same Y and Z in the proof.
    have hdist := g.feasible_and_perimeter
    refine ⟨X,g.Y,g.Z,rfl,?_ ,?_⟩
    · exact ⟨hf,hX,F.1,F.2.1,markedFoot.mem_a hw hf,markedFoot.mem_b hw hf,
        mem_faces.mpr g.bary_c_Y,mem_faces.mpr g.bary_d_Z⟩
    · rw [hdist.2, hz, markedChartLength, pairWidth,
        NonzeroPairChart.active_resultant_eq (w := w) hf,norm_neg]
  · let P := oppositeFoot w a b X
    have hP := NonzeroPairChart.oppositeFoot_inside hw hf pa pb
    refine ⟨X,P,P,rfl,⟨hf,hX,hP,hP,markedFoot.mem_a hw hf,markedFoot.mem_b hw hf,?_ ,?_⟩,?_⟩
    · rw [show P = _ from markedFoot.oppositeFoot_eq hw hf]
      exact mem_faces.mpr (markedFoot.bary_c_opposite hw hf)
    · rw [show P = _ from markedFoot.oppositeFoot_eq hw hf]
      exact mem_faces.mpr (markedFoot.bary_d_opposite hw hf)
    · have hd := NonzeroPairChart.dist_markedFoot_oppositeFoot hw hf
      change dist X P + dist P P + dist P X = _
      rw [dist_self,add_zero,dist_comm P X, hd,markedChartLength,
        NonzeroPairChart.dihedral_eq_right_of_inner_zero hw hcd,Real.sin_pi_div_two,mul_one,
        pairWidth,NonzeroPairChart.active_resultant_eq (w := w) hf,norm_neg]
      ring

/-- Each globally least hull is represented by a canonical chart at that
same clock. Its realizer is not chosen by an analytic row owner. -/
theorem winningOrdinaryChart_of_hull {w : Face → Point} (hw : AffineIndependent ℝ w)
    (hs : SparseRightAngles (grad w)) {L : ℝ} {S : Set Point}
    (hS : Rigidity.MinimizingContactSet w L S) :
    Nonempty (WinningOrdinaryChart w L S) := by
  obtain ⟨a,b,c,d,x,y,z,ha,hm,hcontact,hL,hmin⟩ :=
    minimizingContactSet_iff_marked.mp hS
  obtain ⟨X,Y,Z,hX,hmark,hp⟩ := canonical_chart_realizer hw hm.four hs ha
  have hf : FeasibleTriangle w (X,Y,Z) := feasible_of_faces hmark.four X Y Z ha
    hmark.insideX hmark.insideY hmark.insideZ hmark.xa hmark.xb hmark.yc hmark.zd
  have hle := (markedTriangle_perimeter_lower_bound hw hm).trans_eq hL
  have hch : markedChartLength w a b c d = L :=
    le_antisymm hle (hp ▸ hmin _ hf)
  have he : trianglePerimeter (X,Y,Z) = L := hp.trans hch
  have hh : Rigidity.contactSet (X,Y,Z) = S := (contactSet_eq_of_marked_least hw ha hmark hm
    he hL hmin).trans hcontact
  obtain ⟨mate,hg⟩ := id hs
  rcases lt_or_eq_of_le (hg c d hm.four.cd).1 with hlt | heq
  · exact ⟨⟨(a,b,c,d),.openMirrors,(X,Y,Z),hmark,ha,hh,hch,he,hX,hlt⟩⟩
  · exact ⟨⟨(a,b,c,d),.orthogonalRetrace,(X,Y,Z),hmark,ha,hh,hch,he,hX,heq⟩⟩

/-- Strict ties supply the sparse sign condition without any zero pairing. -/
theorem sparse_of_all_acute {v : Face → Point} (h : AllGradientPairsNegative v) :
    SparseRightAngles (grad v) :=
  ⟨id, fun i j hij => ⟨(h i j hij).le, fun e => False.elim ((h i j hij).ne e)⟩⟩

end HearingTetrahedra.Wave.FirstArrival
