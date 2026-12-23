import HearingTetrahedra.Wave.FirstArrival.MixedCensus
import HearingTetrahedra.FirstActive.MarkedFoot

/-! # Winning retrace charts from perpendicular endpoints -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.WedgeBounds HearingTetrahedra.FirstActive
open ProductEndpoint
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- The opposite incidences of the two physical feet, in the marked order. -/
theorem retrace_opposite_faces {v : Face → Point} {X P : Point}
    {a b c d : Face} (f : Four a b c d) (feet : OppositeFeet v X P)
    (hXa : a ∈ faces v X) (hXb : b ∈ faces v X) :
    faces v X = {a,b} ∧ faces v P = {c,d} := by
  have hX := faces_eq_pair_of_card_le_two f.ab feet.pair.le hXa hXb
  have hcompl : ({a,b} : Finset Face)ᶜ = {c,d} := by
    ext i
    rcases four_label_cases f i with rfl | rfl | rfl | rfl <;>
      simp [f.ab,f.ac,f.ad,f.bc,f.bd,f.cd,Ne.symm f.ab,Ne.symm f.ac,
            Ne.symm f.ad,Ne.symm f.bc,Ne.symm f.bd,Ne.symm f.cd]
  exact ⟨hX, by rw [feet.opposite,hX,hcompl]⟩

/-- The shortest endpoints are the canonical marked and opposite
feet. Both perpendicular equations are supplied by the original feet. -/
theorem retrace_canonical_feet {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {X P : Point}
    (feet : OppositeFeet v X P) (hXa : a ∈ faces v X) (hXb : b ∈ faces v X) :
    X = markedFoot v a b c d ∧ P = oppositeFoot v a b X := by
  obtain ⟨hX,hP⟩ := retrace_opposite_faces f feet hXa hXb
  have hPc : c ∈ faces v P := by rw [hP]; simp
  have hPd : d ∈ faces v P := by rw [hP]; simp
  have hc := point_eq_two_vertices_line hv f hXa hXb
  have f' : Four c d a b := ⟨f.cd,f.ac.symm,f.bc.symm,f.ad.symm,f.bd.symm,f.ab⟩
  have hd := point_eq_two_vertices_line hv f' hPc hPd
  have hleft : ⟪X-P, v d-v c⟫ = 0 := by
    have h := feet.normal_left (v d-v c) (fun i hi => by
      rw [hX] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact grad_inner_vertex_sub hv f.ad f.ac
      · exact grad_inner_vertex_sub hv f.bd f.bc)
    rw [real_inner_comm, show X-P = -(P-X) by abel, inner_neg_right,h,neg_zero]
  have hright : ⟪X-P, v b-v a⟫ = 0 := by
    have h := feet.normal_right (v b-v a) (fun i hi => by
      rw [hP] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact grad_inner_vertex_sub hv f.bc.symm f.ac.symm
      · exact grad_inner_vertex_sub hv f.bd.symm f.ad.symm)
    rw [real_inner_comm, show X-P = -(P-X) by abel, inner_neg_right,h,neg_zero]
  let A := markedFoot v a b c d
  let B := A - (‖grad v c + grad v d‖ ^ 2)⁻¹ • (grad v c + grad v d)
  have ha : A = v c + (⟪grad v d,grad v c+grad v d⟫ / ‖grad v c+grad v d‖ ^ 2)
      • (v d-v c) := rfl
  have hb : B = v a + bary v b B • (v b-v a) := markedFoot.opposite_line_form hv f
  obtain ⟨h1,h2⟩ := common_foot_unique hv f hc hd ha hb ⟨hleft,hright⟩
    ⟨markedFoot.displacement_perp_mirror hv f,markedFoot.displacement_perp_active hv f⟩
  refine ⟨h1.symm, ?_⟩
  rw [← h1, markedFoot.oppositeFoot_eq hv f]
  exact h2.symm

/-- Comparison of the two chord ends gives the physical retrace at the
same hull, once the local angle signs and strict corner clearance hold. -/
theorem openCensusChart_of_retrace {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {X P : Point} {L : ℝ} {S : Set Point}
    (feet : OppositeFeet v X P) (ha : ActiveEdge v a b)
    (hXa : a ∈ faces v X) (hXb : b ∈ faces v X)
    (hr : dihedral v c d = Real.pi / 2)
    (hproj : LocalProjections v (a,b,c,d)) (hclear : RetraceClearance v (a,b,c,d))
    (hL : 2*dist X P = L) (hS : segment ℝ X P = S) :
    OpenCensusChart v L S := by
  obtain ⟨hX,hP⟩ := retrace_canonical_feet hv f feet hXa hXb
  have hfaces := (retrace_opposite_faces f feet hXa hXb).2
  have hc : c ∈ faces v P := by rw [hfaces]; simp
  have hd : d ∈ faces v P := by rw [hfaces]; simp
  have hpr : trianglePerimeter (X,P,P) = L := by
    dsimp only [trianglePerimeter]
    rw [dist_self,add_zero,dist_comm P X,← two_mul]
    exact hL
  have hch : markedChartLength v a b c d = L := by
    rw [← hL, hP, hX, NonzeroPairChart.dist_markedFoot_oppositeFoot hv f,markedChartLength,
      pairWidth,hr,Real.sin_pi_div_two,mul_one,
      NonzeroPairChart.active_resultant_eq (w := v) f,norm_neg]
  have hdot : ⟪grad v c,grad v d⟫ = 0 := by
    have h : Real.cos (dihedral v c d) =
        -⟪grad v c,grad v d⟫ / (‖grad v c‖ * ‖grad v d‖) := cos_dihedral_grad hv c d
    rw [hr,Real.cos_pi_div_two] at h
    have hden : ‖grad v c‖ * ‖grad v d‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr (FirstActive.grad_ne_zero hv c))
        (norm_ne_zero_iff.mpr (FirstActive.grad_ne_zero hv d))
    have hn := ((div_eq_zero_iff).mp h.symm).resolve_right hden
    exact neg_eq_zero.mp hn
  let C : WinningOrdinaryChart v L S :=
    ⟨(a,b,c,d),.orthogonalRetrace,(X,P,P),
      ⟨f,feet.inside_left,feet.inside_right,feet.inside_right,hXa,hXb,hc,hd⟩,ha,
      (Rigidity.contactSet_retraced (right_mem_segment ℝ X P)).1.trans hS,hch,hpr,hX,hdot⟩
  exact ⟨C,hproj,fun _ => hclear⟩

end HearingTetrahedra.Wave.FirstArrival
