import HearingTetrahedra.Wave.FirstArrival.OpenMirrorProjections
import HearingTetrahedra.Wave.FirstArrival.OneOrderPatterns
import HearingTetrahedra.FirstActive.OppositeEdge
import HearingTetrahedra.FirstActive.Collinear

/-! # Incidence alternatives for a short marked first-active triangle -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint

namespace HearingTetrahedra.Wave.FirstArrival

private theorem not_mem_third_of_card {s : Finset Face} {a b c : Face}
    (hc : s.card ≤ 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) : c ∉ s := by
  intro hd
  have hh : ({a,b,c} : Finset Face) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a,b,c} : Finset Face).card = 3 := by simp [hab,hac,hbc]
  have hle := Finset.card_le_card hh
  omega

private theorem flip_perimeter (X Y Z : Point) :
    trianglePerimeter (X,Z,Y) = trianglePerimeter (X,Y,Z) := by
  dsimp only [trianglePerimeter]
  rw [dist_comm X Z, dist_comm Z Y, dist_comm Y X]
  ring

private theorem flip_corner (X Y Z : Point) (i : Fin 3) :
    corner (X,Z,Y) i = corner (X,Y,Z) (Equiv.swap (1 : Fin 3) 2 i) := by
  fin_cases i <;> simp [corner, Equiv.swap_apply_def]

private theorem flip_nondegenerate {X Y Z : Point}
    (h : Nondegenerate (X,Y,Z)) : Nondegenerate (X,Z,Y) := by
  let e := Equiv.swap (1 : Fin 3) 2
  refine ⟨?_,?_⟩
  · intro i j hn
    rw [flip_corner X Y Z i, flip_corner X Y Z j]
    exact h.1 _ _ (e.injective.ne hn)
  · intro i j k hij hjk hik
    rw [flip_corner X Y Z i, flip_corner X Y Z j, flip_corner X Y Z k]
    exact h.2 _ _ _ (e.injective.ne hij) (e.injective.ne hjk) (e.injective.ne hik)

private theorem activeEdge_swap {v : Face → Point} {a b : Face}
    (h : ActiveEdge v a b) : ActiveEdge v b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [dihedral_comm v b a]
  exact h.2

/-- Each nondegenerate marked minimum with at most two incident faces
per corner is open C3 or planar, with the same contact hull. -/
theorem nondegenerate_minimizer_chart {v : Face → Point}
    (hv : AffineIndependent ℝ v) {a b c d : Face} {X Y Z : Point}
    {L : ℝ} {S : Set Point}
    (ha : ActiveEdge v a b) (hm : MarkedTriangle v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q → trianglePerimeter (X,Y,Z) ≤ trianglePerimeter q)
    (hnd : Nondegenerate (X,Y,Z))
    (hcard : ∀ i : Fin 3, (faces v (corner (X,Y,Z) i)).card ≤ 2)
    (hp : trianglePerimeter (X,Y,Z) = L) (hs : Rigidity.contactSet (X,Y,Z) = S) :
    OpenCensusChart v L S ∨ PlanarCensusChart v L S := by
  have hprice := (vertexInequality_iff hv).mpr hmin
  have hrevp := flip_perimeter X Y Z
  have hrevcard (i : Fin 3) : (faces v (corner (X,Z,Y) i)).card ≤ 2 := by
    rw [flip_corner]
    exact hcard _
  have hrevset : Rigidity.contactSet (X,Z,Y) = S :=
    (Rigidity.SameContactCycle.flip (X,Y,Z)).contactSet_eq.symm.trans hs
  have hrevprice : VertexInequality v (trianglePerimeter (X,Z,Y)) := by rw [hrevp]; exact hprice
  by_cases hYa : a ∈ faces v Y
  · exact Or.inr ⟨a,b,c,d,X,Y,Z,
      (planar_hinge_iff_vertexInequality hv ha hm hYa hnd hcard).mpr hprice,hp,hs⟩
  by_cases hYb : b ∈ faces v Y
  · exact Or.inr ⟨b,a,c,d,X,Y,Z,
      (planar_hinge_iff_vertexInequality hv (activeEdge_swap ha) (MarkedTriangle.swapMark hm) hYb hnd hcard).mpr hprice,hp,hs⟩
  by_cases hZa : a ∈ faces v Z
  · exact Or.inr ⟨a,b,d,c,X,Z,Y,
      (planar_hinge_iff_vertexInequality hv ha (MarkedTriangle.swapMirrors hm) hZa (flip_nondegenerate hnd) hrevcard).mpr hrevprice,
      hrevp.trans hp,hrevset⟩
  by_cases hZb : b ∈ faces v Z
  · exact Or.inr ⟨b,a,d,c,X,Z,Y,
      (planar_hinge_iff_vertexInequality hv (activeEdge_swap ha) (MarkedTriangle.swapMark (MarkedTriangle.swapMirrors hm)) hZb
        (flip_nondegenerate hnd) hrevcard).mpr hrevprice,hrevp.trans hp,hrevset⟩
  have ht := feasible_of_faces hm.four X Y Z ha hm.insideX hm.insideY hm.insideZ
    hm.xa hm.xb hm.yc hm.zd
  have hYd : d ∉ faces v Y := fun h =>
    no_second_corner_on_opposite_edge (cycleMinimizer_of_marked ht hmin) hnd
      hm.four ha hm.xa hm.xb hm.yc h
  have hr := (MarkedTriangle.swapMirrors hm)
  have hrt := feasible_of_faces hr.four X Z Y ha hr.insideX hr.insideY hr.insideZ
    hr.xa hr.xb hr.yc hr.zd
  have hZc : c ∉ faces v Z := fun h =>
    no_second_corner_on_opposite_edge
      (cycleMinimizer_of_marked hrt (fun q hq => hrevp.le.trans (hmin q hq)))
      (flip_nondegenerate hnd) hr.four ha hr.xa hr.xb hr.yc h
  have bp {P : Point} (hP : Inside v P) {i : Face} (hi : i ∉ faces v P) :
      0 < bary v i P := lt_of_le_of_ne (hP i) (fun h => hi (mem_faces.mpr h.symm))
  have hxcard : (faces v X).card ≤ 2 := by simpa [corner] using hcard 0
  have hXc := bp hm.insideX
    (not_mem_third_of_card hxcard hm.four.ab hm.four.ac hm.four.bc hm.xa hm.xb)
  have hXd := bp hm.insideX
    (not_mem_third_of_card hxcard hm.four.ab hm.four.ad hm.four.bd hm.xa hm.xb)
  have hYo (i : Face) (hi : i ≠ c) : 0 < bary v i Y := by
    rcases four_label_cases hm.four i with rfl | rfl | rfl | rfl
    · exact bp hm.insideY hYa
    · exact bp hm.insideY hYb
    · exact (hi rfl).elim
    · exact bp hm.insideY hYd
  have hZo (i : Face) (hi : i ≠ d) : 0 < bary v i Z := by
    rcases four_label_cases hm.four i with rfl | rfl | rfl | rfl
    · exact bp hm.insideZ hZa
    · exact bp hm.insideZ hZb
    · exact bp hm.insideZ hZc
    · exact (hi rfl).elim
  exact Or.inl (openCensusChart_of_twoMirror hv
    ⟨⟨hm.four,ha,hm.xa,hm.xb,hXc,hXd,hm.yc,hYo,hm.zd,hZo,hnd⟩,hmin⟩ hp hs)

/-- The complement of strict triangle inequalities includes coincidences:
in every such case one corner belongs to the opposite closed segment. -/
theorem collinearTriple_of_not_nondegenerate {t : Triple} (h : ¬ Nondegenerate t) :
    CollinearTriple t := by
  by_cases hp : PairwiseDistinct t
  · have hn : ¬ Noncollinear t := fun hn => h ⟨hp,hn⟩
    unfold Noncollinear at hn
    push Not at hn
    obtain ⟨i,j,k,hij,hjk,hik,hle⟩ := hn
    have he := le_antisymm hle (dist_triangle (corner t i) (corner t j) (corner t k))
    exact ⟨i,j,k,hij,hjk,hik,mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp he)⟩
  · unfold PairwiseDistinct at hp
    push Not at hp
    obtain ⟨i,j,hij,hij'⟩ := hp
    have hk : ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by
      fin_cases i <;> fin_cases j <;> simp_all <;>
        first | exact ⟨0,by decide,by decide⟩
              | exact ⟨1,by decide,by decide⟩
              | exact ⟨2,by decide,by decide⟩
    obtain ⟨k,hjk,hik⟩ := hk
    exact ⟨i,j,k,hij,hjk,hik,by rw [← hij']; exact left_mem_segment ℝ _ _⟩

end HearingTetrahedra.Wave.FirstArrival
