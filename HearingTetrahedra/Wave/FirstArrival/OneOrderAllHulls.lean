import HearingTetrahedra.Wave.FirstArrival.OneOrderCensus
import HearingTetrahedra.Wave.FirstArrival.ShortTriangleIncidence
import HearingTetrahedra.Wave.FirstArrival.ShortTriangleAltitude
import HearingTetrahedra.Wave.FirstArrival.ShortCollinearSector
import HearingTetrahedra.Wave.FirstArrival.CollinearRightEnd
import HearingTetrahedra.Wave.FirstArrival.ShortRetraceChart
import HearingTetrahedra.Wave.FirstArrival.CollinearRetraceGuards

/-! # First-active census for every single-strict tetrahedron -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds

namespace HearingTetrahedra.Wave.FirstArrival

/-- The convex hull of a triple on its extreme chord is exactly that chord. -/
private theorem collinear_contactSet_of_extremes {t : Triple} {i k : Fin 3}
    (h : ∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k)) :
    Rigidity.contactSet t = segment ℝ (corner t i) (corner t k) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_segment _ _)
    intro x hx
    change x ∈ ({t.1,t.2.1,t.2.2} : Set Point) at hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact h 0
    · exact h 1
    · exact h 2
  · apply segment_subset_convexHull
    · fin_cases i <;> simp [corner]
    · fin_cases k <;> simp [corner]

private theorem oriented_short_retrace {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : NonDiametral v) {t : Triple} {L : ℝ} {S : Set Point}
    (ht : FeasibleTriangle v t)
    (hmin : ∀ q : Triple, FeasibleTriangle v q → trianglePerimeter t ≤ trianglePerimeter q)
    (hsector : Sector v) (hp : trianglePerimeter t = L) (hs : Rigidity.contactSet t = S)
    {i k : Fin 3} (feet : OppositeFeet v (corner t i) (corner t k))
    (hwidth : trianglePerimeter t = 2 * width v)
    (hseg : ∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k))
    (hact : ActiveContact v (corner t i)) :
    OpenCensusChart v L S := by
  obtain ⟨a,b,ha,hXa,hXb⟩ := hact
  have hf : faces v (corner t i) = {a,b} :=
    faces_eq_pair_of_card_le_two ha.1 feet.pair.le hXa hXb
  obtain ⟨c,d,hcd,hcomp⟩ := opposite_pair ha.1
  let f : Four a b c d := four_of_compl_pair ha.1 hcd hcomp
  have hr := collinear_minimizer_complement_right hv hn
    (cycleMinimizer_of_marked ht hmin) f feet ha hXa hXb ⟨i,rfl⟩ ⟨k,rfl⟩ hseg
  have guards := retrace_guards_of_opposite_feet hv hn f feet hXa hXb hr hsector
  have hc : 2 * dist (corner t i) (corner t k) = L := by
    rw [feet.distance, ← hwidth, hp]
  exact openCensusChart_of_retrace hv f feet ha hXa hXb hr guards.1 guards.2 hc
    ((collinear_contactSet_of_extremes hseg).symm.trans hs)

/-- Below the least doubled altitude, each minimizing hull is in an open C3, ordinary HA, or ordinary planar chart. -/
theorem oneOrderShortCover_of_nonDiametral {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hn : NonDiametral v) : OneOrderShortCover v := by
  intro L hL clock hshort S hS
  obtain ⟨a,b,c,d,X,Y,Z,ha,hm,hs,hp,hmin⟩ := minimizingContactSet_iff_marked.mp hS
  let t : Triple := (X,Y,Z)
  have ht : FeasibleTriangle v t := feasible_of_faces hm.four X Y Z ha
    hm.insideX hm.insideY hm.insideZ hm.xa hm.xb hm.yc hm.zd
  have hmin' (q : Triple) (hq : FeasibleTriangle v q) :
      trianglePerimeter t ≤ trianglePerimeter q := hp.le.trans (hmin q hq)
  have hshort' : trianglePerimeter t < 2 * minAltitude v := by
    rw [hp]
    exact hshort
  by_cases hnd : Nondegenerate t
  · exact nondegenerate_minimizer_chart hv ha hm hmin' hnd
      (feasibleTriangle_corner_face_card_le_two hv ht hshort') hp hs
  · left
    have hcol := collinearTriple_of_not_nondegenerate hnd
    obtain ⟨_,hsector⟩ := short_collinear_width_sector hv ht hcol hshort'
    have clock' : firstActive v = ((trianglePerimeter t : ℝ) : WithTop ℝ) := by
      rw [hp]
      exact clock
    obtain ⟨i,k,_,feet,hwidth,hseg,hact⟩ :=
      short_firstActive_collinear_endpoints hv hn ht hcol hshort' clock'
    rcases hact with hi | hk
    · exact oriented_short_retrace hv hn ht hmin' hsector hp hs feet hwidth hseg hi
    · have hseg' : ∀ m : Fin 3, corner t m ∈ segment ℝ (corner t k) (corner t i) := by
        intro m
        rw [segment_symm]
        exact hseg m
      exact oriented_short_retrace hv hn ht hmin' hsector hp hs
        (swapOppositeFeet feet) hwidth hseg' hk

/-- Every tetrahedron of type `interior 0` has a positive first active length and a complete finite list of rows. -/
theorem exists_completeOneOrderCensus {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hs : (SupportLabel.interior 0).Holds v) :
    ∃ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) ∧
      ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
        Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  apply exists_completeOneOrderCensus_of_shortCover hv hs
  exact oneOrderShortCover_of_nonDiametral hv
    (HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv 0 hs)

end HearingTetrahedra.Wave.FirstArrival
