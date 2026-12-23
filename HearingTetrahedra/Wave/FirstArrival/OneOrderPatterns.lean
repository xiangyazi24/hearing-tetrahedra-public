import HearingTetrahedra.Wave.FirstArrival.OneOrderVertexMinorants
import HearingTetrahedra.Wave.FirstArrival.AcuteCharts
import HearingTetrahedra.Wave.FirstArrival.HullCount
import HearingTetrahedra.FirstActive.PlanarHinges

/-!
# Individual first-arrival patterns on a single-strict chart

These tests apply to the proposed physical triangle, not just to its score
or to some triangle on the same marked edge. They compare it with all other
active charts, with equality allowed. 
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- A finite collection of vertex certificates at the proposed period. -/
def VertexInequality (v : Face → Point) (L : ℝ) : Prop :=
  ∀ i j k l : Face, Four i j k l → ActiveEdge v i j →
    Nonempty (ChartMinorant v i j k l L)

/-- Pricing a proposed level on all active edges is *equivalent* to its
being a lower bound on all feasible perimeter triples. -/
theorem vertexInequality_iff {v : Face → Point} (hv : AffineIndependent ℝ v) {L : ℝ} :
    VertexInequality v L ↔ ∀ t : Triple, FeasibleTriangle v t → L ≤ trianglePerimeter t := by
  constructor
  · intro h t ht
    obtain ⟨s,i,j,k,l,hf,ha,hm,_,hle⟩ :=
      ProductEndpoint.exists_markedTriangle_of_feasible ht
    obtain ⟨D⟩ := h i j k l hf ha
    exact (D.bound hv hm).trans hle
  · intro h i j k l hf ha
    apply chartMinorant_exists_of_lower hv hf
    intro x y z hm
    exact h _ (feasible_of_faces hf x y z ha hm.insideX hm.insideY hm.insideZ
      hm.xa hm.xb hm.yc hm.zd)

/-- For a noncollinear triangle without a tetrahedral vertex whose second
corner lies on the additional face, the finite test decides the planar-hinge chart. Both right hinges, the third face incidence and the closed generalized billiard word follow. -/
theorem planar_hinge_iff_vertexInequality {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {x y z : Point} (ha : ActiveEdge v a b)
    (hm : MarkedTriangle v a b c d x y z) (hya : a ∈ faces v y)
    (hnd : Nondegenerate (x,y,z))
    (hnv : ∀ i : Fin 3, (faces v (corner (x,y,z) i)).card ≤ 2) :
    PlanarHingeConfig v a b c d x y z ↔ VertexInequality v (trianglePerimeter (x,y,z)) := by
  constructor
  · intro cfg
    apply (vertexInequality_iff hv).2
    intro t ht
    exact cfg.minimal.2 t (feasibleTriangle_cycleFeasible ht)
  · intro h
    have ht := feasible_of_faces hm.four x y z ha hm.insideX hm.insideY hm.insideZ
      hm.xa hm.xb hm.yc hm.zd
    exact ⟨hv,hm.four,ha,hm.xa,hm.xb,hya,hm.yc,
      cycleMinimizer_of_marked ht ((vertexInequality_iff hv).1 h),hnd,hnv⟩

end HearingTetrahedra.Wave.FirstArrival
