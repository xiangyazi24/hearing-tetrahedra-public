import HearingTetrahedra.Wave.FirstArrival.PlanarPhysicalRows
import HearingTetrahedra.Wave.FirstArrival.ChartLocalRows
import HearingTetrahedra.Wave.FirstArrival.OneOrderProduct
import HearingTetrahedra.Wave.FirstArrival.OrdinaryCensus

/-! # First-active census on mixed planar and ordinary charts

The final enumeration needs geometric realizers, not completeness of a
prior row list. A strictly earlier cap is treated at its own clock, before
the separate endpoint inventory at clock two. -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open ProductEndpoint

namespace HearingTetrahedra.Wave.FirstArrival

/-- A planar chart of the input, before construction of an analytic
row. Its hull equality concerns the physical contact triangle. -/
def PlanarCensusChart (v : Face → Point) (L : ℝ) (S : Set Point) : Prop :=
  ∃ (a b c d : Face) (X Y Z : Point),
    PlanarHingeConfig v a b c d X Y Z ∧ trianglePerimeter (X,Y,Z) = L ∧
      Rigidity.contactSet (X,Y,Z) = S

/-- The ordinary alternatives in a mixed shape: an open chart, or a retrace
with strict clearance. The guards are local; the whole tetrahedron need
not be sparse. -/
def OpenCensusChart (v : Face → Point) (L : ℝ) (S : Set Point) : Prop :=
  ∃ c : WinningOrdinaryChart v L S,
    LocalProjections v c.faces ∧
      (c.kind = .orthogonalRetrace → RetraceClearance v c.faces)

/-- The earlier product cap has exactly this candidate carrier, independent
of which minimizing triangle or mirror order was used. -/
def productCapCarrier {v : Face → Point} (G : ProductGeometry v) : UnorderedFaceEdge :=
  ⟨(0,G.i.succ),Fin.succ_pos G.i⟩

theorem earlier_product_cap_only_carrier {v : Face → Point} (G : ProductGeometry v)
    (hsmall : Real.sin (dihedral v G.j.succ G.k.succ) <
      ‖altitudeNormals v G.j + altitudeNormals v G.k‖)
    {L : ℝ} {e : UnorderedFaceEdge} {S : Set Point} (h : CarriedByEdge v L e S) :
    e = productCapCarrier G := by
  obtain ⟨c,d,X,Y,Z,ha,hm,_,hp,hmin⟩ := h
  have hatt : ChartAttains v e.val.1 e.val.2 c d :=
    ⟨ha,X,Y,Z,hm,fun q hq => by rw [hp]; exact hmin q hq⟩
  rcases earlier_cap_only_marked_pair G hsmall hatt with he | he
  · apply Subtype.ext
    exact Prod.ext he.1 he.2
  · have hlt := e.property
    rw [he.1,he.2] at hlt
    exact (not_lt_of_ge (Fin.zero_le _) hlt).elim

end HearingTetrahedra.Wave.FirstArrival
