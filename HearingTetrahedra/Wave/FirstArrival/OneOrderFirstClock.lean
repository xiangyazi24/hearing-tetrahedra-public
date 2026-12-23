import HearingTetrahedra.Wave.FirstArrival.FirstClock
import HearingTetrahedra.Wave.FirstArrival.MixedCensus
import HearingTetrahedra.Wave.FirstArrival.NormalizedProductCensus
import HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport

/-!
# First clock and complete census for the first strict label

The ordinary, planar and normalized
product cases have row constructors. 
-/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive ProductEndpoint

namespace HearingTetrahedra.Wave.FirstArrival

/-- The first strict label has a positive finite first active time. -/
theorem exists_firstActive_of_oneOrder {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : (SupportLabel.interior 0).Holds v) :
    ∃ L : ℝ, 0 < L ∧ firstActive v = (L : WithTop ℝ) :=
  exists_firstActive_of_nonDiametral hv
    (HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv 0 h)

/-- To cover an ordinary mixed shape, it suffices to supply open or planar charts for each minimizing hull. The alternative is
a single normalized product chart for the entire tetrahedron. -/
def OneOrderGeometricCover (v : Face → Point) (L : ℝ) : Prop :=
  (∀ S, Rigidity.MinimizingContactSet v L S →
      OpenCensusChart v L S ∨ PlanarCensusChart v L S) ∨
    ∃ (s : ℝ) (_ : 0 < s) (σ : Equiv.Perm Face),
      Nonempty (ProductGeometry ((s • v) ∘ σ))

/-- A geometric cover by open and planar charts constructs the complete
census. The hulls are enumerated, rather than the row keys or orientations. -/
theorem completeOrdinaryPlanarCensus {v : Face → Point}
    (hv : AffineIndependent ℝ v) {L : ℝ} (hL : 0 < L)
    (clock : firstActive v = (L : WithTop ℝ))
    (cover : ∀ S, Rigidity.MinimizingContactSet v L S →
      OpenCensusChart v L S ∨ PlanarCensusChart v L S) :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  apply enumerateOrdinaryHullRows hv hL clock
  intro S hS
  rcases cover S hS with h | h
  · obtain ⟨c, hlocal, hclear⟩ := h
    exact physicalRow_of_localChart hv hL clock c hlocal hclear
  · obtain ⟨a,b,c,d,X,Y,Z,cfg,hper,hset⟩ := h
    obtain ⟨r,_,hr⟩ := physicalRow_of_planar_hinge hL cfg clock hper
    exact ⟨r,hr.trans hset⟩

/-- A finite first active time supplies the nonempty feasible set required
by the exact scaling law. -/
theorem feasibleTriangles_nonempty_of_firstActive_coe {v : Face → Point} {L : ℝ}
    (clock : firstActive v = (L : WithTop ℝ)) :
    {q | FeasibleTriangle v q}.Nonempty := by
  by_contra h
  have hh : firstActive v = ⊤ := by simp [firstActive, h]
  rw [hh] at clock
  exact WithTop.coe_ne_top clock.symm

/-- Assemble the first-clock census on the original tetrahedron. Only the
global geometric cover and the row-level similarity transport are inputs.
The normalized product is evaluated at the transported first clock itself. -/
theorem completeOneOrderCensus_of_geometricCover {v : Face → Point}
    (hv : AffineIndependent ℝ v) {L : ℝ} (hL : 0 < L)
    (clock : firstActive v = (L : WithTop ℝ))
    (cover : OneOrderGeometricCover v L)
    (transport :
      ∀ (s : ℝ) (hs : 0 < s) (σ : Equiv.Perm Face)
        (G : ProductGeometry ((s • v) ∘ σ)) (n : ℕ)
        (rows : Fin n → Rigidity.PhysicalRow ((s • v) ∘ σ) G.independent (s * L) (mul_pos hs hL)),
        Rigidity.CompleteFirstActiveCensus ((s • v) ∘ σ) G.independent (s * L) (mul_pos hs hL) rows →
          ∃ rows' : Fin n → Rigidity.PhysicalRow v hv L hL,
            Rigidity.CompleteFirstActiveCensus v hv L hL rows') :
    ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  rcases cover with cover | ⟨s,hs,σ,⟨G⟩⟩
  · exact completeOrdinaryPlanarCensus hv hL clock cover
  · have hclock :
        firstActive ((s • v) ∘ σ) = ((s * L : ℝ) : WithTop ℝ) := by
      rw [firstActive_relabel_smul v hv hs σ
        (feasibleTriangles_nonempty_of_firstActive_coe clock), clock]
      rfl
    obtain ⟨n, hn, hn6, rows, hall⟩ :=
      completeNormalizedProductCensus G (mul_pos hs hL) hclock
    obtain ⟨rows', hall'⟩ := transport s hs σ G n rows hall
    exact ⟨n, hn, hn6, rows', hall'⟩

end HearingTetrahedra.Wave.FirstArrival
