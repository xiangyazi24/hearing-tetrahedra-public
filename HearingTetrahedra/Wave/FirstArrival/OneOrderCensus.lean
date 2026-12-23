import HearingTetrahedra.Wave.FirstArrival.OneOrderFirstClock
import HearingTetrahedra.Wave.FirstArrival.MinimumAltitudeProduct
import HearingTetrahedra.Wave.FirstArrival.PhysicalRowTransport

/-!
# Census of the first strict support type

The product branch is recognized at its minimum-altitude chart, is evaluated
at the transported first clock, and returns a complete list in original
units. The ordinary branch uses the local geometric cover of minimizing hulls
strictly below the shortest vertex retrace.
-/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive ProductEndpoint

namespace HearingTetrahedra.Wave.FirstArrival

/-- The local classification of minimizing contact sets below the shortest
vertex retrace. -/
def OneOrderShortCover (v : Face → Point) : Prop :=
  ∀ (L : ℝ), 0 < L → firstActive v = (L : WithTop ℝ) → L < 2 * minAltitude v →
    ∀ S, Rigidity.MinimizingContactSet v L S →
      OpenCensusChart v L S ∨ PlanarCensusChart v L S

/-- A tetrahedron of type `interior 0` has a complete list of rows at its positive first active length, given the local classification below the altitude. The normalization and the original-units transport
are constructions, not inputs to this theorem. -/
theorem exists_completeOneOrderCensus_of_shortCover {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hs : (SupportLabel.interior 0).Holds v)
    (shortCover : OneOrderShortCover v) :
    ∃ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) ∧
      ∃ n, 0 < n ∧ n ≤ 6 ∧ ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
        Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  obtain ⟨L,hL,clock⟩ := exists_firstActive_of_oneOrder hv hs
  have hn := HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv 0 hs
  have cover : OneOrderGeometricCover v L := by
    rcases belowAltitude_or_normalizedProduct hv hn clock with hshort | ⟨A,hA⟩
    · exact Or.inl (shortCover L hL clock hshort)
    · exact Or.inr ⟨A.scale,A.scale_pos,A.perm,hA⟩
  refine ⟨L,hL,clock,completeOneOrderCensus_of_geometricCover hv hL clock cover ?_⟩
  intro s hs' σ G n rows hall
  exact completeFirstActiveCensus_of_relabel_smul hv hs' σ hL (rows := rows) hall

end HearingTetrahedra.Wave.FirstArrival
