import HearingTetrahedra.Wave.PeriodicTrace.PartitionCensus
import HearingTetrahedra.Wave.PeriodicTrace.FirstActivePresentation
import HearingTetrahedra.Wave.FirstArrival.OneOrderAllHulls

/-!
# The wave trace from the periodic rays and the local traces

The census is a theorem for all five wave types. The expansion at the first active length follows from
three statements on periodic rays, the forbidden trace, and the six evaluations of carriers.
-/

namespace HearingTetrahedra.Wave.PeriodicTrace

open Rigidity FirstArrival

/-- The census of the strict type without ties. -/
theorem censusOf_interior_one : CensusOf (.interior 0) := by
  intro v hv h _
  obtain ⟨L, hL, hc, n, hn, _, rows, hr⟩ := exists_completeOneOrderCensus hv h
  exact ⟨L, hL, hc, n, rows, hn, hr⟩

/-- The expansion of the wave trace at the first active length for every tetrahedron of the five wave types, from the geometry of the periodic rays, the forbidden trace, and the evaluation of
the carriers. -/
theorem waveTracePresentations_of_carriers
    (isolation : PeriodIsolation) (finite : FiniteCarriers) (carriedOnce : MinimizersCarried)
    (forbidden : ForbiddenTrace) (image : ImageEvaluation)
    (regular : EvaluationOf RegularTwoMirror) (optical : EvaluationOf OpticalTwoMirror)
    (retraced : EvaluationOf RetracedPerpendicular) (planar : EvaluationOf PlanarRow)
    (altitude : EvaluationOf AltitudeRow) : WaveTracePresentations :=
  waveTracePresentations_of_inputs censusOf_interior_one censusOf_pair_false isolation
    finite carriedOnce forbidden image regular optical retraced planar altitude

end HearingTetrahedra.Wave.PeriodicTrace
