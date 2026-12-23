import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.FirstArrival.FirstClock

/-!
# The census of the tied strict types and of the double triangle type

The first active time and the complete list of physical rows of these three types.
-/

namespace HearingTetrahedra.Wave.PeriodicTrace

open FirstArrival

/-- The census of the strict type with one tie. -/
theorem censusOf_strict_one : CensusOf (.interior 1) := by
  intro v hv h _
  obtain ⟨L, hL, hc, n, hn, _, rows, hr⟩ := exists_completeStrictTieCensus hv (Or.inl rfl) h
  exact ⟨L, hL, hc, n, rows, hn, hr⟩

/-- The census of the strict type with two ties. -/
theorem censusOf_strict_two : CensusOf (.interior 2) := by
  intro v hv h _
  obtain ⟨L, hL, hc, n, hn, _, rows, hr⟩ := exists_completeStrictTieCensus hv (Or.inr rfl) h
  exact ⟨L, hL, hc, n, rows, hn, hr⟩

/-- The census of the triangle type with two touching faces. -/
theorem censusOf_triangle_true : CensusOf (.triangle true) := by
  intro v hv h _
  obtain ⟨L, hL, hc, n, hn, _, rows, hr⟩ := exists_completeTwoInsertionCensus hv h
  exact ⟨L, hL, hc, n, rows, hn, hr⟩

end HearingTetrahedra.Wave.PeriodicTrace
