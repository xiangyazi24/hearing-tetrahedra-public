import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.FirstArrival.FirstClockPair
import HearingTetrahedra.Wave.FirstArrival.PairPhysicalCensus

/-!
# The census of the nonzero partition type

On the comparison domain the first active time is finite and the physical rows of all least
contact sets are listed.
-/

namespace HearingTetrahedra.Wave.PeriodicTrace

open FirstArrival

/-- The census of the nonzero partition type on its comparison domain. -/
theorem censusOf_pair_false : CensusOf (.pair false) := by
  intro v hv h hd
  obtain ⟨L, hL, hc⟩ := exists_firstActive_of_pair hv h (hd rfl)
  obtain ⟨n, hn, _, rows, hr⟩ := completeNonzeroPairCensus hv h (hd rfl) hL hc
  exact ⟨L, hL, hc, n, rows, hn, hr⟩

end HearingTetrahedra.Wave.PeriodicTrace
