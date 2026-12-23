import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedGeometry

/-!
# Time symmetry of normalized periodic-ray space

Time shifts and reversal preserve normalized periodic rays. The proof combines the two transports of compressed rays.
-/
noncomputable section

open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Normalized periodic-ray space is closed under time shifts and reversal. -/
theorem periodicRayTimeSymmetry : PeriodicRayTimeSymmetry := by
  intro v L y hy
  exact ⟨fun c => periodicRay_shiftPath hy c, periodicRay_reversePath hy⟩

end HearingTetrahedra.Wave.PeriodicTrace
