import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedUniqueness
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedSymmetry
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedFamily

/-!
# Carriers of first-active minimizing contact sets

The carrier theorem follows from three geometric facts: periodic rays are 1-Lipschitz, each
minimizing contact triangle has a normalized metric traversal, and normalized ray space is
closed under time shifts and reversal. The final theorem is `minimizersCarried`.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Every normalized periodic ray has unit spatial speed. -/
theorem unitSpeedPeriodicRays : UnitSpeedPeriodicRays := by
  intro v L y hy
  exact OrbitCover.lipschitz_of_periodicRay hy

/-- The statement `MinimizersCarried` follows from the three geometric facts above. -/
theorem minimizersCarried_of_ray_geometry (unit : UnitSpeedPeriodicRays)
    (metric : MinimizingMetricRays) (symmetry : PeriodicRayTimeSymmetry) :
    MinimizersCarried := by
  intro v hv hshape L hL hclock S hS
  obtain ⟨q,rfl,hf,hp,hleast⟩ := hS
  obtain ⟨y,hy,hM⟩ := metric v L q hf hp hleast
  exact existsUnique_carrier_of_metric hy hM hf hL
    (fun w hw => unit v L w hw)
    (fun w hw c => (symmetry v L w hw).1 c)
    (fun w hw => (symmetry v L w hw).2)

/-- At the first active length every contact set of least perimeter is traced by the periodic rays
of exactly one carrier, that is, of one connected family of periodic rays together with their
reverses. -/
theorem minimizersCarried : MinimizersCarried :=
  minimizersCarried_of_ray_geometry unitSpeedPeriodicRays minimizingMetricRays
    periodicRayTimeSymmetry

end HearingTetrahedra.Wave.PeriodicTrace
