import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedUniqueness

/-!
# Three geometric facts on the carriers of least contact sets

These are the three geometric facts used by the carrier theorem: unit-speed periodic rays,
metric minimizing traversals, and time symmetry of normalized periodic-ray space.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Every normalized periodic spatial path is 1-Lipschitz. This is the global
unit-speed statement for compressed rays, not an added carrier hypothesis. -/
def UnitSpeedPeriodicRays : Prop :=
  ∀ (v : Fin 4 → Point) (L : ℝ) (y : Path), PeriodicRay v L y → LipschitzWith 1 y

/-- Every least-perimeter feasible contact triangle of perimeter `L` has a
normalized periodic ray that traverses it at exact metric speed. -/
def MinimizingMetricRays : Prop :=
  ∀ (v : Fin 4 → Point) (L : ℝ) (q : Triple),
    FeasibleTriangle v q → trianglePerimeter q = L →
      (∀ u : Triple, FeasibleTriangle v u → trianglePerimeter q ≤ trianglePerimeter u) →
      ∃ y : Path, PeriodicRay v L y ∧ MetricTrianglePath y L q

/-- Normalized periodic-ray space is closed under every time shift and under
reversal of the direction of traversal. -/
def PeriodicRayTimeSymmetry : Prop :=
  ∀ (v : Fin 4 → Point) (L : ℝ) (y : Path), PeriodicRay v L y →
    (∀ c : ℝ, PeriodicRay v L (shiftPath y c)) ∧ PeriodicRay v L (reversePath y)

end HearingTetrahedra.Wave.PeriodicTrace
