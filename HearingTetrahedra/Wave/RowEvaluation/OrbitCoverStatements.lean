import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit

/-!
# Carriers that consist of one orbit

At the first active time a carrier that traces the contact set of a row with open feet and a
nonoptical frozen angle has no rays other than the time shifts of one periodic ray and of its
reverse. A nearby ray that misses the active edge would leave the wedge in an optical direction,
and a nearby ray through the active edge traces a least contact triangle.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The carrier of a retraced perpendicular with a nonoptical frozen angle consists of the time
shifts of any of its rays. -/
def RetracedOrbitCover : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        ∀ i, RetracedPerpendicular (rows i).row →
          ∀ K ∈ carriers v L, Carries v L K (rows i).contact →
            ∀ y ∈ K, K = range (timeShift y)

/-- The carrier of a two-mirror row whose frozen angle is not optical consists of the time shifts
of any of its rays and of the reversed ray. The difference of the two azimuths at the active edge
may be optical: then a nearby ray that misses the edge is the axis of a screw motion. -/
def TwoMirrorOrbitCover : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        ∀ i, RegularTwoMirror (rows i).row →
          ∀ K ∈ carriers v L, Carries v L K (rows i).contact →
            ∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y))

end HearingTetrahedra.Wave.RowEvaluation
