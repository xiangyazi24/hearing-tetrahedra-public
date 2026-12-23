import HearingTetrahedra.Wave.OrbitCover.AltitudeCoverFamily
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import HearingTetrahedra.Wave.RowEvaluation.OrbitCoverStatements

/-!
# Altitude orbit and band cover statements

The geometric construction selects the parameter interval from the product chart and its
width ties. The isolated conclusion is a single shift orbit; the attached cases instead require
one directed axial section of the entire parameterized carrier.
-/

noncomputable section

open Set Function
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

/-- A shifted representative has exactly the same set of shifts. -/
theorem range_timeShift_eq_of_shift (y : Path) (c : ℝ) :
    range (timeShift (timeShift y c)) = range (timeShift y) := by
  ext z
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d + c, (timeShift_timeShift y c d).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨d - c, ?_⟩
    rw [timeShift_timeShift, sub_add_cancel]

end HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

open Wave.OrbitCover

end HearingTetrahedra.Wave.RowEvaluation
