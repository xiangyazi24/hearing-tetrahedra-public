import HearingTetrahedra.ContactTypes.Certificates
import HearingTetrahedra.CumulativeOrders.AltitudeOrders

/-!
# Positive slack for computed strict winners

The attained-minimum radius test.
-/

namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths

/-- The exact optimizer array, not a hypothesized classification, supplies all data
required by the strict-slack lemma, including nonwinning radii. -/
theorem Interior.toMaxCount {v : Face → Point} {m : ℕ} (h : Interior v m) :
    CumulativeOrders.AltitudeOrders.ShapeStrictMaxCount v m := by
  classical
  refine ⟨fun k => (certificate v k).radius, winners v,
    fun k => (certificate v k).minimum, h.1, ?_, ?_⟩
  · intro k
    simp [winners]
  · intro k hk
    exact ⟨_, (certificate v k).positive (h.2 k hk)⟩

end HearingTetrahedra.ContactTypes
