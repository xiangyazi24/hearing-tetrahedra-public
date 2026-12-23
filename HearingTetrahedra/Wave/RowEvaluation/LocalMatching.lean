import HearingTetrahedra.Wave.RowEvaluation.PlateauMatching

/-!
# Matching near one stationary frequency

The phase and the amplitude of a superposition of plane waves are smooth near one frequency,
where the phase has no first order term in the frequency difference. If the aperture is one on a
ball, a sufficiently small frequency cutoff gives exact matching to every order.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A cutoff supported in an open set where `f` is smooth makes the product smooth. -/
theorem contDiff_mul_of_support {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing F] [NormedAlgebra ℝ F] {b f : E → F} {O : Set E} (hO : IsOpen O)
    (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ fun z => b z * f z := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport b
  · exact hb.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds (hs hz)))
  · have h0 : (fun z => b z * f z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U] [FiniteDimensional ℝ U]
  (μ : Measure U) [IsFiniteMeasureOnCompacts μ]

end HearingTetrahedra.Wave.RowEvaluation
