import HearingTetrahedra.GermFormula.BlockKernelPeriods
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Angular folding tested against a single sine


The variable of each half-cell is translated before recombination.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real MeasureTheory Set

/-- The odd sine coefficient vanishes on the symmetric angular cell. -/
theorem even_angular_sine_zero {H : ℝ → ℝ} (he : ∀ x, H (-x)=H x)
    (m th : ℝ) (hi : ∀ a b, IntervalIntegrable (fun v => H v*sin (m*v)) volume a b) :
    (∫ v in -th..th, H v*sin (m*v))=0 := by
  let f := fun v : ℝ => H v*sin (m*v)
  have hn : (fun v => f (-v)) = fun v => - f v := by
    funext v
    simp [f,he,show m*(-v)=-(m*v) by ring]
  have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=th) f
  rw [hn,intervalIntegral.integral_neg,neg_zero] at hh
  change (∫ v in -th..th, f v)=0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-th) 0) (hi 0 th),← hh]
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
