import HearingTetrahedra.GermFormula.BlockOpticalHeat
import HearingTetrahedra.GermFormula.PlanarShellLimit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the explicit optical heat representative

The pole integral is measurable jointly in its Bessel argument and pole gap. Composition with
the two signed angular phases gives measurability of the full planar crossing density on the
four-coordinate shell.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set

/-- The full hyperbolic pole integral is jointly measurable in its two
parameters. -/
theorem opticalPoleIntegral_measurable (nu : ℝ) :
    Measurable (fun z : ℝ × ℝ => opticalPoleIntegral nu z.1 z.2) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    exp (-z.1.1*(cosh z.2-1))/(z.1.2+(cosh (nu*z.2)-1))
  have hf : Measurable f := by unfold f; fun_prop
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The sum of the two signed pole integrals is jointly measurable. -/
theorem opticalPairIntegral_measurable (nu : ℝ) :
    Measurable (fun z : ℝ × ℝ => opticalPairIntegral nu z.1 z.2) := by
  have h := opticalPoleIntegral_measurable nu
  have hp := h.comp (show Measurable (fun z : ℝ × ℝ =>
      (z.1,1-cos (nu*(π+z.2)))) by fun_prop)
  have hm := h.comp (show Measurable (fun z : ℝ × ℝ =>
      (z.1,1-cos (nu*(π-z.2)))) by fun_prop)
  unfold opticalPairIntegral
  fun_prop

/-- The explicit image-subtracted heat representative is measurable in both
radii and both angular coordinates. -/
theorem opticalCrossingHeat_measurable (nu : ℝ) (n : ℕ) :
    Measurable (fun z : ShellPoint => opticalCrossingHeat nu n z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have h := opticalPairIntegral_measurable nu
  have hp := h.comp (show Measurable (fun z : ShellPoint =>
      (z.1*z.2.1/(2*(n:ℝ)),z.2.2.1+z.2.2.2)) by fun_prop)
  have hm := h.comp (show Measurable (fun z : ShellPoint =>
      (z.1*z.2.1/(2*(n:ℝ)),z.2.2.1-z.2.2.2)) by fun_prop)
  unfold opticalCrossingHeat
  dsimp only
  fun_prop

end HearingTetrahedra.GermFormula.BlockAmplitude
