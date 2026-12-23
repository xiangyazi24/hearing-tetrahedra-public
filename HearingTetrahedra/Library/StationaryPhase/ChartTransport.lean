import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transport through a smooth local chart

The absolute Jacobian transports a Bochner integral through a partial homeomorphism. An
indicator extension makes the transported integrand zero outside the chart target, giving a
global integral identity. This is the change-of-variables step for Morse amplitudes.
-/

noncomputable section

open Set Function MeasureTheory

namespace HearingTetrahedra.StationaryPhase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An integrand transported with the absolute Jacobian and extended by zero
outside the target of the chart. -/
def transportedIntegrand (c : OpenPartialHomeomorph E E)
    (D : E → E →L[ℝ] E) (a : E → ℂ) (y : E) : ℂ := by
  classical
  exact if y ∈ c.target then |(D y).det| • a (c.symm y) else 0

/-- The global integral of a function supported in a chart source equals the
integral of its absolute-Jacobian transport over the whole target space. -/
theorem integral_transportedIntegrand (c : OpenPartialHomeomorph E E)
    {D : E → E →L[ℝ] E} (hD : ∀ y ∈ c.target, HasFDerivAt c.symm (D y) y)
    {a : E → ℂ} (ha : tsupport a ⊆ c.source) :
    (∫ x, a x) = ∫ y, transportedIntegrand c D a y := by
  have h := integral_target_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := c.symm) (f' := D) hD a
  simp only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] at h
  have hzeroA : ∀ x, x ∉ c.source → a x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hxt => hx (ha hxt))
  have hzeroT : ∀ y, y ∉ c.target → transportedIntegrand c D a y = 0 := fun y hy => by
    simp [transportedIntegrand, hy]
  calc
    (∫ x, a x) = ∫ x in c.source, a x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroA).symm
    _ = ∫ y in c.target, |(D y).det| • a (c.symm y) := h
    _ = ∫ y in c.target, transportedIntegrand c D a y := by
      apply setIntegral_congr_fun c.open_target.measurableSet
      intro y hy
      simp [transportedIntegrand, hy]
    _ = ∫ y, transportedIntegrand c D a y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroT

end HearingTetrahedra.StationaryPhase
