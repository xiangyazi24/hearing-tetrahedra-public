import HearingTetrahedra.Wave.LocalModel.HankelWeber
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Extending the radial Hankel test transform

The analytic input is a damped quadratic identity on a dense core. The
extension below proves surjectivity from symmetry, rather than identifying
an isometry into an unspecified closed range.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.LocalModel

/-- The physical and spectral radial spaces use the same positive radial
measure. No factor of two is introduced at zero. -/
def hankelRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal r)

/-- Recover the undamped integrability from integrable Gaussian dampings
and their finite limit. This avoids assuming the Hankel transform is in
L² in order to prove the isometry. -/
theorem hankel_energy_of_damped_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (r b : α → ℝ) (hb : Measurable b)
    (hb0 : ∀ x, 0 ≤ b x) (u : ℕ → ℝ) (hu : Antitone u)
    (h0 : Tendsto u atTop (𝓝 0))
    (hi : ∀ j, Integrable (fun x => Real.exp (-(u j * (r x)^2)) * b x) μ)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : Tendsto (fun j => ∫ x, Real.exp (-(u j * (r x)^2)) * b x ∂μ) atTop (𝓝 c)) :
    Integrable b μ ∧ ∫ x, b x ∂μ = c := by
  let f := fun j x => Real.exp (-(u j * (r x)^2)) * b x
  have hf (j : ℕ) : ∀ x, 0 ≤ f j x := fun x => mul_nonneg (Real.exp_pos _).le (hb0 x)
  have hm : ∀ x, Monotone (fun j => ENNReal.ofReal (f j x)) := by
    intro x i j hij
    apply ENNReal.ofReal_le_ofReal
    dsimp [f]
    apply mul_le_mul_of_nonneg_right _ (hb0 x)
    exact Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (hu hij) (sq_nonneg _)))
  have hp (x : α) : Tendsto (fun j => f j x) atTop (𝓝 (b x)) := by
    have hup : Tendsto (fun j => -(u j * (r x)^2)) atTop (𝓝 0) := by
      simpa using (h0.mul_const ((r x)^2)).neg
    simpa [f] using ((Real.continuous_exp.continuousAt.tendsto.comp hup).mul_const (b x))
  have h₁ :
      Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (f j x) ∂μ)
        atTop (𝓝 (∫⁻ x, ENNReal.ofReal (b x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun j => (hi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (.of_forall hm)
      (.of_forall fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hp x))
  have h₂ :
      Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (f j x) ∂μ)
        atTop (𝓝 (ENNReal.ofReal c)) := by
    have he (j : ℕ) : (∫⁻ x, ENNReal.ofReal (f j x) ∂μ) =
        ENNReal.ofReal (∫ x, f j x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hf j))).symm
    simp only [he]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  have he := tendsto_nhds_unique h₁ h₂
  have hib : Integrable b μ :=
    (lintegral_ofReal_ne_top_iff_integrable hb.aestronglyMeasurable
      (.of_forall hb0)).mp (he.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hib, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hb0) hc0).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hib (.of_forall hb0)).trans he

end HearingTetrahedra.Wave.LocalModel
