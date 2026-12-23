import HearingTetrahedra.Wave.LocalModel.HankelUnitary
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # The compact diagonal limit in the Weber-to-Hankel argument -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace HearingTetrahedra.Wave.LocalModel

/-- Unit mass Gaussian in the rescaled integration variable. -/
def hankelGaussian (x : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-x^2)

/-- The rescaled Gaussian is nonnegative. -/
theorem hankelGaussian_nonneg (x : ℝ) : 0 ≤ hankelGaussian x := by
  unfold hankelGaussian
  positivity

/-- The rescaled Gaussian is integrable. -/
theorem hankelGaussian_integrable : Integrable hankelGaussian := by
  unfold hankelGaussian
  have h := integrable_exp_neg_mul_sq (show 0 < (1 : ℝ) by norm_num)
  simp only [neg_mul, one_mul] at h
  exact h.const_mul _

/-- Weber's conjugated Gaussian has total mass one. -/
theorem integral_hankelGaussian : ∫ t, hankelGaussian t = 1 := by
  have h : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
    simpa using (integral_gaussian (1 : ℝ))
  unfold hankelGaussian
  rw [integral_const_mul, h]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'

/-- The full paired approximate identity in the rescaled coordinates
(s=r+delta t). Bounded continuity of the second test suffices; the first
test need only be integrable. -/
theorem tendsto_hankel_gaussian_pair {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    {F G : ℝ → ℂ} (hF : Continuous F) (hG : Integrable G)
    (B : ℝ) (hB : ∀ r, ‖F r‖ ≤ B) :
    Tendsto (fun j => ∫ p : ℝ × ℝ,
      G p.1 * F (p.1 + δ j * p.2) * (hankelGaussian p.2 : ℂ)) l
      (𝓝 (∫ r, G r * F r)) := by
  let major := fun p : ℝ × ℝ => B * (‖G p.1‖ * hankelGaussian p.2)
  have hm : Integrable major := (hG.norm.mul_prod hankelGaussian_integrable).const_mul B
  have hg : ∫ t, (hankelGaussian t : ℂ) = 1 := by
    rw [integral_complex_ofReal, integral_hankelGaussian, Complex.ofReal_one]
  have hFG : Integrable (fun r => G r * F r) := hG.mul_bdd hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)
  have hz :
      (∫ p : ℝ × ℝ, G p.1 * F p.1 * (hankelGaussian p.2 : ℂ)) =
        ∫ r, G r * F r := by
    have hi := hFG.mul_prod (hankelGaussian_integrable.ofReal : Integrable
      (fun t => (hankelGaussian t : ℂ)))
    rw [Measure.volume_eq_prod]
    rw [integral_prod _ hi]
    simp_rw [integral_const_mul, hg, mul_one]
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence major
  · exact .of_forall fun j =>
      (hG.aestronglyMeasurable.comp_fst.mul
        (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
          p.1 + δ j * p.2)).aestronglyMeasurable).mul
        ((hankelGaussian_integrable.ofReal : Integrable
          (fun t => (hankelGaussian t : ℂ))).aestronglyMeasurable.comp_snd)
  · exact .of_forall fun j => .of_forall fun p => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hankelGaussian_nonneg _)]
      dsimp [major]
      calc
        _ ≤ (‖G p.1‖ * B) * hankelGaussian p.2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (hankelGaussian_nonneg _)
        _ = _ := by ring
  · exact hm
  · exact .of_forall fun p => by
      have hz' : Tendsto (fun j => p.1 + δ j * p.2) l (𝓝 p.1) := by
        simpa using tendsto_const_nhds.add (hδ.mul_const p.2)
      exact (tendsto_const_nhds.mul
        (hF.continuousAt.tendsto.comp hz')).mul tendsto_const_nhds

end HearingTetrahedra.Wave.LocalModel
