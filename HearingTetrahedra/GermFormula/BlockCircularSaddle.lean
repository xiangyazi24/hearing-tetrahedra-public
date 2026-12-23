import HearingTetrahedra.GermFormula.BlockAngularNormalize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The normalization of the circular saddle

At inverse square-root scale `t` the phase is exactly a squared sinc.
Jordan's inequality gives one integrable Gaussian for the entire
expanding interval, including its remote endpoint. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set Filter MeasureTheory
open scoped Topology

def circularSaddle (m t x : ℝ) : ℝ :=
  if t*x ≤ π then exp (-x^2/2 * sinc (t*x/2)^2)*cos (m*t*x) else 0

private theorem sinc_phase {t : ℝ} (ht : 0<t) (x : ℝ) :
    (cos (t*x)-1)/t^2 = -x^2/2 * sinc (t*x/2)^2 := by
  by_cases hx : x=0
  · simp [hx]
  have hne : t*x/2 ≠ 0 := div_ne_zero (mul_ne_zero ht.ne' hx) (by norm_num)
  rw [sinc_of_ne_zero hne]
  have h := Real.sin_sq_eq_half_sub (t*x/2)
  rw [show 2*(t*x/2)=t*x by ring] at h
  field_simp [ht.ne',hx]; nlinarith

theorem circularSaddle_envelope (m : ℝ) {t x : ℝ} (ht : 0<t) (hx : 0<x) :
    ‖circularSaddle m t x‖ ≤ exp (-(2/π^2)*x^2) := by
  unfold circularSaddle
  split_ifs with h
  · have hw : 0<t*x/2 := by positivity
    have hJ := Real.mul_le_sin hw.le (by linarith : t*x/2≤π/2)
    have hB : 2/π ≤ sinc (t*x/2) := by rwa [sinc_of_ne_zero hw.ne',le_div_iff₀ hw]
    have hs := mul_self_le_mul_self (show (0:ℝ)≤2/π by positivity) hB
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    calc _ ≤ exp (-x^2/2*sinc (t*x/2)^2)*1 :=
                mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩) (exp_pos _).le
         _ ≤ _ := by
           rw [mul_one,exp_le_exp]
           have he : 2/π^2=(2/π)^2/2 := by field_simp
           rw [he]
           nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs)]
  · rw [norm_zero]
    exact (exp_pos _).le

theorem circularSaddle_converges (m : ℝ) :
    Tendsto (fun t:ℝ => ∫ x in Ioi (0:ℝ), circularSaddle m t x)
      (𝓝[>] 0) (𝓝 (sqrt (2*π)/2)) := by
  have hGauss : (∫ x in Ioi (0:ℝ), exp (-x^2/2))=sqrt (2*π)/2 := by
    have he : (fun x:ℝ => exp (-x^2/2)) = fun x:ℝ => exp (-(1/2 : ℝ)*x^2) := by
      ext x; congr 1; ring
    rw [he,integral_gaussian_Ioi,show π/(1/2:ℝ)=2*π by ring]
  rw [← hGauss]
  apply tendsto_integral_filter_of_dominated_convergence (fun x:ℝ => exp (-(2/π^2)*x^2))
  · exact .of_forall (fun t => (show Measurable (circularSaddle m t) by
      unfold circularSaddle; exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (by fun_prop) measurable_const).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    exact circularSaddle_envelope m ht hx
  · exact (integrable_exp_neg_mul_sq (b:=2/π^2) (by positivity)).integrableOn
  · refine ae_of_all _ (fun x => ?_)
    have hcut : ∀ᶠ t in 𝓝[>] (0:ℝ), t*x ≤ π := by
      have h0 : Tendsto (fun t:ℝ => t*x) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_mul_const x).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      exact h0.eventually (ge_mem_nhds pi_pos)
    have hf : Continuous (fun t:ℝ => exp (-x^2/2*sinc (t*x/2)^2)*cos (m*t*x)) := by fun_prop
    have h0 : Tendsto (fun t:ℝ => exp (-x^2/2*sinc (t*x/2)^2)*cos (m*t*x))
        (𝓝[>] 0) (𝓝 (exp (-x^2/2))) := by
      simpa using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [hcut] with t ht
    exact (if_pos ht).symm

theorem circularSaddle_integral (m : ℝ) {t : ℝ} (ht : 0<t) :
    (∫ x in Ioi (0:ℝ), circularSaddle m t x) =
    (exp (-(1/t^2))/t) * ∫ v in 0..π, exp ((1/t^2)*cos v)*cos (m*v) := by
  let f := fun x:ℝ => exp (-x^2/2*sinc (t*x/2)^2)*cos (m*t*x)
  have hc : ∀ x:ℝ, circularSaddle m t x = (Iic (π/t)).indicator f x := by
    intro x; unfold circularSaddle
    by_cases h : t*x ≤ π
    · have h' : x≤π/t := (le_div_iff₀ ht).mpr (by linarith [mul_comm t x])
      rw [if_pos h,Set.indicator_of_mem (show x ∈ Iic (π/t) from h')]
    · have h' : ¬ x≤π/t := fun h' => h (by simpa [mul_comm] using (le_div_iff₀ ht).mp h')
      rw [if_neg h,Set.indicator_of_notMem (show x ∉ Iic (π/t) from h')]
  simp_rw [hc]
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic,← intervalIntegral.integral_of_le (div_nonneg pi_pos.le ht.le)]
  let F := fun v:ℝ => exp ((1/t^2)*cos v)*cos (m*v)
  have he (x:ℝ) : f x = exp (-(1/t^2)) * F (t*x) := by
    dsimp [f,F]
    rw [← sinc_phase ht x, ← mul_assoc,← exp_add]
    congr 2 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left F ht.ne']
  simp [F,ht.ne',smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  try rw [show t*(π*t⁻¹) = π by field_simp]

end HearingTetrahedra.GermFormula.BlockAmplitude
