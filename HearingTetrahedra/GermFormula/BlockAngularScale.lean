import HearingTetrahedra.GermFormula.BlockCircularSaddle
import HearingTetrahedra.GermFormula.BlockAngularEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The angular coefficient on the positive real ray -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set Filter MeasureTheory
open scoped Topology

def angularScaled (m z : ℝ) := sqrt z * exp (-z) * angularCoefficient m z

private theorem angularScaled_exact (m:ℝ) {z:ℝ} (hz:0<z) :
    angularScaled m z =
      (∫ x in Ioi (0:ℝ), circularSaddle m (sqrt z)⁻¹ x) -
      sin (π*m)*(sqrt z*exp (-z))*hypCoef m 0 z := by
  have hr := sqrt_pos.mpr hz
  have eqn : 1/((sqrt z)⁻¹)^2=z := by rw [inv_pow,one_div,inv_inv,sq_sqrt hz.le]
  rw [circularSaddle_integral m (inv_pos.mpr hr),eqn]
  simp [angularScaled,angularCoefficient,hypCoef,hypTerm,div_eq_mul_inv]; ring

private theorem scaled_is_le_one {z:ℝ} (hz:0≤z) : sqrt z * exp (-z)≤1 := by
  have h : sqrt z ≤ exp z := by
    nlinarith [sq_sqrt hz,sq_nonneg (sqrt z-1),add_one_le_exp z]
  calc _ ≤ exp z*exp (-z) := mul_le_mul_of_nonneg_right h (exp_pos _).le
       _ = _ := by rw [← exp_add,add_neg_cancel,exp_zero]

theorem angularScaled_bound {m:ℝ} (hm:0 < m) :
    ∃ B:ℝ, 0≤B ∧ ∀ z:ℝ, 0<z → |angularScaled m z|≤B := by
  let G := fun x:ℝ => exp (-(2/π^2)*x^2)
  have hG : IntegrableOn G (Ioi 0) := (integrable_exp_neg_mul_sq (b:=2/π^2) (by positivity)).integrableOn
  refine ⟨(∫ x in Ioi 0,G x)+1/m,add_nonneg (integral_nonneg (fun _ => (exp_pos _).le))
    (one_div_nonneg.mpr hm.le),?_⟩
  intro z hz
  have ht : 0<(sqrt z)⁻¹ := inv_pos.mpr (sqrt_pos.mpr hz)
  have hC : |∫ x in Ioi (0:ℝ), circularSaddle m (sqrt z)⁻¹ x| ≤ ∫ x in Ioi 0,G x := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hG
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    exact circularSaddle_envelope m ht hx
  have h0 : 0≤hypCoef m 0 z := by
    unfold hypCoef; apply integral_nonneg; intro x
    change 0 ≤ (-cosh x)^0 * exp (-(z*cosh x+m*x))
    rw [pow_zero,one_mul]; exact (exp_pos _).le
  have h1 : hypCoef m 0 z≤1/m := by simpa [hypCoef,hypTerm] using angularHyperbolic_bound hm hz.le
  have hB : |sin (π*m)*(sqrt z*exp (-z))*hypCoef m 0 z|≤1/m := by
    rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)]
    simpa using mul_le_mul
      (mul_le_mul (abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩) (scaled_is_le_one hz.le)
        (by positivity) zero_le_one) h1 h0 (by positivity)
  rw [angularScaled_exact m hz]
  exact (abs_sub _ _).trans (add_le_add hC hB)

theorem angularScaled_atTop {m:ℝ} (hm:0 < m) :
    Tendsto (angularScaled m) atTop (𝓝 (sqrt (2*π)/2)) := by
  have ht : Tendsto (fun z:ℝ => (sqrt z)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_sqrt_atTop
  have hC := (circularSaddle_converges m).comp ht
  have hr : Tendsto (fun z:ℝ => sqrt z*exp (-z)) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2:ℝ) 1 one_pos
  have hH : Tendsto (fun z:ℝ => (sqrt z*exp (-z))*hypCoef m 0 z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hr.mul_const (1/m))
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with z hz
    have h0 : 0≤hypCoef m 0 z := by
      unfold hypCoef; apply integral_nonneg; intro u
      change 0 ≤ (-cosh u)^0 * exp (-(z*cosh u+m*u))
      rw [pow_zero,one_mul]; exact (exp_pos _).le
    have h1 : hypCoef m 0 z≤1/m := by simpa [hypCoef,hypTerm] using angularHyperbolic_bound hm hz.le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h0)]
    simpa only [one_div] using mul_le_mul_of_nonneg_left h1
      (show 0 ≤ sqrt z*exp (-z) by positivity)
  have hlim := hC.sub (hH.const_mul (sin (π*m)))
  simp only [mul_zero,sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with z hz
  rw [angularScaled_exact m hz]
  dsimp [Function.comp_def]
  ring

theorem angularScaled_measurable (m:ℝ) : Measurable (angularScaled m) := by
  unfold angularScaled angularCoefficient
  simp only [intervalIntegral.integral_of_le pi_pos.le]
  have h1 : Measurable (fun z : ℝ => ∫ v in Ioc (0:ℝ) π, exp (z*cos v)*cos (m*v)) :=
    (StronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) π))
      (f := fun p : ℝ×ℝ => exp (p.1*cos p.2)*cos (m*p.2))
      (Continuous.stronglyMeasurable (by fun_prop))).measurable
  have h2 : Measurable (fun z : ℝ => ∫ u in Ioi (0:ℝ), exp (-(z*cosh u+m*u))) :=
    (StronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))
      (f := fun p : ℝ×ℝ => exp (-(p.1*cosh p.2+m*p.2)))
      (Continuous.stronglyMeasurable (by fun_prop))).measurable
  exact (by fun_prop : Measurable (fun z : ℝ => sqrt z*exp (-z))).mul (h1.sub (h2.const_mul _))

end HearingTetrahedra.GermFormula.BlockAmplitude
