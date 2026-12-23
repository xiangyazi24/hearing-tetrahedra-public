import HearingTetrahedra.GermFormula.BlockKernelPeriods
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # A uniform integrated pole estimate at every angular phase

The angular numerator removes the nonintegrable inverse square at the
corner of the two variables. Integrating the absolute value first in the
hyperbolic variable yields a uniform bound even as the phase approaches
a pole. It is sufficient for both Fubini and local square integrability.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory

theorem cosh_ge_quadratic (u : ℝ) : 1+u^2/2 ≤ cosh u := by
  have h := (hasSum_cosh u).summable.sum_le_tsum (Finset.range 2)
    (fun k _ => by rw [pow_mul]; positivity)
  rw [← cosh_eq_tsum] at h
  simpa [Finset.sum_range_succ] using h

/-- The uniform pointwise Cauchy majorant. The phase is not required to
stay in a compact subset away from optical values. -/
theorem angularPole_cauchy {nu a u : ℝ} (hn : 0<nu) (hs : 0< |sin (a/2)|) :
    |sin a|/(cosh (nu*u)-cos a) ≤
      (1/|sin (a/2)|) * (1+(nu/(2*|sin (a/2)|)*u)^2)⁻¹ := by
  let s := |sin (a/2)|
  have hcos : 1-cos a=2*s^2 := by
    dsimp only [s]
    rw [sq_abs]
    conv_lhs => rw [show a=2*(a/2) by ring,cos_two_mul]
    linear_combination (-2:ℝ) * sin_sq_add_cos_sq (a/2)
  have hden : 2*s^2+(nu*u)^2/2 ≤ cosh (nu*u)-cos a := by
    linarith [cosh_ge_quadratic (nu*u)]
  have hdp : 0 < 2*s^2+(nu*u)^2/2 := by positivity
  have hsin : |sin a| ≤ 2*s := by
    rw [show a=2*(a/2) by ring,sin_two_mul,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  calc
    _ ≤ 2*s/(cosh (nu*u)-cos a) :=
      div_le_div_of_nonneg_right hsin (hdp.trans_le hden).le
    _ ≤ 2*s/(2*s^2+(nu*u)^2/2) :=
      div_le_div_of_nonneg_left (by positivity) hdp hden
    _ = _ := by
      change 2*s/(2*s^2+(nu*u)^2/2)=1/s*(1+(nu/(2*s)*u)^2)⁻¹
      field_simp [hs.ne', hdp.ne', show 1+(nu/(2*s)*u)^2 ≠ 0 by positivity]
      have hs0 : s ≠ 0 := hs.ne'
      have hD : s^2*4+nu^2*u^2 ≠ 0 := by
        have : 0 < s := hs
        positivity
      field_simp

/-- The signed full-line pole integrand including the decaying
hyperbolic exponential. -/
def angularSignedPole (nu z a u : ℝ) : ℝ :=
    exp (-z*cosh u)*sin a/(cosh (nu*u)-cos a)

/-- The absolute signed integrand is integrable on the whole line and
its total norm is at most 2π exp(-z)/ν, uniformly in the phase. -/
theorem angularSignedPole_bound {nu z : ℝ} (hn : 0<nu) (hz : 0≤z) (a : ℝ) :
    Integrable (angularSignedPole nu z a) ∧
      (∫ u, ‖angularSignedPole nu z a u‖) ≤ 2*π*exp (-z)/nu := by
  by_cases hs : |sin (a/2)|=0
  · have hsin : sin (a/2)=0 := abs_eq_zero.mp hs
    have he : sin a=0 := by rw [show a=2*(a/2) by ring,sin_two_mul,hsin]; ring
    have h0 : angularSignedPole nu z a = fun _ => 0 := by
      funext u
      simp [angularSignedPole,he]
    rw [h0]
    refine ⟨integrable_zero _ _ _,?_⟩
    simp only [norm_zero,integral_zero]
    positivity
  · let s := |sin (a/2)|
    have hs' : 0<s := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs)
    let b := nu/(2*s)
    let c := exp (-z)/s
    have hb : 0<b := by positivity
    let major := fun u:ℝ => c*(1+(b*u)^2)⁻¹
    have hi : Integrable major :=
      (integrable_inv_one_add_sq.comp_mul_left' hb.ne').const_mul c
    have hbound (u:ℝ) : ‖angularSignedPole nu z a u‖ ≤ major u := by
      have hd : 0<cosh (nu*u)-cos a := by
        have hh : 1-cos a=2*s^2 := by
          dsimp only [s]
          rw [sq_abs]
          conv_lhs => rw [show a=2*(a/2) by ring,cos_two_mul]
          linear_combination (-2:ℝ) * sin_sq_add_cos_sq (a/2)
        linarith [one_le_cosh (nu*u),sq_pos_of_pos hs']
      have hex : exp (-z*cosh u) ≤ exp (-z) := by
        apply exp_le_exp.mpr
        nlinarith [mul_nonneg hz (sub_nonneg.mpr (one_le_cosh u))]
      rw [angularSignedPole,Real.norm_eq_abs,abs_div,abs_mul,
        abs_of_nonneg (exp_pos _).le,abs_of_nonneg hd.le]
      calc
        _ = exp (-z*cosh u)*(|sin a|/(cosh (nu*u)-cos a)) := by ring
        _ ≤ exp (-z) * ((1/s)*(1+(b*u)^2)⁻¹) :=
          mul_le_mul hex (angularPole_cauchy hn hs') (by positivity) (exp_pos _).le
        _ = major u := by dsimp [major,c]; ring
    have hf : Integrable (angularSignedPole nu z a) :=
      hi.mono' (by
        unfold angularSignedPole
        exact (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall hbound)
    refine ⟨hf,?_⟩
    calc
      _ ≤ ∫ u, major u := integral_mono hf.norm hi hbound
      _ = _ := by
        rw [show major=(fun u : ℝ => c*(1+(b*u)^2)⁻¹) from rfl,
            integral_const_mul,Measure.integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹) b,
            integral_univ_inv_one_add_sq,abs_of_pos (inv_pos.mpr hb),smul_eq_mul]
        dsimp [c,b]
        field_simp [hs'.ne',hn.ne']

end HearingTetrahedra.GermFormula.BlockAmplitude
