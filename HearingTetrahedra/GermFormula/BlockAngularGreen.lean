import HearingTetrahedra.GermFormula.BlockKernelPeriods
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The boundary terms in the angular Schläfli coefficient

This is a scalar statement for every positive real order, not only for
integer orders. Each angular part has a nonzero boundary defect before
combination. The combined defect in the truncated modified Bessel
equation is computed exactly and tends to zero. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set Filter MeasureTheory
open scoped Topology

/-- Flux on the circular part of the angular coefficient. -/
def circularFlux (m z v : ℝ) :=
  exp (z*cos v)*(z*sin v*cos (m*v)-m*sin (m*v))

/-- The modified Bessel operator acting on the circular integrand. -/
def circularResidual (m z v : ℝ) :=
  exp (z*cos v)*cos (m*v)*(z^2*(cos v^2-1)+z*cos v-m^2)

/-- Flux on the noncompact hyperbolic part of the coefficient. -/
def hyperbolicFlux (m z u : ℝ) :=
  exp (-(z*cosh u+m*u))*(m-z*sinh u)

/-- The modified Bessel operator acting on the hyperbolic integrand. -/
def hyperbolicResidual (m z u : ℝ) :=
  exp (-(z*cosh u+m*u))*((z*sinh u)^2-z*cosh u-m^2)

theorem circularFlux_hasDerivAt (m z v : ℝ) :
    HasDerivAt (circularFlux m z) (circularResidual m z v) v := by
  have he := ((Real.hasDerivAt_cos v).const_mul z).exp
  have hv := (hasDerivAt_id v).const_mul m
  have hf := he.mul ((((Real.hasDerivAt_sin v).const_mul z).mul hv.cos).sub
    (hv.sin.const_mul m))
  unfold circularFlux circularResidual
  refine hf.congr_deriv ?_
  simp only [Pi.mul_apply,Pi.sub_apply,id_eq]
  rw [show cos v^2-1 = -(sin v^2) by linarith [Real.sin_sq_add_cos_sq v]]
  ring

theorem hyperbolicFlux_hasDerivAt (m z u : ℝ) :
    HasDerivAt (hyperbolicFlux m z) (hyperbolicResidual m z u) u := by
  have he := ((((Real.hasDerivAt_cosh u).const_mul z).add
    ((hasDerivAt_id u).const_mul m)).neg).exp
  have hf := he.mul (((Real.hasDerivAt_sinh u).const_mul z).const_sub m)
  unfold hyperbolicFlux hyperbolicResidual
  refine hf.congr_deriv ?_
  simp only [Pi.add_apply,Pi.neg_apply,id_eq]
  ring

/-- The cancellation is exact even before sending the far cut to infinity. -/
theorem angularResidual_truncated (m z R : ℝ) :
    (∫ v in 0..π, circularResidual m z v) -
        sin (π*m)*(∫ u in 0..R, hyperbolicResidual m z u)
      = -sin (π*m)*hyperbolicFlux m z R := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=π) (fun x _ => circularFlux_hasDerivAt m z x)
    ((show Continuous (circularResidual m z) by unfold circularResidual; fun_prop).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=R) (fun x _ => hyperbolicFlux_hasDerivAt m z x)
    ((show Continuous (hyperbolicResidual m z) by unfold hyperbolicResidual; fun_prop).intervalIntegrable _ _)
  rw [h1,h2]
  have hz0 : hyperbolicFlux m z 0=exp (-z)*m := by simp [hyperbolicFlux]
  rw [hz0]
  simp [circularFlux,mul_comm m π]; ring

/-- A uniform exponentially small bound on the far flux. The factor
`z sinh u` is absorbed by `exp (-z cosh u)`, not by the order. -/
theorem hyperbolicFlux_bound {m z : ℝ} (hm : 0 ≤ m) (hz : 0≤z) (u : ℝ) :
    ‖hyperbolicFlux m z u‖ ≤ (m+1)*exp (-(m*u)) := by
  let x := z*cosh u
  have hx : 0≤x := mul_nonneg hz (cosh_pos u).le
  have hsz : |z*sinh u| ≤ x := by
    rw [abs_mul,abs_of_nonneg hz]
    apply mul_le_mul_of_nonneg_left _ hz
    exact abs_le.mpr ⟨by linarith [Real.cosh_add_sinh u,exp_pos u],(sinh_lt_cosh u).le⟩
  have ha := (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_nonneg hm)) hsz)
  have hE : exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxE : exp (-x)*x ≤ 1 := by
    calc
      _ ≤ exp (-x)*exp x := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp x]) (exp_pos _).le
      _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have hmE := mul_le_mul_of_nonneg_right hE hm
  have hb : exp (-x)*|m-z*sinh u| ≤ m+1 := by
    calc _ ≤ exp (-x)*(m+x) := mul_le_mul_of_nonneg_left ha (exp_pos _).le
         _ ≤ m+1 := by nlinarith
  have he : -(z*cosh u+m*u) = -x+ -(m*u) := by dsimp [x]; ring
  unfold hyperbolicFlux
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),he,exp_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

/-- Integrating the angular residual yields zero, including for every
noninteger radial order that occurs for an obtuse wedge. -/
theorem angularResidual_tendsto_zero {m z : ℝ} (hm : 0 < m) (hz : 0≤z) :
    Tendsto (fun R:ℝ => (∫ v in 0..π, circularResidual m z v) -
      sin (π*m)*(∫ u in 0..R, hyperbolicResidual m z u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R:ℝ => exp (-(m*R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hm tendsto_id)
  have hF : Tendsto (hyperbolicFlux m z) atTop (𝓝 0) :=
    squeeze_zero_norm (hyperbolicFlux_bound hm.le hz) (by simpa using ht.const_mul (m+1))
  simp_rw [angularResidual_truncated]
  simpa using hF.const_mul (-sin (π*m))

end HearingTetrahedra.GermFormula.BlockAmplitude
