import HearingTetrahedra.GermFormula.BlockAngularGreen
import HearingTetrahedra.GermFormula.BlockBesselMonomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Scalar regular-mode normalization for the optical window

The remaining special-function identity has no path or kernel variables.
Its normalization is exactly DLMF 10.32.4 at real positive argument.
The singular endpoint lies outside the ODE domain; vanishing of the
weighted Wronskian at zero, not a fictitious initial value at zero,
is the correct uniqueness test. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Filter Set MeasureTheory Real
open scoped Topology

/-- The two concrete integrals, without a hidden Bessel convention. -/
def angularCoefficient (m z : ℝ) :=
  (∫ v in 0..π, exp (z*cos v)*cos (m*v)) -
    sin (π*m)*(∫ u in Ioi (0:ℝ), exp (-(z*cosh u+m*u)))

/-- The precise positive radial series used in the Gaussian moment
calculation. -/
def regularCoefficient (m z : ℝ) :=
  (z/2)^m * ∑' j : ℕ, ((z/2)^2)^j / ((j.factorial:ℝ)*radialWeight m j)

/-- The Schläfli normalization for the modes in a strict window.
Other folding, path-law, and angular integration steps are separate. -/
def BlockAngularCoefficientIdentity : Prop :=
  ∀ m z : ℝ, 1 < m → 0 < z → angularCoefficient m z = π * regularCoefficient m z

theorem angularHyperbolic_integrable {m z : ℝ} (hm : 0 < m) (hz : 0≤z) :
    IntegrableOn (fun u:ℝ => exp (-(z*cosh u+m*u))) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).mono'
    (by fun_prop : AEStronglyMeasurable _ _)
  filter_upwards with u
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg hz (cosh_pos u).le]

/-- The hyperbolic mass is uniformly bounded at the singular endpoint. -/
theorem angularHyperbolic_bound {m z : ℝ} (hm : 0 < m) (hz : 0≤z) :
    (∫ u in Ioi (0:ℝ), exp (-(z*cosh u+m*u))) ≤ 1/m := by
  calc _ ≤ ∫ u in Ioi (0:ℝ), exp ((-m)*u) := by
            apply integral_mono (angularHyperbolic_integrable hm hz)
              (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0)
            intro u
            apply exp_le_exp.mpr
            nlinarith [mul_nonneg hz (cosh_pos u).le]
       _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hm)]; simp

/-- The two integrals cancel exactly at zero. This single value is not
used as a uniqueness criterion for a singular ODE. -/
theorem angularCoefficient_zero {m : ℝ} (hm : 0 < m) :
    angularCoefficient m 0 = 0 := by
  have h (v : ℝ) : HasDerivAt (fun x:ℝ => sin (m*x)/m) (cos (m*v)) v := by
    refine HasDerivAt.congr_deriv (f := fun x:ℝ => sin (m*x)/m)
      (((hasDerivAt_id v).const_mul m).sin.div_const m) ?_
    simp only [id_eq]
    field_simp [hm.ne']
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun v _ => h v)
    ((show Continuous (fun v:ℝ => cos (m*v)) by fun_prop).intervalIntegrable _ _)
  unfold angularCoefficient
  simp only [zero_mul,exp_zero,one_mul,zero_add,← neg_mul]
  rw [hi,integral_exp_mul_Ioi (neg_lt_zero.mpr hm)]
  simp [mul_comm m π]; ring

/-- Weighted first-order system on the open radial ray. -/
def RadialModeEquation (m : ℝ) (y j : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt y (j x) x ∧
    HasDerivAt j (((x^2+m^2)*y x-x*j x)/x^2) x

end HearingTetrahedra.GermFormula.BlockAmplitude
