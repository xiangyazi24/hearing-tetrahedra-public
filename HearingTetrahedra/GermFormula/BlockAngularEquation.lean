import HearingTetrahedra.GermFormula.BlockAngularJets
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The ODE and the regular endpoint of the angular Schläfli coefficient -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set Filter MeasureTheory
open scoped Topology

private def jetResidual (z m : ℝ) (f : ℕ → ℝ) :=
  z^2*f 2 + z*f 1 - (z^2+m^2)*f 0

private theorem integral_jetResidual {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (z m : ℝ) (f : ℕ → X → ℝ) (hf : ∀ j, Integrable (f j) mu) :
    Integrable (fun v => jetResidual z m (fun j => f j v)) mu ∧
    (∫ v, jetResidual z m (fun j => f j v) ∂mu) =
      jetResidual z m (fun j => ∫ v, f j v ∂mu) := by
  have h1 := (hf 2).const_mul (z^2)
  have h2 := (hf 1).const_mul z
  have h3 := (hf 0).const_mul (z^2+m^2)
  refine ⟨(h1.add h2).sub h3,?_⟩
  change (∫ v, z^2*f 2 v + z*f 1 v - (z^2+m^2)*f 0 v ∂mu) =
    z^2*(∫ v, f 2 v ∂mu) + z*(∫ v, f 1 v ∂mu) - (z^2+m^2)*∫ v, f 0 v ∂mu
  have h12 : Integrable (fun v => z^2*f 2 v + z*f 1 v) mu := h1.add h2
  rw [integral_sub h12 h3,integral_add h1 h2]
  simp only [integral_const_mul]

theorem angularJet_ode {m z : ℝ} (hm : 0 < m) (hz : 0<z) :
    z^2*angularJet m 2 z + z*angularJet m 1 z -
      (z^2+m^2)*angularJet m 0 z = 0 := by
  have hC := integral_jetResidual (volume.restrict (Ioc 0 π)) z m
    (fun j => circTerm m j z) (fun j => circTerm_int m j z)
  have hH := integral_jetResidual (volume.restrict (Ioi 0)) z m
    (fun j => hypTerm m j z) (hypTerm_int hm hz)
  have ec : (fun v => jetResidual z m (fun j => circTerm m j z v))=circularResidual m z := by
    ext v; simp [circTerm,jetResidual,circularResidual]; ring
  have eh : (fun u => jetResidual z m (fun j => hypTerm m j z u))=hyperbolicResidual m z := by
    ext u; simp [hypTerm,jetResidual,hyperbolicResidual]; rw [cosh_sq]; ring
  rw [ec] at hC
  rw [eh] at hH
  have ht := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hH.1 (tendsto_id (α:=ℝ))
  have hG := angularResidual_tendsto_zero hm hz.le
  have hlim := tendsto_nhds_unique (tendsto_const_nhds.sub (ht.const_mul (sin (π*m)))) hG
  rw [intervalIntegral.integral_of_le pi_pos.le,hC.2,hH.2] at hlim
  unfold angularJet circCoef hypCoef
  dsimp [jetResidual] at hlim
  linarith only [hlim]

theorem angularCoefficient_equation {m:ℝ} (hm:0 < m) :
    RadialModeEquation m (angularCoefficient m) (angularJet m 1) := by
  intro z hz
  have e : angularJet m 0 = angularCoefficient m := funext (angularJet_zero m)
  refine ⟨by rw [← e]; exact angularJet_deriv hm hz 0,?_⟩
  have h:=angularJet_ode hm hz
  rw [angularJet_zero] at h
  have he : angularJet m 2 z=((z^2+m^2)*angularCoefficient m z-z*angularJet m 1 z)/z^2 :=
    (eq_div_iff (pow_ne_zero _ hz.ne')).mpr (by linarith)
  rw [← he]
  exact angularJet_deriv hm hz 1

private theorem circCoef_tendsto_zero (m:ℝ) (j:ℕ) :
    Tendsto (circCoef m j) (𝓝[>] 0) (𝓝 (circCoef m j 0)) :=
  (circCoef_deriv m j 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem hypTerm_first_near_zero {m z u : ℝ} (hz:0≤z) (hu:0≤u) {j:ℕ} (hj:j≤1) :
    ‖hypTerm m j z u‖ ≤ exp ((1-m)*u) := by
  have he : exp (-(z*cosh u+m*u)) ≤ exp (-(m*u)) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hz (cosh_pos u).le]
  have hc : cosh u≤exp u := by linarith [cosh_add_sinh u,sinh_nonneg_iff.mpr hu]
  have hp : |(-cosh u)^j| ≤ exp u := by
    interval_cases j
    · simpa using one_le_exp_iff.mpr hu
    · simpa [abs_of_nonneg (cosh_pos u).le] using hc
  rw [hypTerm,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),
    show (1-m)*u=u+ -(m*u) by ring,exp_add]
  exact mul_le_mul hp he (exp_pos _).le (exp_pos _).le

theorem hypCoef_tendsto_zero {m:ℝ} (hm:1 < m) {j:ℕ} (hj:j≤1) :
    Tendsto (hypCoef m j) (𝓝[>] 0) (𝓝 (hypCoef m j 0)) := by
  unfold hypCoef
  apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ => exp ((1-m)*u))
  · exact .of_forall (fun z => (show Continuous (hypTerm m j z) by unfold hypTerm; fun_prop).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    exact hypTerm_first_near_zero hz.le hu.le hj
  · exact integrableOn_exp_mul_Ioi (by linarith) 0
  · exact ae_of_all _ (fun u => ((show Continuous (fun z:ℝ => hypTerm m j z u) by
      unfold hypTerm; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds)

theorem angularJet_tendsto_at_zero {m:ℝ} (hm:1 < m) {j:ℕ} (hj:j≤1) :
    Tendsto (angularJet m j) (𝓝[>] 0) (𝓝 (angularJet m j 0)) :=
  (circCoef_tendsto_zero m j).sub ((hypCoef_tendsto_zero hm hj).const_mul _)

end HearingTetrahedra.GermFormula.BlockAmplitude
