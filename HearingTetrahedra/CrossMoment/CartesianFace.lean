import HearingTetrahedra.CrossMoment.FaceSubtraction
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian single exit in signed normal/tangent coordinates. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace HearingTetrahedra.CrossMoment.FaceSubtraction

private def g (b u : ℝ) : ℝ := Real.exp (-b*u^2)
private def K (lam z u : ℝ) : ℝ := u*g (1+lam*(1+z^2)) u

def cartesianFace (A lam : ℝ) : ℝ := (1 / (4*Real.pi)) *
  ∫ u in Ioi (0:ℝ), g (1+lam) u * ∫ v in Ioi (u*A), g lam v

private lemma gaussian_first {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), u * g b u) = (2*b)⁻¹ := by
  have H (u : ℝ) : HasDerivAt (fun x : ℝ ↦ -(2*b)⁻¹*Real.exp (-b*x^2))
      (u*Real.exp (-b*u^2)) u := by
    refine (((hasDerivAt_pow 2 u).const_mul (-b)).exp.const_mul (-(2*b)⁻¹)).congr_deriv ?_
    push_cast
    field_simp [hb.ne']
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-b*x^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have hlim' : Tendsto (fun x : ℝ ↦ -(2*b)⁻¹*Real.exp (-b*x^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (-(2*b)⁻¹)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun x _ ↦ H x) (integrable_mul_exp_neg_mul_sq hb).integrableOn hlim'
  simpa [g] using he

private lemma k_integrable (A : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry (K lam))
      ((volume.restrict (Set.uIoc 0 A)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have h1 : Integrable (fun _ : ℝ ↦ (1:ℝ)) (volume.restrict (Set.uIoc 0 A)) :=
    (show IntervalIntegrable (fun _ : ℝ ↦ (1:ℝ)) volume 0 A from intervalIntegrable_const).def'
  have h2 : Integrable (fun u : ℝ ↦ ‖u * g 1 u‖) (volume.restrict (Ioi (0:ℝ))) :=
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).norm.integrableOn
  apply (h1.mul_prod h2).mono'
  · have hh : Continuous (Function.uncurry (K lam)) := by unfold K g Function.uncurry; fun_prop
    exact hh.aestronglyMeasurable
  · filter_upwards with p
    change ‖p.2 * Real.exp (-(1+lam*(1+p.1^2))*p.2^2)‖ ≤
      1 * ‖p.2 * Real.exp (-(1:ℝ)*p.2^2)‖
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ lam*(1+p.1^2)*p.2^2 := by positivity
    linarith only [show -(1 + lam*(1+p.1^2))*p.2^2 =
      -(1:ℝ)*p.2^2-lam*(1+p.1^2)*p.2^2 by ring,h0]

private lemma weighted_slice (A lam u : ℝ) :
    (∫ z in (0:ℝ)..A, K lam z u) =
       g (1+lam) u * ∫ v in (0:ℝ)..(u*A), g lam v := by
  have hf (z : ℝ) : K lam z u = (g (1+lam) u*u)*g lam (u*z) := by
    unfold K g
    calc
      _ = u*(Real.exp (-(1+lam)*u^2)*Real.exp (-lam*(u*z)^2)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  have hv := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := A) (g lam) u
  simp only [smul_eq_mul,mul_zero] at hv
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,mul_assoc,hv]

theorem cartesianFace_eq (A : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    cartesianFace A lam = faceValue A lam := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let ν := volume.restrict (Set.uIoc 0 A)
  have hk : Integrable (Function.uncurry (K lam)) (ν.prod μ) := k_integrable A hlam
  have houter : Integrable (fun u ↦ ∫ z in (0:ℝ)..A, K lam z u) μ := by
    rcases le_total 0 A with hA | hA
    · simp_rw [intervalIntegral.integral_of_le hA]
      simpa only [ν,Set.uIoc_of_le hA,Function.uncurry] using hk.integral_prod_right
    · simp_rw [intervalIntegral.integral_of_ge hA]
      have h := hk.integral_prod_right
      simp only [ν,Set.uIoc_of_ge hA,Function.uncurry] at h
      exact h.neg
  have hpos : 0 < 1+lam := by linarith
  have hw : Integrable (g (1+lam)) μ := (integrable_exp_neg_mul_sq hpos).integrableOn
  have hv : Integrable (g lam) volume := integrable_exp_neg_mul_sq hlam
  let tail := ∫ v in Ioi (0:ℝ), g lam v
  have hpoint (u : ℝ) :
      g (1+lam) u * (∫ v in Ioi (u*A), g lam v) =
        g (1+lam) u * tail - ∫ z in (0:ℝ)..A, K lam z u := by
    rw [weighted_slice]
    have hs := intervalIntegral.integral_interval_add_Ioi (a := (0:ℝ)) (b := u*A)
      hv.integrableOn hv.integrableOn
    dsimp only [tail]
    linear_combination g (1+lam) u * hs
  have heval (z : ℝ) : (∫ u, K lam z u ∂μ) =
       (1/2:ℝ)*(1/(1+lam*(1+z^2))) := by
    dsimp only [μ,K]
    rw [gaussian_first (by positivity : 0 < 1+lam*(1+z^2)), mul_inv, one_div, one_div]
  have hFub : (∫ u, (∫ z in (0:ℝ)..A, K lam z u) ∂μ) = (1/2:ℝ)*slopeIntegral A lam := by
    rw [← MeasureTheory.intervalIntegral_integral_swap hk]
    simp_rw [heval]
    simp only [intervalIntegral.integral_const_mul,slopeIntegral]
  have hmain : (∫ u, g (1+lam) u * (∫ v in Ioi (u*A), g lam v) ∂μ) =
      (∫ u, g (1+lam) u ∂μ) * tail - (1/2:ℝ)*slopeIntegral A lam := by
    simp_rw [hpoint]
    rw [integral_sub (hw.mul_const tail) houter, integral_mul_const,hFub]
  have hp : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hq : 0 < Real.sqrt (1+lam) := Real.sqrt_pos.2 hpos
  have hfront : (1/(4*Real.pi)) * ((Real.sqrt (Real.pi/(1+lam)) / 2) *
      (Real.sqrt (Real.pi/lam)/2)) = 1/(16*Real.sqrt (lam*(1+lam))) := by
    rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul hlam.le]
    calc
      _ = (Real.sqrt Real.pi)^2/(16*Real.pi*(Real.sqrt lam*Real.sqrt (1+lam))) := by
        field_simp [hp.ne',hq.ne',Real.pi_pos.ne']; ring
      _ = _ := by
        rw [Real.sq_sqrt Real.pi_pos.le]
        field_simp [hp.ne',hq.ne',Real.pi_pos.ne']
  unfold cartesianFace
  change (1/(4*Real.pi)) * (∫ u, g (1+lam) u*(∫ v in Ioi (u*A), g lam v) ∂μ) = _
  rw [hmain]
  dsimp only [μ,tail,g]
  rw [integral_gaussian_Ioi,integral_gaussian_Ioi, mul_sub, hfront]
  unfold faceValue
  ring

theorem cartesianFace_tendsto (A : ℝ) :
    Tendsto (fun lam ↦ cartesianFace A lam - 1/(16*Real.sqrt lam))
      (𝓝[>] 0) (𝓝 (-A/(8*Real.pi))) := by
  apply (face_tendsto A).congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [cartesianFace_eq A (show 0 < lam from hlam)]

end HearingTetrahedra.CrossMoment.FaceSubtraction
