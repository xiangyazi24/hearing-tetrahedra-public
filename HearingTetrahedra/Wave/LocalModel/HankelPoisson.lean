import HearingTetrahedra.Wave.WedgeFront.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The Poisson formula for the modified Bessel function

We use the real Euler beta integral, pull it back by the square map,
and sum the even moments. Endpoint identities are used only on open
intervals, also when the weight is singular at an endpoint.
-/
noncomputable section

open Real Set MeasureTheory Filter
open scoped BigOperators Topology

namespace HearingTetrahedra.Wave.LocalModel

open WedgeFront

/-- The Poisson weight for order `v` on the open interval `(-1,1)`. -/
def poissonWeight (v t : ℝ) : ℝ := (1 - t ^ 2) ^ (v - 1 / 2)

private def betaWeight (a b t : ℝ) : ℝ := t ^ (a - 1) * (1 - t) ^ (b - 1)

private theorem betaPoint {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (↑(betaWeight a b t) : ℂ) =
      (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) := by
  unfold betaWeight
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  rfl

private theorem betaComplex_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) *
       (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (Complex.betaIntegral_convergent (u := (a:ℂ)) (v := (b:ℂ)) (by simpa) (by simpa))

/-- Values and integrability of the real Euler beta integrand. -/
private theorem betaReal_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (betaWeight a b) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine IntegrableOn.congr_fun ((betaComplex_integrable ha hb).re) ?_ measurableSet_Ioo
  intro t ht
  have h := congrArg Complex.re (betaPoint (a := a) (b := b) ht)
  simpa only [Complex.ofReal_re, RCLike.re_to_complex] using h.symm

private theorem betaReal_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, betaWeight a b t =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div
    (a : ℂ) (b : ℂ) (by simpa) (by simpa)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = Complex.betaIntegral (a : ℂ) (b : ℂ) :=
      intervalIntegral.integral_congr_uIoo fun t ht => betaPoint (by
        rwa [uIoo_of_le zero_le_one] at ht)
    _ = _ := h

private theorem sqDerivative (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

private theorem betaChangePoint (v : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    betaWeight ((k : ℝ) + 1/2) (v + 1/2) (t ^ 2) * (2 * t) =
      2 * (poissonWeight v t * t ^ (2*k)) := by
  unfold betaWeight poissonWeight
  rw [show v + 1/2 - 1 = v - 1/2 by ring,
    ← Real.rpow_two t, ← Real.rpow_mul ht.1.le,
    show 2*((k:ℝ)+1/2-1) = ((2*k:ℕ):ℝ)-1 by push_cast; ring,
    Real.rpow_sub_one ht.1.ne', Real.rpow_natCast, Real.rpow_two]
  field_simp [ht.1.ne']

/-- Integrability of every even Poisson moment including the zeroth moment. -/
theorem poisson_evenMoment_integrable {v : ℝ} (hv : 0 < v) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ => poissonWeight v t * t ^ (2*k)) volume 0 1 := by
  let g := betaWeight ((k : ℝ) + 1/2) (v + 1/2)
  have hsq : IntervalIntegrable (fun t : ℝ => (g ∘ (fun x : ℝ => x^2)) t * (2*t))
      volume 0 1 := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun x : ℝ => x^2) (f' := fun t => 2*t) (g := g)
      (a := (0:ℝ)) (b := 1)
      (by fun_prop) (fun t _ => sqDerivative t) (by
        intro t ht; simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
        exact mul_nonneg (by norm_num) ht.1.le)).2
    simp only [zero_pow (by omega : (2:ℕ) ≠ 0), one_pow]
    exact betaReal_integrable (by positivity) (by linarith)
  have h := hsq.const_mul (1/2 : ℝ)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
  refine h.congr_fun ?_ measurableSet_Ioo
  intro t ht
  change (1/2:ℝ) * (g (t^2)*(2*t)) = _
  rw [show g (t^2)*(2*t) = _ from betaChangePoint v k ht]
  ring

/-- The even Poisson moments are half of the corresponding beta integral. -/
theorem poisson_evenMoment {v : ℝ} (hv : 0 < v) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, poissonWeight v t * t ^ (2*k) =
      Real.Gamma ((k:ℝ) + 1/2) * Real.Gamma (v+1/2) /
        (2 * Real.Gamma (v+(k:ℝ)+1)) := by
  let g := betaWeight ((k : ℝ) + 1/2) (v + 1/2)
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun t : ℝ => t^2) (f' := fun t => 2*t) (g := g)
    (a := (0:ℝ)) (b := 1)
    (by fun_prop) (fun t _ => sqDerivative t) (by
      intro t ht; simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact mul_nonneg (by norm_num) ht.1.le)
  simp only [zero_pow (by omega : (2:ℕ) ≠ 0), one_pow] at h
  have h' : (∫ t in (0:ℝ)..1, (g (t^2))*(2*t)) =
      2 * ∫ t in (0:ℝ)..1, poissonWeight v t * t^(2*k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    exact fun t ht => betaChangePoint v k ht
  rw [show (fun t : ℝ => (g ∘ (fun x : ℝ => x^2)) t * (2*t)) =
      (fun t : ℝ => g (t^2)*(2*t)) by rfl, h'] at h
  rw [show g = betaWeight ((k:ℝ)+1/2) (v+1/2) by rfl,
    betaReal_eval (by positivity : 0 < (k:ℝ)+1/2) (by linarith : 0 < v+1/2),
    show (k:ℝ)+1/2+(v+1/2) = v+(k:ℝ)+1 by ring] at h
  rw [show (2:ℝ) * Real.Gamma (v+(k:ℝ)+1) = Real.Gamma (v+(k:ℝ)+1)*2 by ring,
    ← div_div]
  linarith

private theorem gammaHalf_factorial (k : ℕ) :
    Real.Gamma ((k:ℝ)+1/2) * (k.factorial:ℝ) * (4:ℝ)^k =
      ((2*k).factorial:ℝ) * Real.sqrt Real.pi := by
  have h := Real.Gamma_mul_Gamma_add_half ((k:ℝ)+1/2)
  rw [show (k:ℝ)+1/2+1/2 = (k:ℝ)+1 by ring,
    show 1-(2*((k:ℝ)+1/2)) = -((2*k:ℕ):ℝ) by push_cast; ring,
    show 2*((k:ℝ)+1/2) = ((2*k:ℕ):ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, pow_mul] at h
  norm_num at h
  rw [h]
  have h4 : (4:ℝ)^k ≠ 0 := by positivity
  field_simp [h4]

private theorem poissonWeight_nonneg (v t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ poissonWeight v t :=
  Real.rpow_nonneg (by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]) _

private theorem poissonWeight_integrable {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (poissonWeight v) volume 0 1 := by
  simpa using poisson_evenMoment_integrable hv 0

private def coshTerm (z : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (z*t)^(2*k) / ((2*k).factorial:ℝ)

private theorem halfCosh_hasSum {v : ℝ} (z : ℝ) (hv : 0 < v) :
    HasSum (fun k : ℕ => ∫ t in (0:ℝ)..1, poissonWeight v t * coshTerm z k t)
      (∫ t in (0:ℝ)..1, poissonWeight v t * Real.cosh (z*t)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let m := volume.restrict (Ioo (0:ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun k t => poissonWeight v t * coshTerm z k t
  let B : ℕ → ℝ → ℝ := fun k t => poissonWeight v t * (|z|^(2*k) / ((2*k).factorial:ℝ))
  have hS (t : ℝ) : HasSum (fun k => B k t) (poissonWeight v t * Real.cosh |z|) :=
    (Real.hasSum_cosh |z|).mul_left _
  apply hasSum_integral_of_dominated_convergence (μ := m) (F := F) B
  · intro k
    apply Measurable.aestronglyMeasurable
    unfold F coshTerm poissonWeight
    fun_prop
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hwt := poissonWeight_nonneg v t ht
    have hab : |z*t| ≤ |z| := by
      rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_right (abs_nonneg z) ht.2.le
    change ‖poissonWeight v t * coshTerm z k t‖ ≤ B k t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt]
    unfold coshTerm B
    rw [abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab _) (Nat.cast_nonneg _)) hwt
  · exact Filter.Eventually.of_forall fun t => (hS t).summable
  · have hj : Integrable (poissonWeight v) m :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (poissonWeight_integrable hv)
    exact (hj.mul_const _).congr (Filter.Eventually.of_forall fun t => (hS t).tsum_eq.symm)
  · exact Filter.Eventually.of_forall fun t => (Real.hasSum_cosh (z*t)).mul_left _

private def poissonCoeff (v z : ℝ) :=
  (z/2)^v / (Real.sqrt Real.pi * Real.Gamma (v+1/2))

private theorem sqrtPi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos

private theorem halfCosh_term {v z : ℝ} (hv : 0 < v) (hz : 0 < z) (k : ℕ) :
    (2 * poissonCoeff v z) *
      (∫ t in (0:ℝ)..1, poissonWeight v t * coshTerm z k t) =
        modifiedBesselTerm v z k := by
  have h₀ : (∫ t in (0:ℝ)..1, poissonWeight v t * coshTerm z k t) =
      (z^(2*k)/((2*k).factorial:ℝ)) *
        ∫ t in (0:ℝ)..1, poissonWeight v t * t^(2*k) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold coshTerm
    dsimp only
    rw [mul_pow]
    ring
  rw [h₀, poisson_evenMoment hv, modifiedBesselTerm, bessel_radial_factor hv.le hz.le]
  have hG : Real.Gamma (v+1/2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGk : Real.Gamma (v+(k:ℝ)+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfk : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hf2 : (((2*k).factorial):ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*k)
  have h4 : (4:ℝ)^k ≠ 0 := by positivity
  have hk := gammaHalf_factorial k
  have hp : z^(2*k) = (z^2)^k := by rw [pow_mul]
  have hr : Real.Gamma ((k:ℝ)+1/2) / Real.sqrt Real.pi =
      (((2*k).factorial):ℝ)/((k.factorial:ℝ)*(4:ℝ)^k) := by
    apply (eq_div_iff (mul_ne_zero hfk h4)).2
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff sqrtPi_pos.ne').2 (by simpa only [mul_assoc] using hk)
  unfold poissonCoeff
  rw [hp, div_pow]
  calc
    _ = (z/2)^v * ((z^2)^k / (((2*k).factorial:ℝ) * Real.Gamma (v+(k:ℝ)+1))) *
        (Real.Gamma ((k:ℝ)+1/2) / Real.sqrt Real.pi) := by
      field_simp [hG, hGk, hf2, sqrtPi_pos.ne']
    _ = _ := by
      rw [hr]
      field_simp [hGk, hfk, hf2, h4]

/-- The Poisson formula first written with the even part of the exponential. -/
theorem modifiedBesselI_eq_halfCosh {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    modifiedBesselI v z = (2 * poissonCoeff v z) *
      ∫ t in (0:ℝ)..1, poissonWeight v t * Real.cosh (z*t) := by
  have h := (halfCosh_hasSum z hv).mul_left (2 * poissonCoeff v z)
  exact (h.congr_fun fun k => (halfCosh_term hv hz k).symm).tsum_eq

/-- The real Poisson beta formula, with its full oriented interval. -/
theorem modifiedBesselI_eq_poisson {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    modifiedBesselI v z = ((z/2)^v / (Real.sqrt Real.pi * Real.Gamma (v+1/2))) *
      ∫ t in (-1:ℝ)..1, poissonWeight v t * Real.exp (z*t) := by
  let f : ℝ → ℝ := fun t => poissonWeight v t * Real.exp (z*t)
  let g : ℝ → ℝ := fun t => poissonWeight v t * Real.exp (-(z*t))
  have hfg (t : ℝ) : f (-t) = g t := by
    dsimp [f,g,poissonWeight]
    rw [neg_sq, mul_neg]
  have hf : IntervalIntegrable f volume 0 1 :=
    (poissonWeight_integrable hv).mul_continuousOn (by fun_prop)
  have hg : IntervalIntegrable g volume 0 1 :=
    (poissonWeight_integrable hv).mul_continuousOn (by fun_prop)
  have hflip : IntervalIntegrable f volume (-1) 0 := by
    have h := (hg.comp_sub_left 0).symm
    simp only [zero_sub, sub_zero] at h
    exact h.congr fun t _ => by rw [← hfg (-t), neg_neg]
  have hneg : (∫ t in (-1:ℝ)..0, f t) = ∫ t in (0:ℝ)..1, g t := by
    have h := intervalIntegral.integral_comp_neg f (a := (0:ℝ)) (b := 1)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun t _ => hfg t
  have hsplit : (∫ t in (-1:ℝ)..1, f t) =
      2 * (∫ t in (0:ℝ)..1, poissonWeight v t * Real.cosh (z*t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hflip hf, hneg,
      ← intervalIntegral.integral_add hg hf, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, g, Real.cosh_eq]
    ring
  rw [modifiedBesselI_eq_halfCosh hv hz]
  change (2 * poissonCoeff v z) * _ = poissonCoeff v z * ∫ t in (-1:ℝ)..1, f t
  rw [hsplit]
  ring

/-- The normalization in which the large positive-argument limit is one. -/
def besselIAmp (v z : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * z) * Real.exp (-z) * modifiedBesselI v z

private theorem poissonPrefactor {v z : ℝ} (hz : 0 < z) :
    Real.sqrt (2*Real.pi*z) * (z/2)^v * (2/z)^(v-1/2) *
      (z⁻¹) / Real.sqrt Real.pi = 1 := by
  have hp : 0 < z/2 := by positivity
  have hpow : (z/2)^v * (2/z)^(v-1/2) = Real.sqrt (z/2) := by
    rw [show 2/z = (z/2)⁻¹ by rw [inv_div], Real.inv_rpow hp.le,
      ← div_eq_mul_inv, ← Real.rpow_sub hp, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hsqrt : Real.sqrt (2*Real.pi*z) * Real.sqrt (z/2) = z * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi*z),
      show (2*Real.pi*z)*(z/2) = z^2*Real.pi by ring,
      Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
  rw [mul_assoc (Real.sqrt _) ((z/2)^v) ((2/z)^(v-1/2)), hpow, hsqrt]
  field_simp [hz.ne', sqrtPi_pos.ne']

private def gammaKernel (a t : ℝ) := Real.exp (-t) * t^a

private def poissonKernel (a z t : ℝ) := gammaKernel a t * (1-t/(2*z))^a

/-- After `t ↦ 1-t/z`, the Bessel amplitude is a truncated Gamma
integral with no additional power of the Bessel argument. -/
theorem besselIAmp_poisson {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    besselIAmp v z = (Real.Gamma (v+1/2))⁻¹ *
      ∫ t in (0:ℝ)..(2*z), poissonKernel (v-1/2) z t := by
  let a := v - 1/2
  let f : ℝ → ℝ := fun t => poissonWeight v t * Real.exp (z*t)
  have hzInv : z⁻¹ ≠ 0 := inv_ne_zero hz.ne'
  have h := intervalIntegral.integral_comp_sub_mul f (c := z⁻¹) (a := (0:ℝ))
    (b := (2*z)) hzInv 1
  have h1 : 1-z⁻¹*(2*z) = (-1:ℝ) := by
    field_simp [hz.ne']
    norm_num
  simp only [mul_zero, sub_zero, h1, inv_inv, smul_eq_mul] at h
  have h2 : (∫ t in (0:ℝ)..(2*z), f (1-z⁻¹*t)) =
      (Real.exp z * (2/z)^a) * ∫ t in (0:ℝ)..(2*z), poissonKernel a z t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (by positivity : (0:ℝ) ≤ 2*z)]
    intro t ht
    have hb : 0 ≤ 1-t/(2*z) := sub_nonneg.mpr
      ((div_le_iff₀ (by positivity : 0 < 2*z)).2 (by linarith [ht.2]))
    have ht0 : 0 ≤ t := ht.1.le
    dsimp [f,poissonWeight,poissonKernel,gammaKernel,a]
    rw [show 1-(1-z⁻¹*t)^2 = (2/z) * t * (1-t/(2*z)) by
      field_simp [hz.ne']
      ring,
      Real.mul_rpow (by positivity : 0 ≤ (2/z)*t) hb,
      Real.mul_rpow (by positivity : 0 ≤ 2/z) ht0,
      show z*(1-z⁻¹*t) = z+-t by field_simp; ring,
      Real.exp_add]
    ring
  have h3 : (∫ t in (-1:ℝ)..1, f t) =
      z⁻¹ * ((Real.exp z * (2/z)^a) *
        ∫ t in (0:ℝ)..(2*z), poissonKernel a z t) := by
    rw [← h2, h, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]
  unfold besselIAmp
  rw [modifiedBesselI_eq_poisson hv hz]
  change _ * _ * (_ * ∫ t in (-1:ℝ)..1, f t) = _
  rw [h3]
  have hG : Real.Gamma (v+1/2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hE : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp := poissonPrefactor (v := v) hz
  dsimp [a]
  calc
    _ = ((Real.exp (-z) * Real.exp z) *
      (Real.sqrt (2*Real.pi*z) * (z/2)^v * (2/z)^(v-1/2) *
        z⁻¹ / Real.sqrt Real.pi)) *
        ((Real.Gamma (v+1/2))⁻¹ *
          ∫ t in (0:ℝ)..(2*z), poissonKernel (v-1/2) z t) := by
      field_simp [hG, sqrtPi_pos.ne']
    _ = _ := by simp only [hE, hp, one_mul]

/-- For orders at least one half the normalized Poisson integral is dominated
by the Gamma integrand on the entire half-line. This covers every wedge mode
of an opening at most `π`. The lower orders do not have this domination. -/
theorem tendsto_besselIAmp_of_one_half_le {v : ℝ} (hv : 1/2 ≤ v) :
    Tendsto (besselIAmp v) atTop (𝓝 1) := by
  let a := v - 1/2
  let G := Real.Gamma (a+1)
  let m : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let F : ℝ → ℝ → ℝ := fun z => (Ioo 0 (2*z)).indicator (poissonKernel a z)
  have ha : 0 ≤ a := sub_nonneg.mpr hv
  have hG : G ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgamma : (∫ t, gammaKernel a t ∂m) = G := by
    unfold G m gammaKernel
    rw [Real.Gamma_eq_integral (by linarith : 0 < a+1)]
    simp only [add_sub_cancel_right]
  have hdom : Integrable (gammaKernel a) m := by
    change IntegrableOn (fun t => Real.exp (-t) * t^a) (Ioi (0:ℝ)) volume
    simpa only [gammaKernel,add_sub_cancel_right] using
      (Real.GammaIntegral_convergent (show 0 < a+1 by linarith))
  have h : Tendsto (fun z => ∫ t, F z t ∂m) atTop (𝓝 G) := by
    rw [← hgamma]
    apply tendsto_integral_filter_of_dominated_convergence (μ := m) (gammaKernel a)
    · exact Filter.Eventually.of_forall fun z =>
        (show Measurable (poissonKernel a z) by
          unfold poissonKernel gammaKernel
          fun_prop).aestronglyMeasurable.indicator measurableSet_Ioo
    · exact Filter.Eventually.of_forall fun z => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hg : 0 ≤ gammaKernel a t := by
          unfold gammaKernel
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        by_cases htz : t ∈ Ioo 0 (2*z)
        · have hz : 0 < 2*z := ht0.trans htz.2
          have hb : 0 ≤ 1-t/(2*z) :=
            sub_nonneg.mpr ((div_le_iff₀ hz).2 (by simpa using htz.2.le))
          have hb' : 1-t/(2*z) ≤ 1 := sub_le_self _ (div_nonneg ht0.le hz.le)
          change ‖(Ioo 0 (2*z)).indicator (poissonKernel a z) t‖ ≤ _
          rw [Set.indicator_of_mem htz, poissonKernel, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hg (Real.rpow_nonneg hb _))]
          exact mul_le_of_le_one_right hg (Real.rpow_le_one hb hb' ha)
        · change ‖(Ioo 0 (2*z)).indicator (poissonKernel a z) t‖ ≤ _
          rw [Set.indicator_of_notMem htz, norm_zero]
          exact hg
    · exact hdom
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsmall : Tendsto (fun z : ℝ => t/(2*z)) atTop (𝓝 0) := by
        have hEq : (fun z : ℝ => t/(2*z)) = fun z => (t/2)*z⁻¹ := by
          funext z
          rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
          ring
        rw [hEq]
        simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (t/2)
      have hbase : Tendsto (fun z : ℝ => 1-t/(2*z)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hsmall
      have hR : Tendsto (fun z : ℝ => (1-t/(2*z))^a) atTop (𝓝 1) := by
        have hc := (Real.continuousAt_rpow_const 1 a (.inl one_ne_zero)).tendsto.comp hbase
        simpa only [Real.one_rpow, Function.comp_def] using hc
      have hplain : Tendsto (fun z => poissonKernel a z t) atTop (𝓝 (gammaKernel a t)) := by
        simpa only [poissonKernel,mul_one] using hR.const_mul (gammaKernel a t)
      refine hplain.congr' ?_
      filter_upwards [eventually_gt_atTop t] with z hz
      change poissonKernel a z t = (Ioo 0 (2*z)).indicator (poissonKernel a z) t
      rw [Set.indicator_of_mem (show t ∈ Ioo 0 (2*z) from ⟨ht0,by linarith⟩)]
  have hnorm : Tendsto (fun z => G⁻¹ * ∫ t, F z t ∂m) atTop (𝓝 1) := by
    simpa only [inv_mul_cancel₀ hG] using h.const_mul G⁻¹
  refine hnorm.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hI : (∫ t, F z t ∂m) = ∫ t in (0:ℝ)..(2*z), poissonKernel a z t := by
    unfold F m
    rw [integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*z),
      integral_Ioc_eq_integral_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    congr 2
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    tauto
  rw [hI, besselIAmp_poisson (by linarith : 0 < v) hz]
  unfold G a
  rw [show v - 1/2 + 1 = v+1/2 by ring]

private theorem tendsto_poisson_truncation {a c B : ℝ} (ha : -1 < a) (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ z t : ℝ, t ∈ Ioo 0 (c*z) → 0 ≤ 1-t/(2*z) ∧ (1-t/(2*z))^a ≤ B) :
    Tendsto (fun z => ∫ t in (0:ℝ)..(c*z), poissonKernel a z t)
      atTop (𝓝 (Real.Gamma (a+1))) := by
  let G := Real.Gamma (a+1)
  let m : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let F : ℝ → ℝ → ℝ := fun z => (Ioo 0 (c*z)).indicator (poissonKernel a z)
  have hgamma : (∫ t, gammaKernel a t ∂m) = G := by
    unfold G m gammaKernel
    rw [Real.Gamma_eq_integral (by linarith : 0 < a+1)]
    simp only [add_sub_cancel_right]
  have hdom : Integrable (gammaKernel a) m := by
    change IntegrableOn (fun t => Real.exp (-t) * t^a) (Ioi (0:ℝ)) volume
    simpa only [gammaKernel,add_sub_cancel_right] using
      (Real.GammaIntegral_convergent (show 0 < a+1 by linarith))
  have h : Tendsto (fun z => ∫ t, F z t ∂m) atTop (𝓝 G) := by
    rw [← hgamma]
    apply tendsto_integral_filter_of_dominated_convergence (μ := m) (fun t => B * gammaKernel a t)
    · exact Filter.Eventually.of_forall fun z =>
        (show Measurable (poissonKernel a z) by
          unfold poissonKernel gammaKernel
          fun_prop).aestronglyMeasurable.indicator measurableSet_Ioo
    · exact Filter.Eventually.of_forall fun z => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hg : 0 ≤ gammaKernel a t := by
          unfold gammaKernel
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        by_cases htz : t ∈ Ioo 0 (c*z)
        · have ⟨hb,hb'⟩ := hbound z t htz
          change ‖(Ioo 0 (c*z)).indicator (poissonKernel a z) t‖ ≤ _
          rw [Set.indicator_of_mem htz, poissonKernel, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hg (Real.rpow_nonneg hb _))]
          simpa only [mul_comm B] using mul_le_mul_of_nonneg_left hb' hg
        · change ‖(Ioo 0 (c*z)).indicator (poissonKernel a z) t‖ ≤ _
          rw [Set.indicator_of_notMem htz, norm_zero]
          exact mul_nonneg hB hg
    · exact hdom.const_mul B
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsmall : Tendsto (fun z : ℝ => t/(2*z)) atTop (𝓝 0) := by
        have hEq : (fun z : ℝ => t/(2*z)) = fun z => (t/2)*z⁻¹ := by
          funext z
          rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
          ring
        rw [hEq]
        simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (t/2)
      have hbase : Tendsto (fun z : ℝ => 1-t/(2*z)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hsmall
      have hR : Tendsto (fun z : ℝ => (1-t/(2*z))^a) atTop (𝓝 1) := by
        have hc := (Real.continuousAt_rpow_const 1 a (.inl one_ne_zero)).tendsto.comp hbase
        simpa only [Real.one_rpow, Function.comp_def] using hc
      have hplain : Tendsto (fun z => poissonKernel a z t) atTop (𝓝 (gammaKernel a t)) := by
        simpa only [poissonKernel,mul_one] using hR.const_mul (gammaKernel a t)
      refine hplain.congr' ?_
      filter_upwards [eventually_gt_atTop (t/c)] with z hz
      change poissonKernel a z t = (Ioo 0 (c*z)).indicator (poissonKernel a z) t
      have hcz : t < c*z := by
        simpa only [mul_comm] using (div_lt_iff₀ hc).1 hz
      rw [Set.indicator_of_mem (show t ∈ Ioo 0 (c*z) from ⟨ht0,hcz⟩)]

  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  unfold F m
  rw [integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ c*z),
    integral_Ioc_eq_integral_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  congr 2
  ext t
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
  tauto

private def endpointWeight (a z t : ℝ) := (1-t/(2*z))^a

private theorem endpointWeight_integrable {a z : ℝ} (ha : -1 < a) :
    IntervalIntegrable (endpointWeight a z) volume z (2*z) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := (1/2:ℝ)) ha
  have hs := (h.comp_sub_left 1).symm
  have hg := hs.comp_mul_left (c := (2*z)⁻¹)
  have h₁ : (1-1/2 : ℝ) / (2*z)⁻¹ = z := by rw [div_inv_eq_mul]; ring
  have h₂ : (1-0 : ℝ) / (2*z)⁻¹ = 2*z := by rw [div_inv_eq_mul]; ring
  rw [h₁,h₂] at hg
  change IntervalIntegrable (fun t => (1-t/(2*z))^a) volume z (2*z)
  simpa only [div_eq_mul_inv, mul_comm ((2*z)⁻¹)] using hg

private theorem endpointWeight_eval {a z : ℝ} (ha : -1 < a) (hz : 0 < z) :
    ∫ t in z..(2*z), endpointWeight a z t =
      (2*z) * ((1/2:ℝ)^(a+1)/(a+1)) := by
  have h := intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x^a)
    (a := z) (b := 2*z) (c := (2*z)⁻¹) (by positivity) (1:ℝ)
  have h₁ : 1-(2*z)⁻¹*(2*z) = 0 := by rw [inv_mul_cancel₀ (by positivity : 2*z ≠ 0), sub_self]
  have h₂ : 1-(2*z)⁻¹*z = (1/2:ℝ) := by
    field_simp [hz.ne']
    ring
  rw [h₁,h₂,inv_inv,smul_eq_mul,integral_rpow (Or.inl ha),
    Real.zero_rpow (by linarith : a+1 ≠ 0),sub_zero] at h
  simpa only [endpointWeight, div_eq_mul_inv, mul_comm ((2*z)⁻¹)] using h

private theorem upperPoisson_integrable {a z : ℝ} (ha : -1 < a) (hz : 0 < z) :
    IntervalIntegrable (poissonKernel a z) volume z (2*z) := by
  change IntervalIntegrable (fun t => gammaKernel a t * endpointWeight a z t) volume z (2*z)
  apply (endpointWeight_integrable ha).continuousOn_mul
  unfold gammaKernel
  apply ContinuousOn.mul (by fun_prop)
  refine continuousOn_id.rpow_const ?_
  rw [uIcc_of_le (by linarith)]
  exact fun t ht => Or.inl ((hz.trans_le ht.1).ne')

private theorem lowerPoisson_integrable {a z : ℝ} (ha : -1 < a) (hz : 0 < z) :
    IntervalIntegrable (poissonKernel a z) volume 0 z := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := z) ha
  have hC : ContinuousOn (fun t : ℝ => Real.exp (-t) * (1-t/(2*z))^a) (Set.uIcc 0 z) := by
    apply ContinuousOn.mul (by fun_prop)
    refine (show ContinuousOn (fun t : ℝ => 1-t/(2*z)) (Set.uIcc 0 z) by fun_prop).rpow_const ?_
    rw [uIcc_of_le hz.le]
    intro t ht
    have hhalf : t / (2*z) ≤ (1/2:ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*z)).2 (by linarith [ht.2])
    exact Or.inl (by linarith)
  exact (h.continuousOn_mul hC).congr_ae (Filter.Eventually.of_forall fun t => by
    unfold poissonKernel gammaKernel
    ring)

private theorem upperPoisson_tail {a z : ℝ} (ha : -1 < a) (han : a ≤ 0) (hz : 0 < z) :
    (∫ t in z..(2*z), poissonKernel a z t) ≤
      (2*((1/2:ℝ)^(a+1)/(a+1))) * (z^(a+1)*Real.exp (-z)) := by
  calc
    _ ≤ ∫ t in z..(2*z), (Real.exp (-z)*z^a) * endpointWeight a z t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
        (upperPoisson_integrable ha hz) ((endpointWeight_integrable ha).const_mul _)
      intro t ht
      have hp : 0 < t := hz.trans ht.1
      have hpt : t^a ≤ z^a :=
        (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos han) (by exact hz) (by exact hp) ht.1.le
      have he : Real.exp (-t) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith [ht.1])
      have hw : 0 ≤ endpointWeight a z t := Real.rpow_nonneg
        (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*z)).2 (by linarith [ht.2]))) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul he hpt (Real.rpow_nonneg hp.le _) (Real.exp_pos _).le) hw
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, endpointWeight_eval ha hz, Real.rpow_add hz,
        Real.rpow_one]
      ring

/-- The large-argument limit at any positive real order. Below half order the
integrand has a moving singular endpoint, so only the lower half is handled
by dominated convergence and the upper half is estimated separately. -/
theorem tendsto_besselIAmp {v : ℝ} (hv : 0 < v) :
    Tendsto (besselIAmp v) atTop (𝓝 1) := by
  by_cases hw : 1/2 ≤ v
  · exact tendsto_besselIAmp_of_one_half_le hw
  let a := v-1/2
  have ha : -1 < a := by dsimp [a]; linarith
  have han : a ≤ 0 := by dsimp [a]; linarith
  have hLow := tendsto_poisson_truncation (c := 1) (B := (1/2:ℝ)^a)
    ha zero_lt_one (Real.rpow_nonneg (by norm_num) _) (by
      intro z t ht
      have hz : 0 < z := by simpa only [one_mul] using ht.1.trans ht.2
      have hb : (1/2:ℝ) ≤ 1-t/(2*z) := by
        have hhalf : t/(2*z) ≤ (1/2:ℝ) :=
          (div_le_iff₀ (by positivity : 0 < 2*z)).2 (by linarith [ht.2])
        linarith
      exact ⟨by linarith, (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos han)
        (by norm_num) (show (0:ℝ) < 1-t/(2*z) by linarith) hb⟩)
  simp only [one_mul] at hLow
  have hUp : Tendsto (fun z : ℝ => ∫ t in z..(2*z), poissonKernel a z t) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      have ht0 : 0 ≤ t := hz.le.trans ht.1
      have hb : 0 ≤ 1-t/(2*z) :=
        sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*z)).2 (by linarith [ht.2]))
      unfold poissonKernel gammaKernel
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0 _))
        (Real.rpow_nonneg hb _)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      exact upperPoisson_tail ha han hz
    · simpa only [neg_one_mul, one_mul, mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+1) 1 zero_lt_one).const_mul
          (2*((1/2:ℝ)^(a+1)/(a+1)))
  have hsum : Tendsto (fun z : ℝ => ∫ t in (0:ℝ)..(2*z), poissonKernel a z t)
      atTop (𝓝 (Real.Gamma (a+1))) := by
    have hs := hLow.add hUp
    simp only [add_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact intervalIntegral.integral_add_adjacent_intervals (lowerPoisson_integrable ha hz)
      (upperPoisson_integrable ha hz)
  have hG : Real.Gamma (a+1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hNorm := hsum.const_mul (Real.Gamma (a+1))⁻¹
  rw [inv_mul_cancel₀ hG] at hNorm
  apply hNorm.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [besselIAmp_poisson hv hz]
  dsimp [a]
  rw [show v-1/2+1 = v+1/2 by ring]

end HearingTetrahedra.Wave.LocalModel
