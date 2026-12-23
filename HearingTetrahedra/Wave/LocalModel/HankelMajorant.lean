import HearingTetrahedra.Wave.LocalModel.HankelAnnularKernel

/-!
# A common Weber majorant on bounded radial boxes

The pointwise Bessel estimate has only linear exponential growth. Together
with the Gaussian it gives one integrable bound for all radii in the box,
including when the positive Bessel order is less than one half.
-/

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators

namespace HearingTetrahedra.Wave.LocalModel

open WedgeFront

/-- The unsigned series dominates the absolute value of the alternating series. -/
theorem abs_besselJ_le_modifiedBesselI {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) :
    |besselJ v z| ≤ modifiedBesselI v z := by
  have hterm (k : ℕ) : ‖besselTerm v z k‖ = modifiedBesselTerm v z k := by
    rw [Real.norm_eq_abs, besselTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (modifiedBesselTerm_nonneg (by linarith) hz k)]
  have hsum : Summable (fun k => ‖besselTerm v z k‖) := by
    simpa only [hterm] using summable_modifiedBesselTerm hv hz
  rw [← Real.norm_eq_abs, besselJ, modifiedBesselI]
  simpa only [hterm] using norm_tsum_le_tsum_norm hsum

/-- Fixed-order growth, with an order-dependent but argument-independent constant. -/
theorem besselJ_exp_growth {v : ℝ} (hv : 0 < v) :
    ∃ C > 0, ∀ z : ℝ, 0 < z → |besselJ v z| ≤ C * z ^ v * Real.exp z := by
  let W := Real.Gamma (1 / 2 : ℝ) * Real.Gamma (v + 1 / 2) /
    (2 * Real.Gamma (v + 1))
  let D := Real.sqrt Real.pi * Real.Gamma (v + 1 / 2)
  have hG0 := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/2)
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < v + 1/2)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < v + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨2 * W / ((2 : ℝ) ^ v * D), by positivity, ?_⟩
  intro z hz
  have hw : IntervalIntegrable (poissonWeight v) volume 0 1 := by
    simpa using poisson_evenMoment_integrable hv 0
  have hval : (∫ t in (0:ℝ)..1, poissonWeight v t) = W := by
    simpa [W] using poisson_evenMoment hv 0
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      poissonWeight v t * Real.cosh (z * t) ≤ poissonWeight v t * Real.exp z := by
    have ht0 := ht.1
    have ht1 := ht.2
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)]
    have hwt : 0 ≤ poissonWeight v t := Real.rpow_nonneg (sub_nonneg.mpr ht2) _
    apply mul_le_mul_of_nonneg_left _ hwt
    have hzt : z*t ≤ z := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr ht1.le)]
    have hneg : -(z*t) ≤ z := by nlinarith [mul_nonneg hz.le ht0.le]
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr hzt, Real.exp_le_exp.mpr hneg]
  have hi : (∫ t in (0:ℝ)..1, poissonWeight v t * Real.cosh (z*t)) ≤
      W * Real.exp z := by
    calc
      _ ≤ ∫ t in (0:ℝ)..1, poissonWeight v t * Real.exp z :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          (hw.mul_continuousOn (by fun_prop)) (hw.mul_const _) hpoint
      _ = _ := by rw [intervalIntegral.integral_mul_const, hval]
  refine (abs_besselJ_le_modifiedBesselI hv.le hz.le).trans ?_
  rw [modifiedBesselI_eq_halfCosh hv hz]
  change (2 * ((z/2)^v / D)) * _ ≤ _
  calc
    _ ≤ (2 * ((z/2)^v / D)) * (W * Real.exp z) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by rw [Real.div_rpow hz.le (by norm_num : (0:ℝ) ≤ 2)]; ring

/-- One integrable majorant for the damped product, uniform in a bounded pair
of positive radii. The measure in this statement is Lebesgue measure: the
radial spectral factor has been included in the displayed integrand. -/
theorem weber_bounded_radii_majorant {v u b : ℝ} (hv : 0 < v) (hu : 0 < u) (hb : 0 < b) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi (0:ℝ)) ∧
      ∀ r s t : ℝ, 0 < r → r ≤ b → 0 < s → s ≤ b → 0 < t →
        |Real.exp (-u*t^2) * besselJ v (r*t) * besselJ v (s*t) * t| ≤ g t := by
  obtain ⟨C, hC, hbound⟩ := besselJ_exp_growth hv
  let A := C ^ 2 * b ^ (2*v) * Real.exp (2*b^2/u)
  refine ⟨fun t => A * (t ^ (2*v+1) * Real.exp (-(u/2)*t^2)), ?_, ?_⟩
  · exact (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < u/2)
      (by linarith : -1 < 2*v+1)).const_mul A
  intro r s t hr hrb hs hsb ht
  have ht2 := ht.le
  have hE : -(u*t^2) + b*t + b*t ≤ -(u/2)*t^2 + 2*b^2/u := by
    have h := sq_nonneg (u*t-2*b)
    refine le_of_mul_le_mul_right ?_ hu
    have hcancel : (2*b^2/u)*u = 2*b^2 := by field_simp
    rw [add_mul (-(u/2)*t^2), hcancel]
    nlinarith only [h]
  have hlocal (x : ℝ) (hx : 0 < x) (hxb : x ≤ b) :
      |besselJ v (x*t)| ≤ C * (b ^ v * t ^ v) * Real.exp (b*t) := by
    apply (hbound _ (mul_pos hx ht)).trans
    rw [Real.mul_rpow hx.le ht.le]
    gcongr
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg ht.le]
  calc
    _ ≤ Real.exp (-u*t^2) * (C * (b ^ v * t ^ v) * Real.exp (b*t)) *
        (C * (b ^ v * t ^ v) * Real.exp (b*t)) * t := by
      gcongr
      · exact hlocal r hr hrb
      · exact hlocal s hs hsb
    _ = (C^2 * b^(2*v) * t^(2*v+1)) * Real.exp (-(u*t^2)+b*t+b*t) := by
      rw [Real.exp_add, Real.exp_add, show (2*v : ℝ) = v+v by ring,
        Real.rpow_add hb, show (v+v+1 : ℝ) = v+(v+1) by ring,
        Real.rpow_add ht, Real.rpow_add ht, Real.rpow_one]
      ring_nf
    _ ≤ (C^2 * b^(2*v) * t^(2*v+1)) * Real.exp (-(u/2)*t^2 + 2*b^2/u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)
    _ = _ := by dsimp [A]; rw [Real.exp_add]; ring

end HearingTetrahedra.Wave.LocalModel
