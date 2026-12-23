import HearingTetrahedra.EdgeHeat.AngleResidue
import HearingTetrahedra.EdgeHeat.Horizontal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The curvature of the edge heat profile as a positive integral

Integrating the angular Cauchy kernel around the rectangle with vertical sides at `±π` and
letting its height tend to infinity gives, for `0 ≤ x < 1`,

`g''(x) = 2 ∫₀^∞ s² sinh² s / ((π² + s²)(cosh s + x)³) ds`,

where `g` is the edge heat profile.  The substitution `t = cosh s` identifies this with the
Stieltjes density.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Real Set Filter MeasureTheory
open EdgeHeat
open scoped Topology

/-- The positive weight in the hyperbolic parameter. -/
def hyperbolicWeight (s : ℝ) : ℝ := s ^ 2 * sinh s ^ 2 / (π ^ 2 + s ^ 2)

/-- The hyperbolic weight is nonnegative. -/
theorem hyperbolicWeight_nonneg (s : ℝ) : 0 ≤ hyperbolicWeight s := by
  unfold hyperbolicWeight
  positivity

/-- The hyperbolic weight is positive on the open half-line. -/
theorem hyperbolicWeight_pos {s : ℝ} (hs : 0 < s) : 0 < hyperbolicWeight s := by
  have h := Real.sinh_pos_iff.mpr hs
  unfold hyperbolicWeight
  positivity

/-- The hyperbolic weight is continuous. -/
theorem continuous_hyperbolicWeight : Continuous hyperbolicWeight := by
  unfold hyperbolicWeight
  exact ((continuous_id.pow 2).mul (Real.continuous_sinh.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) (fun s => by positivity)

/-- The hyperbolic weight is at most the square of the hyperbolic cosine. -/
theorem hyperbolicWeight_le (s : ℝ) : hyperbolicWeight s ≤ cosh s ^ 2 := by
  unfold hyperbolicWeight
  rw [div_le_iff₀ (by positivity)]
  have h := Real.cosh_sq s
  nlinarith [sq_nonneg (sinh s), mul_nonneg (sq_nonneg π) (sq_nonneg (cosh s)), sq_nonneg s]

/-- The reciprocal hyperbolic cosine is integrable on the half-line. -/
theorem integrableOn_inv_cosh : IntegrableOn (fun s : ℝ => (cosh s)⁻¹) (Ioi 0) := by
  have hexp : IntegrableOn (fun s : ℝ => 2 * Real.exp (-s)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 2
  refine Integrable.mono' hexp
    (Real.continuous_cosh.inv₀ (fun s => (Real.cosh_pos s).ne')).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun s => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos s).le), Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.cosh_pos s), Real.cosh_eq]
  have h := Real.exp_pos s
  have h' := Real.exp_pos (-s)
  have he : 2 * (Real.exp s)⁻¹ * ((Real.exp s + Real.exp (-s)) / 2) =
      1 + (Real.exp s)⁻¹ * Real.exp (-s) := by
    field_simp
  rw [he]
  have : 0 < (Real.exp s)⁻¹ * Real.exp (-s) := by positivity
  linarith

/-- The shifted cubic kernel is dominated by the reciprocal hyperbolic cosine. -/
theorem cubic_kernel_le {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    hyperbolicWeight s / (cosh s + x) ^ 3 ≤ (cosh s)⁻¹ := by
  have hc := Real.cosh_pos s
  have hpow : cosh s ^ 3 ≤ (cosh s + x) ^ 3 := pow_le_pow_left₀ hc.le (by linarith) 3
  calc
    hyperbolicWeight s / (cosh s + x) ^ 3 ≤ cosh s ^ 2 / cosh s ^ 3 :=
      div_le_div₀ (by positivity) (hyperbolicWeight_le s) (by positivity) hpow
    _ = (cosh s)⁻¹ := by field_simp

/-- The shifted cubic kernel is continuous in the hyperbolic parameter. -/
theorem continuous_cubic_kernel {x : ℝ} (hx : 0 ≤ x) :
    Continuous (fun s : ℝ => hyperbolicWeight s / (cosh s + x) ^ 3) := by
  refine continuous_hyperbolicWeight.div
    ((Real.continuous_cosh.add continuous_const).pow 3) (fun s => ?_)
  have := Real.cosh_pos s
  positivity

/-- The shifted cubic kernel is integrable on the half-line. -/
theorem integrableOn_cubic_kernel {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ => hyperbolicWeight s / (cosh s + x) ^ 3) (Ioi 0) := by
  refine Integrable.mono' integrableOn_inv_cosh
    (continuous_cubic_kernel hx).aestronglyMeasurable (Eventually.of_forall (fun s => ?_))
  have hc := Real.cosh_pos s
  rw [Real.norm_of_nonneg (div_nonneg (hyperbolicWeight_nonneg s) (by positivity))]
  exact cubic_kernel_le hx s

/-- The complex derivative of the angular heat function away from zero. -/
private theorem hasDerivAt_angleHeat {a : ℂ} (ha : a ≠ 0) :
    HasDerivAt angleHeat (Complex.cos a * ((π : ℂ) ^ 2 / a - a) +
      Complex.sin a * (-(π : ℂ) ^ 2 / a ^ 2 - 1)) a := by
  have hinv : HasDerivAt (fun z : ℂ => (π : ℂ) ^ 2 / z - z) (-(π : ℂ) ^ 2 / a ^ 2 - 1) a := by
    have h := ((hasDerivAt_inv ha).const_mul ((π : ℂ) ^ 2)).sub (hasDerivAt_id a)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall (fun z => ?_))
    simp only [Pi.sub_apply, id_eq, div_eq_mul_inv]
  refine ((Complex.hasDerivAt_sin a).mul hinv).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ha] with z hz
  exact angleHeat_of_ne hz

/-- The second complex derivative of the angular heat function away from zero. -/
private theorem iteratedDeriv_two_angleHeat {a : ℂ} (ha : a ≠ 0) :
    iteratedDeriv 2 angleHeat a = -Complex.sin a * ((π : ℂ) ^ 2 / a - a) +
      2 * Complex.cos a * (-(π : ℂ) ^ 2 / a ^ 2 - 1) +
      Complex.sin a * (2 * (π : ℂ) ^ 2 / a ^ 3) := by
  have hinv : HasDerivAt (fun z : ℂ => (π : ℂ) ^ 2 / z - z) (-(π : ℂ) ^ 2 / a ^ 2 - 1) a := by
    have h := ((hasDerivAt_inv ha).const_mul ((π : ℂ) ^ 2)).sub (hasDerivAt_id a)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall (fun z => ?_))
    simp only [Pi.sub_apply, id_eq, div_eq_mul_inv]
  have hinv2 : HasDerivAt (fun z : ℂ => -(π : ℂ) ^ 2 / z ^ 2 - 1) (2 * (π : ℂ) ^ 2 / a ^ 3) a := by
    have h := (((hasDerivAt_pow 2 a).inv (pow_ne_zero 2 ha)).const_mul
      (-(π : ℂ) ^ 2)).sub_const 1
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall (fun z => ?_))
    · field_simp
      simp [mul_comm]
    · simp only [div_eq_mul_inv, Pi.inv_apply]
  have hfirst : deriv angleHeat =ᶠ[𝓝 a] fun z => Complex.cos z * ((π : ℂ) ^ 2 / z - z) +
      Complex.sin z * (-(π : ℂ) ^ 2 / z ^ 2 - 1) := by
    filter_upwards [isOpen_ne.mem_nhds ha] with z hz
    exact (hasDerivAt_angleHeat hz).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst.deriv_eq]
  have h := ((Complex.hasDerivAt_cos a).mul hinv).add ((Complex.hasDerivAt_sin a).mul hinv2)
  refine Eq.trans h.deriv ?_
  ring

/-- The angular pole coefficient is half the curvature of the edge heat profile. -/
theorem angular_pole_eq_curvature {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    secondSlope (anglePoleNumerator ((arccos x : ℝ) : ℂ)) ((arccos x : ℝ) : ℂ) =
      ((PairedAreas.edgeCurvature x / 2 : ℝ) : ℂ) := by
  have hθ : arccos x ∈ Ioo 0 π := ⟨arccos_pos.mpr hx.2, arccos_lt_pi.mpr hx.1⟩
  have hs : sin (arccos x) ≠ 0 := (sin_pos_of_mem_Ioo hθ).ne'
  have hθ0 : arccos x ≠ 0 := hθ.1.ne'
  have hc : cos (arccos x) = x := cos_arccos hx.1.le hx.2.le
  have ha : ((arccos x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0
  rw [secondSlope_anglePoleNumerator hθ, iteratedDeriv_two_angleHeat ha,
    (hasDerivAt_angleHeat ha).deriv, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  norm_cast
  rw [hc]
  unfold PairedAreas.edgeCurvature PairedAreas.angularSum PairedAreas.edgeSlope PairedAreas.arcDifference
    PairedAreas.edgeProfile PairedAreas.arcSine
  field_simp
  ring

/-- The angular Cauchy kernel is continuous along a horizontal line at height at least three. -/
private theorem continuous_horizontal {θ : ℝ} {T : ℝ} (hT : 3 ≤ |T|) :
    Continuous (fun x : ℝ => angleCauchyIntegrand θ ((x : ℂ) + (T : ℂ) * Complex.I)) := by
  have hline : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) := by fun_prop
  have hne (x : ℝ) :
      (Real.cos θ : ℂ) - Complex.cos ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := by
    rcases le_abs.mp hT with h | h
    · have hb := exp_div_eight_le_norm_cos_sub θ x T h
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb)
    · have hb := exp_div_eight_le_norm_cos_sub θ (-x) (-T) h
      have he : Complex.cos (((-x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
          Complex.cos ((x : ℂ) + (T : ℂ) * Complex.I) := by
        rw [← Complex.cos_neg]
        congr 1
        push_cast
        ring
      rw [he] at hb
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb)
  unfold angleCauchyIntegrand
  exact (((differentiable_angleHeat.continuous.comp hline).mul
    (Complex.continuous_sin.comp hline)).div
      ((continuous_const.sub (Complex.continuous_cos.comp hline)).pow 3)
      (fun x => pow_ne_zero 3 (hne x)))

/-- The vertical bank kernel is continuous. -/
private theorem continuous_boundary {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Continuous (boundaryCauchyValue θ) := by
  have hline : Continuous boundaryAngle := by
    unfold boundaryAngle
    fun_prop
  have hne (s : ℝ) : (Real.cos θ : ℂ) - Complex.cos (boundaryAngle s) ≠ 0 := by
    rw [cos_boundaryAngle]
    have h := boundaryCauchyDenominator_pos hθ s
    unfold boundaryCauchyDenominator at h
    intro h0
    have h1 : ((Real.cos θ + Real.cosh s : ℝ) : ℂ) = 0 := by
      rw [← h0]
      push_cast
      ring
    have h2 := Complex.ofReal_eq_zero.mp h1
    linarith
  change Continuous (fun s => angleCauchyIntegrand θ (boundaryAngle s))
  unfold angleCauchyIntegrand
  exact ((differentiable_angleHeat.continuous.comp hline).mul
    (Complex.continuous_sin.comp hline)).div
      ((continuous_const.sub (Complex.continuous_cos.comp hline)).pow 3)
      (fun s => pow_ne_zero 3 (hne s))

/-- The real part of the vertical integral is twice the integral over the upper half. -/
private theorem boundary_integral_re {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (T : ℝ) :
    (∫ s in (-T)..T, boundaryCauchyValue θ s).re =
      2 * ∫ s in (0 : ℝ)..T, (boundaryCauchyValue θ s).re := by
  have hc := continuous_boundary hθ
  have hre : Continuous (fun s => (boundaryCauchyValue θ s).re) :=
    Complex.continuous_re.comp hc
  have h1 : (∫ s in (-T)..T, boundaryCauchyValue θ s).re =
      ∫ s in (-T)..T, (boundaryCauchyValue θ s).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (-T) T)).symm
  have h2 : (∫ s in (-T)..(0 : ℝ), (boundaryCauchyValue θ s).re) =
      ∫ s in (0 : ℝ)..T, (boundaryCauchyValue θ s).re := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := T)
      (fun s => (boundaryCauchyValue θ s).re)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun s _ => boundaryCauchyValue_re_neg hθ s)
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
    (hre.intervalIntegrable (-T) 0) (hre.intervalIntegrable 0 T), h2]
  ring

/-- The two half rectangles join to the full rectangle, whose vertical sides
give equal contributions. -/
private theorem full_rectangle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) {T : ℝ} (hT : 3 ≤ T) :
    (∫ u in -π..π, angleCauchyIntegrand (arccos x) ((u : ℂ) - T * Complex.I)) -
        (∫ u in -π..π, angleCauchyIntegrand (arccos x) ((u : ℂ) + T * Complex.I)) +
        2 * Complex.I * (∫ s in (-T)..T, boundaryCauchyValue (arccos x) s) =
      2 * π * Complex.I * ((PairedAreas.edgeCurvature x : ℝ) : ℂ) := by
  have hθ : arccos x ∈ Ioo 0 π := ⟨arccos_pos.mpr hx.2, arccos_lt_pi.mpr hx.1⟩
  have hT0 : 0 < T := by linarith
  have hright := rectangleBoundary_angleCauchyIntegrand_right hθ (-T) T (by linarith) hT0
  have hleft := rectangleBoundary_angleCauchyIntegrand_left hθ (-T) T (by linarith) hT0
  rw [secondSlope_anglePoleNumerator_neg hθ, ← secondSlope_anglePoleNumerator hθ] at hleft
  rw [angular_pole_eq_curvature hx] at hright hleft
  have hlow : Continuous (fun u : ℝ => angleCauchyIntegrand (arccos x)
      ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) :=
    continuous_horizontal (by rw [abs_neg, abs_of_pos hT0]; exact hT)
  have hupp : Continuous (fun u : ℝ => angleCauchyIntegrand (arccos x)
      ((u : ℂ) + (T : ℂ) * Complex.I)) :=
    continuous_horizontal (by rw [abs_of_pos hT0]; exact hT)
  have hjoinl := intervalIntegral.integral_add_adjacent_intervals
    (hlow.intervalIntegrable (μ := volume) (-π) 0) (hlow.intervalIntegrable 0 π)
  have hjoinu := intervalIntegral.integral_add_adjacent_intervals
    (hupp.intervalIntegrable (μ := volume) (-π) 0) (hupp.intervalIntegrable 0 π)
  have hbankr : (∫ y in (-T)..T, angleCauchyIntegrand (arccos x) ((π : ℂ) + y * Complex.I)) =
      ∫ s in (-T)..T, boundaryCauchyValue (arccos x) s := rfl
  have hbankl : (∫ y in (-T)..T, angleCauchyIntegrand (arccos x)
      (((-π : ℝ) : ℂ) + y * Complex.I)) =
      -∫ s in (-T)..T, boundaryCauchyValue (arccos x) s := by
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (boundaryCauchyValue (arccos x))
    rw [neg_neg] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    change angleCauchyIntegrand (arccos x) (((-π : ℝ) : ℂ) + y * Complex.I) =
      -angleCauchyIntegrand (arccos x) (boundaryAngle (-y))
    rw [← angleCauchyIntegrand_neg]
    congr 1
    unfold boundaryAngle
    push_cast
    ring
  have hlowform : (∫ u in -π..π, angleCauchyIntegrand (arccos x) ((u : ℂ) - T * Complex.I)) =
      ∫ u in -π..π, angleCauchyIntegrand (arccos x) ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    congr 1
    push_cast
    ring
  unfold rectangleBoundary at hright hleft
  rw [hbankr] at hright
  rw [hbankl] at hleft
  simp only [smul_eq_mul] at hright hleft
  rw [hlowform, ← hjoinl, ← hjoinu]
  push_cast at hright hleft ⊢
  linear_combination hright + hleft

/-- The curvature of the edge heat profile is a positive integral. -/
theorem edgeCurvature_eq_integral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    PairedAreas.edgeCurvature x = 2 * ∫ s in Ioi (0 : ℝ), hyperbolicWeight s / (cosh s + x) ^ 3 := by
  have hx : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
  have hθ : arccos x ∈ Ioo 0 π := ⟨arccos_pos.mpr hx.2, arccos_lt_pi.mpr hx.1⟩
  have hc : cos (arccos x) = x := cos_arccos hx.1.le hx.2.le
  have hre (s : ℝ) : (boundaryCauchyValue (arccos x) s).re =
      π * (hyperbolicWeight s / (cosh s + x) ^ 3) := by
    rw [boundaryCauchyValue_re hθ]
    unfold boundaryCauchyDenominator hyperbolicWeight
    rw [hc]
    have h1 := Real.cosh_pos s
    field_simp
  have hform (T : ℝ) : (∫ s in (0 : ℝ)..T, (boundaryCauchyValue (arccos x) s).re) =
      π * ∫ s in (0 : ℝ)..T, hyperbolicWeight s / (cosh s + x) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun s _ => hre s)
  have hlim := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (integrableOn_cubic_kernel hx0)
    tendsto_id).const_mul (4 * π)
  have hhor := ((tendsto_integral_angleCauchyIntegrand_lower (arccos x)).sub
    (tendsto_integral_angleCauchyIntegrand_upper (arccos x)))
  have him := (Complex.continuous_im.tendsto _).comp hhor
  have hsum := him.add hlim
  have hconst : Tendsto (fun _ : ℝ => 2 * π * PairedAreas.edgeCurvature x) atTop
      (𝓝 (2 * π * PairedAreas.edgeCurvature x)) := tendsto_const_nhds
  have heq := tendsto_nhds_unique (hconst.congr' (by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    have h := congrArg Complex.im (full_rectangle hx hT)
    have hI (z : ℂ) : (2 * Complex.I * z).im = 2 * z.re := by simp
    have hR (r : ℝ) : (2 * (π : ℂ) * Complex.I * (r : ℂ)).im = 2 * π * r := by simp
    rw [Complex.add_im, hI, hR, boundary_integral_re hθ, hform] at h
    simp only [Function.comp_apply, id_eq]
    rw [← h]
    ring)) hsum
  rw [sub_zero, Complex.zero_im, zero_add] at heq
  have hpi := Real.pi_pos
  apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity)
  rw [heq]
  ring

end HearingTetrahedra.HeatPairs
