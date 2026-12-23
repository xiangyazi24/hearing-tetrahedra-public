/-
Parts of this file are adapted from the Arda development of Peter W. Murphy,
https://github.com/DrMurphyIsIn/Arda, files RHInBoxAnalytic.lean and DiffractionCore.lean in
telperion/examples/zeta_zero_localization/lean.
It is licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
Changes: the winding number and the Cauchy-Goursat lemma are restated for the boundary integral
defined below, and the integrability on the sides is a lemma of its own. The two logarithm lemmas
and the slope lemma are the original ones with other names of variables.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cauchy integrals on rectangles

This module gives the positively oriented boundary integral on a rectangle,
its winding number for an interior simple pole, the rectangle form of
Cauchy–Goursat, and the holomorphy of the slope of a holomorphic function.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real
open scoped Topology Interval

/-- The positively oriented boundary integral over a rectangle with real and
imaginary endpoint intervals. -/
def rectangleBoundary (sigma0 sigma1 T0 T1 : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in sigma0..sigma1, f (x + (T0 : ℂ) * I)) -
    (∫ x in sigma0..sigma1, f (x + (T1 : ℂ) * I)) +
      I • (∫ y in T0..T1, f ((sigma1 : ℂ) + y * I)) -
      I • (∫ y in T0..T1, f ((sigma0 : ℂ) + y * I))

/-- Integrability of a function along the four oriented sides of a rectangle. -/
def RectangleBoundaryIntegrable (sigma0 sigma1 T0 T1 : ℝ) (f : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + (T0 : ℂ) * I)) volume sigma0 sigma1 ∧
    IntervalIntegrable (fun x : ℝ => f (x + (T1 : ℂ) * I)) volume sigma0 sigma1 ∧
      IntervalIntegrable (fun y : ℝ => f ((sigma1 : ℂ) + y * I)) volume T0 T1 ∧
        IntervalIntegrable (fun y : ℝ => f ((sigma0 : ℂ) + y * I)) volume T0 T1

/-- Sums of rectangle-side integrable functions are rectangle-side integrable. -/
theorem RectangleBoundaryIntegrable.add {sigma0 sigma1 T0 T1 : ℝ} {f g : ℂ → ℂ}
    (hf : RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 f)
    (hg : RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 g) :
    RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 (fun z => f z + g z) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

/-- Constant multiples of rectangle-side integrable functions are integrable. -/
theorem RectangleBoundaryIntegrable.const_mul {sigma0 sigma1 T0 T1 : ℝ} {f : ℂ → ℂ}
    (hf : RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 f) (a : ℂ) :
    RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 (fun z => a * f z) :=
  ⟨hf.1.const_mul a, hf.2.1.const_mul a, hf.2.2.1.const_mul a, hf.2.2.2.const_mul a⟩

/-- A function continuous on an open neighborhood of a rectangle is integrable on its sides. -/
theorem RectangleBoundaryIntegrable.of_continuousOn {sigma0 sigma1 T0 T1 : ℝ}
    (hsig : sigma0 ≤ sigma1) (hT : T0 ≤ T1) {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (hsub : (Set.Icc sigma0 sigma1 ×ℂ Set.Icc T0 T1) ⊆ U) :
    RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 f := by
  have hmem_h : ∀ (c : ℝ), c ∈ Set.Icc T0 T1 →
      Set.MapsTo (fun t : ℝ => ((t : ℂ) + (c : ℂ) * I)) (Set.uIcc sigma0 sigma1)
        (Set.Icc sigma0 sigma1 ×ℂ Set.Icc T0 T1) := by
    intro c hc t ht
    rw [Set.uIcc_of_le hsig] at ht
    rw [Complex.mem_reProdIm]
    exact ⟨by simpa using ht, by simpa using hc⟩
  have hmem_v : ∀ (c : ℝ), c ∈ Set.Icc sigma0 sigma1 →
      Set.MapsTo (fun t : ℝ => ((c : ℂ) + (t : ℂ) * I)) (Set.uIcc T0 T1)
        (Set.Icc sigma0 sigma1 ×ℂ Set.Icc T0 T1) := by
    intro c hc t ht
    rw [Set.uIcc_of_le hT] at ht
    rw [Complex.mem_reProdIm]
    exact ⟨by simpa using hc, by simpa using ht⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) ((hmem_h T0 ⟨le_rfl, hT⟩).mono_right hsub))
  · exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) ((hmem_h T1 ⟨hT, le_rfl⟩).mono_right hsub))
  · exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) ((hmem_v sigma1 ⟨hsig, le_rfl⟩).mono_right hsub))
  · exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) ((hmem_v sigma0 ⟨le_rfl, hsig⟩).mono_right hsub))

/-- Addition distributes over rectangle boundary integrals. -/
theorem rectangleBoundary_add (sigma0 sigma1 T0 T1 : ℝ) {f g : ℂ → ℂ}
    (hf : RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 f)
    (hg : RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 g) :
    rectangleBoundary sigma0 sigma1 T0 T1 (fun z => f z + g z) =
      rectangleBoundary sigma0 sigma1 T0 T1 f + rectangleBoundary sigma0 sigma1 T0 T1 g := by
  unfold rectangleBoundary
  rw [intervalIntegral.integral_add hf.1 hg.1,
    intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_add]
  ring

/-- Multiplication by a constant factors out of a rectangle boundary integral. -/
theorem rectangleBoundary_const_mul (sigma0 sigma1 T0 T1 : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    rectangleBoundary sigma0 sigma1 T0 T1 (fun z => a * f z) =
      a * rectangleBoundary sigma0 sigma1 T0 T1 f := by
  simp only [rectangleBoundary, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- Functions equal on the four parametrized sides have equal rectangle boundary integrals. -/
theorem rectangleBoundary_congr_sides (sigma0 sigma1 T0 T1 : ℝ) {f g : ℂ → ℂ}
    (hbot : ∀ x ∈ Set.uIcc sigma0 sigma1, f (x + (T0 : ℂ) * I) = g (x + (T0 : ℂ) * I))
    (htop : ∀ x ∈ Set.uIcc sigma0 sigma1, f (x + (T1 : ℂ) * I) = g (x + (T1 : ℂ) * I))
    (hright : ∀ y ∈ Set.uIcc T0 T1, f ((sigma1 : ℂ) + y * I) = g ((sigma1 : ℂ) + y * I))
    (hleft : ∀ y ∈ Set.uIcc T0 T1, f ((sigma0 : ℂ) + y * I) = g ((sigma0 : ℂ) + y * I)) :
    rectangleBoundary sigma0 sigma1 T0 T1 f = rectangleBoundary sigma0 sigma1 T0 T1 g := by
  have hb : (∫ x in sigma0..sigma1, f (x + (T0 : ℂ) * I)) =
      ∫ x in sigma0..sigma1, g (x + (T0 : ℂ) * I) :=
    intervalIntegral.integral_congr hbot
  have ht : (∫ x in sigma0..sigma1, f (x + (T1 : ℂ) * I)) =
      ∫ x in sigma0..sigma1, g (x + (T1 : ℂ) * I) :=
    intervalIntegral.integral_congr htop
  have hr : (∫ y in T0..T1, f ((sigma1 : ℂ) + y * I)) =
      ∫ y in T0..T1, g ((sigma1 : ℂ) + y * I) :=
    intervalIntegral.integral_congr hright
  have hl : (∫ y in T0..T1, f ((sigma0 : ℂ) + y * I)) =
      ∫ y in T0..T1, g ((sigma0 : ℂ) + y * I) :=
    intervalIntegral.integral_congr hleft
  unfold rectangleBoundary
  rw [hb, ht, hr, hl]

/-- The logarithm jump across the negative real axis below the axis. -/
private theorem log_neg_sub_im_neg (x : ℂ) (hx : x.im < 0) :
    Complex.log (-x) - Complex.log x = ↑π * I := by
  refine Complex.ext ?_ ?_
  · simp [Complex.log_re, norm_neg]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hx]

/-- The logarithm jump across the negative real axis above the axis. -/
private theorem log_neg_sub_im_pos (x : ℂ) (hx : 0 < x.im) :
    Complex.log (-x) - Complex.log x = -(↑π * I) := by
  refine Complex.ext ?_ ?_
  · simp [Complex.log_re, norm_neg]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hx]

/-- The simple pole at an interior point has rectangle winding number one. -/
theorem rectangleBoundary_inv (sigma0 sigma1 T0 T1 : ℝ) (rho : ℂ)
    (hre0 : sigma0 < rho.re) (hre1 : rho.re < sigma1)
    (him0 : T0 < rho.im) (him1 : rho.im < T1) :
    rectangleBoundary sigma0 sigma1 T0 T1 (fun z => (z - rho)⁻¹) = 2 * π * I := by
  have hσ : sigma0 ≤ sigma1 := le_of_lt (lt_trans hre0 hre1)
  have hTle : T0 ≤ T1 := le_of_lt (lt_trans him0 him1)
  have horiz : ∀ c : ℂ, (∀ x : ℝ, ((↑x + c) - rho).im ≠ 0) →
      (∫ x in sigma0..sigma1, ((↑x + c) - rho)⁻¹) =
        Complex.log ((↑sigma1 + c) - rho) - Complex.log ((↑sigma0 + c) - rho) := by
    intro c hc
    have hderiv : ∀ x ∈ Set.uIcc sigma0 sigma1,
        HasDerivAt (fun x : ℝ => Complex.log ((↑x + c) - rho)) (((↑x + c) - rho)⁻¹) x := by
      intro x _
      have hpath : HasDerivAt (fun x : ℝ => ((↑x : ℂ) + c) - rho) 1 x := by
        have h1 : HasDerivAt (fun x : ℝ => (↑x : ℂ)) 1 x := by
          simpa using (hasDerivAt_id x).ofReal_comp
        exact (h1.add_const c).sub_const rho
      have hslit : ((↑x + c) - rho) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        exact Or.inr (hc x)
      have hd := hpath.clog_real hslit
      rwa [one_div] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_]
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
    rw [sub_ne_zero]
    intro h
    exact hc x (by rw [h]; simp)
  have vert : ∀ c : ℂ, (∀ y : ℝ, ((c + ↑y * I) - rho) ∈ Complex.slitPlane) →
      I • (∫ y in T0..T1, ((c + ↑y * I) - rho)⁻¹) =
        Complex.log ((c + ↑T1 * I) - rho) - Complex.log ((c + ↑T0 * I) - rho) := by
    intro c hslit
    rw [← intervalIntegral.integral_smul]
    have hderiv : ∀ y ∈ Set.uIcc T0 T1,
        HasDerivAt (fun y : ℝ => Complex.log ((c + ↑y * I) - rho))
          (I • ((c + ↑y * I) - rho)⁻¹) y := by
      intro y _
      have hpath : HasDerivAt (fun y : ℝ => (c + (↑y : ℂ) * I) - rho) I y := by
        have h1 : HasDerivAt (fun y : ℝ => (↑y : ℂ)) 1 y := by
          simpa using (hasDerivAt_id y).ofReal_comp
        have h2 : HasDerivAt (fun y : ℝ => (↑y : ℂ) * I) I y := by
          simpa using h1.mul_const I
        exact (h2.const_add c).sub_const rho
      have hd := hpath.clog_real (hslit y)
      rwa [div_eq_mul_inv, ← smul_eq_mul] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_]
    apply Continuous.intervalIntegrable
    refine (Continuous.inv₀ (by fun_prop) (fun y => ?_)).const_smul I
    have hy := hslit y
    rw [Complex.mem_slitPlane_iff] at hy
    intro h
    rw [h] at hy
    simp at hy
  have hbot := horiz ((T0 : ℂ) * I) (by
    intro x
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]
    simp
    linarith)
  have htop := horiz ((T1 : ℂ) * I) (by
    intro x
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]
    simp
    linarith)
  have hright := vert ((sigma1 : ℝ) : ℂ) (by
    intro y
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    simp
    linarith)
  have hleftJ : I • (∫ y in T0..T1, (((sigma0 : ℂ) + ↑y * I) - rho)⁻¹) =
      Complex.log (rho - ((sigma0 : ℂ) + ↑T1 * I)) -
        Complex.log (rho - ((sigma0 : ℂ) + ↑T0 * I)) := by
    rw [← intervalIntegral.integral_smul]
    have hderiv : ∀ y ∈ Set.uIcc T0 T1,
        HasDerivAt (fun y : ℝ => Complex.log (rho - ((sigma0 : ℂ) + ↑y * I)))
          (I • (((sigma0 : ℂ) + ↑y * I) - rho)⁻¹) y := by
      intro y _
      have hpath : HasDerivAt (fun y : ℝ => rho - ((sigma0 : ℂ) + (↑y : ℂ) * I)) (-I) y := by
        have h1 : HasDerivAt (fun y : ℝ => (↑y : ℂ)) 1 y := by
          simpa using (hasDerivAt_id y).ofReal_comp
        have h2 : HasDerivAt (fun y : ℝ => (↑y : ℂ) * I) I y := by
          simpa using h1.mul_const I
        exact (h2.const_add ((sigma0 : ℂ))).const_sub rho
      have hslit : (rho - ((sigma0 : ℂ) + ↑y * I)) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im]
        simp
        linarith
      have hd := hpath.clog_real hslit
      have hval : (-I) / (rho - ((sigma0 : ℂ) + ↑y * I)) =
          I • (((sigma0 : ℂ) + ↑y * I) - rho)⁻¹ := by
        rw [smul_eq_mul, div_eq_mul_inv,
          show rho - ((sigma0 : ℂ) + ↑y * I) = -(((sigma0 : ℂ) + ↑y * I) - rho) from by ring,
          inv_neg]
        ring
      rwa [hval] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_]
    apply Continuous.intervalIntegrable
    refine (Continuous.inv₀ (by fun_prop) (fun y => ?_)).const_smul I
    rw [sub_ne_zero]
    intro h
    have hre : (((sigma0 : ℂ) + ↑y * I)).re = rho.re := by rw [h]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im] at hre
    simp at hre
    linarith
  unfold rectangleBoundary
  rw [hbot, htop, hright, hleftJ,
    show rho - ((sigma0 : ℂ) + ↑T1 * I) = -((↑sigma0 + (T1 : ℂ) * I) - rho) from by ring,
    show rho - ((sigma0 : ℂ) + ↑T0 * I) = -((↑sigma0 + (T0 : ℂ) * I) - rho) from by ring]
  have hAim : ((↑sigma0 + (T0 : ℂ) * I) - rho).im < 0 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]
    simp
    linarith
  have hDim : 0 < ((↑sigma0 + (T1 : ℂ) * I) - rho).im := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]
    simp
    linarith
  linear_combination log_neg_sub_im_neg ((↑sigma0 + (T0 : ℂ) * I) - rho) hAim -
    log_neg_sub_im_pos ((↑sigma0 + (T1 : ℂ) * I) - rho) hDim

/-- Cauchy–Goursat for a function complex differentiable on a closed rectangle. -/
theorem rectangleBoundary_eq_zero_of_differentiableOn
    (sigma0 sigma1 T0 T1 : ℝ) (hsig : sigma0 ≤ sigma1) (hT : T0 ≤ T1) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Set.Icc sigma0 sigma1 ×ℂ Set.Icc T0 T1)) :
    rectangleBoundary sigma0 sigma1 T0 T1 f = 0 := by
  have key := integral_boundary_rect_eq_zero_of_differentiableOn f
    ((sigma0 : ℂ) + (T0 : ℂ) * I) ((sigma1 : ℂ) + (T1 : ℂ) * I)
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at key
  norm_num at key ⊢
  rw [Set.uIcc_of_le hsig, Set.uIcc_of_le hT] at key
  exact key hf

/-- The derivative slope of a holomorphic function is holomorphic on an open set. -/
theorem differentiableOn_dslope_of_isOpen {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} {rho : ℂ}
    (hrho : rho ∈ U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (dslope g rho) U := by
  intro z hz
  by_cases hzrho : z = rho
  · subst hzrho
    obtain ⟨p, hp⟩ := (hg.analyticOnNhd hU) z hz
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt.differentiableWithinAt
  · exact ((differentiableAt_dslope_of_ne hzrho).mpr
      (hg.differentiableAt (hU.mem_nhds hz))).differentiableWithinAt

end HearingTetrahedra.EdgeHeat
