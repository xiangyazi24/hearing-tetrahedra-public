import HearingTetrahedra.Wave.GlideCoordinates

/-!
# Compact amplitudes in the glide chart

The inverse chart is only needed on the fixed interval from minus one to one.
The physical cutoff already vanishes when the absolute normal coordinate is
between three quarters and one. This margin, not smoothness of a sharp
indicator, makes zero extension smooth.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff SchwartzMap FourierTransform

namespace HearingTetrahedra.Wave.GlideAmplitude

open GlideCoordinates QuadraticPhase

private lemma sq_bound {u : ℝ} (h : |u| ≤ 1) : u^2 ≤ 1 := by
  have hb := abs_le.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1 + u by linarith [hb.1])]

private lemma collar_weight {u : ℝ} (h : 3/4 ≤ |u|) (h' : |u| ≤ 1) :
    Rigidity.glideWeight (coord u) = 0 := by
  have hs := sq_bound h'
  have hp : 0 ≤ 1 - u^2/4 := by linarith
  have hr : 3/4 ≤ Real.sqrt (1-u^2/4) := by
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (1-u^2/4)]
  have hT : 1/2 ≤ |coord u| := by
    rw [coord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [mul_le_mul h hr (by norm_num : (0:ℝ) ≤ 3/4) (abs_nonneg u)]
  apply Rigidity.glideBump.zero_of_le_dist
  simpa [Rigidity.glideBump, Real.dist_eq] using hT

/-- The Jacobian-weighted amplitude with zero extension. The parameter is
the remaining smooth factor written in normal coordinates. -/
def amplitude (q : ℝ → ℝ) (u : ℝ) : ℂ :=
  if |u| < 1 then ((jac u * q u * Rigidity.glideWeight (coord u) : ℝ) : ℂ) else 0

/-- A quantitative open collar on which the extended amplitude vanishes. -/
theorem zero_in_collar (q : ℝ → ℝ) {u : ℝ} (h : 3/4 ≤ |u|) : amplitude q u = 0 := by
  by_cases h' : |u| < 1
  · simp [amplitude, h', collar_weight h h'.le]
  · simp [amplitude, h']

private lemma agrees (q : ℝ → ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    amplitude q u = ((jac u * q u * Rigidity.glideWeight (coord u) : ℝ) : ℂ) := by
  by_cases h : |u| < 1
  · simp [amplitude, h]
  · have hc : 3/4 ≤ |u| := by linarith [le_of_not_gt h]
    simp [amplitude, h, collar_weight hc hu]

/-- A compact support independent of both frequency and the multiplier. -/
theorem amplitude_compact (q : ℝ → ℝ) : HasCompactSupport (amplitude q) := by
  apply HasCompactSupport.intro (K := Set.Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  have h : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
  apply zero_in_collar
  linarith [lt_of_not_ge h]

/-- Zero extension preserves all derivatives, for every smooth multiplier. -/
theorem amplitude_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (amplitude q) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : |u| < 1
  · have hp : 0 < 1-u^2/4 := by linarith [sq_bound h.le]
    have hd : ContDiffAt ℝ ∞ (fun t : ℝ => 1-t^2/4) u := by fun_prop
    have hr := hd.sqrt hp.ne'
    have ht : ContDiffAt ℝ ∞ coord u := contDiffAt_id.mul hr
    have hj : ContDiffAt ℝ ∞ jac u := by
      unfold jac
      exact (show ContDiffAt ℝ ∞ (fun t : ℝ => 1-t^2/2) u by fun_prop).div hr
        (Real.sqrt_pos.2 hp).ne'
    have hw : ContDiff ℝ ∞ Rigidity.glideWeight := Rigidity.glideBump.contDiff
    have ha := Complex.ofRealCLM.contDiff.contDiffAt.comp u
      ((hj.mul hq.contDiffAt).mul (hw.contDiffAt.comp u ht))
    apply ha.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with t h'
    simp [amplitude, h']
  · have h' : 3/4 < |u| := by linarith [not_lt.mp h]
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h'] with t ht
    exact zero_in_collar q ht.le

/-- At the stationary point the Jacobian and the physical bump are both one. -/
theorem amplitude_zero (q : ℝ → ℝ) : amplitude q 0 = (q 0 : ℂ) := by
  have hw : Rigidity.glideWeight 0 = 1 := Rigidity.glideWeight_near_one.eq_of_nhds
  simp [amplitude, coord, jac, hw]

/-- Frequency in the Fourier convention used by the quadratic-phase estimate. -/
def freq (L k : ℝ) : ℝ := k*L/(2*Real.pi)

private lemma kernel_freq (L k u : ℝ) :
    kernel (I * (freq L k : ℂ)) u =
      Complex.exp (I * ((-(k*L)*u^2/2 : ℝ) : ℂ)) := by
  unfold kernel freq
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

/-- The exact passage from a physical multiplier to its full-line quadratic
pairing. The matching condition concerns only the explicit chart on its
compact interval; no oscillatory or asymptotic equality is assumed. -/
theorem pairing_eq (L k : ℝ) (p : ℝ → ℂ) (q : ℝ → ℝ) (hp : Continuous p)
    (hm : ∀ u : ℝ, |u| ≤ 1 → p (coord u) = (q u : ℂ)) :
    (∫ x : ℝ, p x * reduced L k x) = pairing (I * (freq L k : ℂ)) (amplitude q) := by
  let g : ℝ → ℂ := fun u => kernel (I * (freq L k : ℂ)) u * amplitude q u
  have hs : Function.support g ⊆ Set.Ioc (-1:ℝ) 1 := by
    intro x hx
    have h : |x| < 3/4 := lt_of_not_ge (fun he => hx (by simp [g, zero_in_collar q he]))
    have hh := abs_lt.mp h
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [reduced_chart L k p hp]
  change _ = ∫ u : ℝ, g u
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
  have hb := abs_le.mpr hu
  simp only [g, kernel_freq, agrees q hb, hm u hb, Complex.ofReal_mul]
  ring

/-- Amplitude from differentiating the prefactor. -/
def plain : ℝ → ℝ := fun _ => 1

/-- Amplitude from differentiating the exponential. -/
def raised : ℝ → ℝ := fun u => 1 - u^2/2

/-- The two compact smooth amplitudes as Schwartz functions. -/
def test (q : ℝ → ℝ) (h : ContDiff ℝ ∞ q) : SchwartzMap ℝ ℂ :=
  (amplitude_compact q).toSchwartzMap (amplitude_smooth h)

/-- Exact identification of the published glide profile with two quadratic
pairings at the same scaled frequency. -/
theorem profile_pairings (L k : ℝ) :
    Rigidity.demodulatedGlide L k =
      (((k*L : ℝ) : ℂ) * pairing (I * (freq L k : ℂ)) (amplitude raised) -
        I * pairing (I * (freq L k : ℂ)) (amplitude plain)) / (2 * (Real.pi : ℂ)) := by
  have ha := pairing_eq L k (fun _ => 1) plain continuous_const
    (fun _ _ => by simp [plain])
  have hb := pairing_eq L k (fun x => (height x : ℂ)) raised
    (by unfold height; fun_prop)
    (fun u hu => by rw [height_coord hu]; rfl)
  rw [demodulated_eq, hb]
  simpa only [one_mul] using congrArg
    (fun z : ℂ => (((k*L : ℝ) : ℂ) * pairing (I * (freq L k : ℂ)) (amplitude raised) -
      I*z)/(2*(Real.pi : ℂ))) ha

/-- Both stationary moments are exactly one, not just nonzero. -/
theorem zeroth_moment (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    moment (𝓕⁻ (test q hq)) 0 = (q 0 : ℂ) := by
  rw [moment_zero]
  exact amplitude_zero q

end HearingTetrahedra.Wave.GlideAmplitude
