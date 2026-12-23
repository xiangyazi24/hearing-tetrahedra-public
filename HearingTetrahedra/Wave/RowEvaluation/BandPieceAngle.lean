import HearingTetrahedra.Wave.GlideCoordinates
import HearingTetrahedra.Wave.ImageEvaluation.FreeChainDecay
import HearingTetrahedra.Wave.ImageEvaluation.GradientDecay
import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights
import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The glide profile in the angular variable

The trace of a band of parallel closed rays is an integral over the angle between the covector and
the direction of the rays. Up to rapid decay this integral is a multiple of the glide profile. The
two amplitudes agree near the only critical angle after one integration by parts.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation (rapidDecay_of_eq rapidDecay_pow_mul)

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The glide profile as one integral. -/
theorem glideProfile_eq_integral {L : ℝ} (hL : L ≠ 0) (k : ℝ) :
    ((2 * Real.pi / L : ℝ) : ℂ) * glideProfile L k =
      ∫ τ : ℝ, ((k * Real.sqrt (1 - τ ^ 2) : ℝ) - Complex.I / L) *
        (wave k (L * Real.sqrt (1 - τ ^ 2)) * (glideWeight τ : ℂ)) := by
  have hc : Continuous (GlideCoordinates.wave L k) := by
    have hw := (glideWeight_smooth 1).continuous
    unfold GlideCoordinates.wave GlideCoordinates.height
    fun_prop
  have hs : HasCompactSupport (GlideCoordinates.wave L k) :=
    (glideWeight_compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left
  have hi : Integrable (GlideCoordinates.wave L k) := hc.integrable_of_hasCompactSupport hs
  have hh : Continuous fun τ => ((GlideCoordinates.height τ : ℝ) : ℂ) := by
    unfold GlideCoordinates.height
    fun_prop
  have hi2 : Integrable fun τ => ((GlideCoordinates.height τ : ℝ) : ℂ) *
      GlideCoordinates.wave L k τ :=
    (hh.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) k := by
    simpa using (hasDerivAt_id k).ofReal_comp
  have hd := (hid.mul (GlideCoordinates.waveIntegral_hasDerivAt L k)).deriv
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have h1 : glideProfile L k = -(Complex.I / (2 * (Real.pi : ℂ))) * deriv
      (fun t : ℝ => (t : ℂ) * ∫ x : ℝ, GlideCoordinates.wave L t x) k := rfl
  have h2 : deriv (fun t : ℝ => (t : ℂ) * ∫ x : ℝ, GlideCoordinates.wave L t x) k = _ := hd
  have h3 : ∫ x, GlideCoordinates.slope L k x = (Complex.I * (L : ℂ)) *
      ∫ x, ((GlideCoordinates.height x : ℝ) : ℂ) * GlideCoordinates.wave L k x := by
    rw [← integral_const_mul]
    rfl
  have h4 : ∫ τ : ℝ, ((k * Real.sqrt (1 - τ ^ 2) : ℝ) - Complex.I / L) *
        (wave k (L * Real.sqrt (1 - τ ^ 2)) * (glideWeight τ : ℂ)) =
      (k : ℂ) * (∫ x, ((GlideCoordinates.height x : ℝ) : ℂ) * GlideCoordinates.wave L k x) -
        Complex.I / L * ∫ x, GlideCoordinates.wave L k x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi2.const_mul _) (hi.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [GlideCoordinates.wave, GlideCoordinates.height, wave]
    push_cast
    ring_nf
  rw [h1, h2, h3, h4]
  generalize (∫ x : ℝ, GlideCoordinates.wave L k x) = W
  generalize (∫ x, ((GlideCoordinates.height x : ℝ) : ℂ) * GlideCoordinates.wave L k x) = H
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A smooth amplitude with support in the open half circle that vanishes near the angle zero gives
a rapidly decaying integral. -/
theorem rapidDecay_angle {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (h0 : g =ᶠ[𝓝 0] 0) :
    RapidDecay fun k => ∫ x, wave k (L * Real.cos x) * g x := by
  have hc : HasCompactSupport g :=
    (isCompact_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)).of_isClosed_subset
      (isClosed_tsupport g) (hs.trans Ioo_subset_Icc_self)
  refine rapidDecay_nonstationary volume isOpen_univ
    ((contDiff_const.mul Real.contDiff_cos).contDiffOn) hg hc (subset_univ _) 1 fun z hz => ?_
  have h1 : HasDerivAt (fun x => L * Real.cos x) (L * -Real.sin z) z :=
    (Real.hasDerivAt_cos z).const_mul L
  rw [h1.hasFDerivAt.fderiv]
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr h0) hz
  have h2 := hs hz
  have h3 : Real.sin z ≠ 0 := by
    intro h
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [h2.1, Real.pi_pos])
      (by linarith [h2.2, Real.pi_pos])] at h
    exact hz0 h
  simpa using ⟨hL.ne', h3⟩

/-- One integration by parts in the angle. -/
theorem integral_angle_parts {L : ℝ} (hL : L ≠ 0) {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) (k : ℝ) :
    ∫ x, wave k (L * Real.cos x) * (Complex.I / L * (Real.cos x * V x)) =
      -∫ x, wave k (L * Real.cos x) *
        (Complex.I / L * (Real.sin x * deriv V x) + k * (Real.sin x ^ 2 * V x)) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hV' : ContDiff ℝ ∞ (deriv V) := hV.iterate_deriv 1
  have hw : Continuous fun x => wave k (L * Real.cos x) :=
    (contDiff_wave k).continuous.comp (by fun_prop)
  have hcos : Continuous fun x : ℝ => ((Real.cos x : ℝ) : ℂ) := by fun_prop
  have hsin : Continuous fun x : ℝ => ((Real.sin x : ℝ) : ℂ) := by fun_prop
  have hd (x : ℝ) : HasDerivAt
      (fun x => Complex.I / L * (wave k (L * Real.cos x) * (Real.sin x * V x)))
      (wave k (L * Real.cos x) * (Complex.I / L * (Real.cos x * V x)) +
        wave k (L * Real.cos x) *
          (Complex.I / L * (Real.sin x * deriv V x) + k * (Real.sin x ^ 2 * V x))) x := by
    have h1 : HasDerivAt (fun x => L * Real.cos x) (L * -Real.sin x) x :=
      (Real.hasDerivAt_cos x).const_mul L
    have h2 := (hasDerivAt_wave k (L * Real.cos x)).scomp x h1
    have h3 := (hV.differentiable (by simp) x).hasDerivAt
    have h4 := (Real.hasDerivAt_sin x).ofReal_comp
    refine ((h2.mul (h4.mul h3)).const_mul (Complex.I / (L : ℂ))).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Complex.real_smul]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have i1 : Integrable fun x => wave k (L * Real.cos x) * (Complex.I / L * (Real.cos x * V x)) :=
    (hw.mul (continuous_const.mul (hcos.mul hV.continuous))).integrable_of_hasCompactSupport
      hc.mul_left.mul_left.mul_left
  have i2 : Integrable fun x => wave k (L * Real.cos x) *
      (Complex.I / L * (Real.sin x * deriv V x) + k * (Real.sin x ^ 2 * V x)) :=
    (hw.mul ((continuous_const.mul (hsin.mul hV'.continuous)).add (continuous_const.mul
      ((hsin.pow 2).mul hV.continuous)))).integrable_of_hasCompactSupport
      (hc.deriv.mul_left.mul_left.add hc.mul_left.mul_left).mul_left
  have i3 : Integrable fun x => Complex.I / L * (wave k (L * Real.cos x) * (Real.sin x * V x)) :=
    (continuous_const.mul (hw.mul (hsin.mul hV.continuous))).integrable_of_hasCompactSupport
      hc.mul_left.mul_left.mul_left
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.add i2) i3
  rw [integral_add i1 i2] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The cosine is bounded below by a positive number where the window does not vanish. -/
theorem exists_angle_bump {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ} (hs : tsupport ρ ⊆ Ioi 0) :
    ∃ B : ContDiffBump (0 : ℝ), Real.pi / 6 ≤ B.rIn ∧ B.rOut < Real.pi / 2 ∧
      ∀ x, |x| ≤ Real.pi → L * Real.cos x ∈ tsupport ρ → |x| ≤ B.rIn := by
  have hpi := Real.pi_pos
  let S : Set ℝ := Icc (-Real.pi) Real.pi ∩ (fun x => L * Real.cos x) ⁻¹' tsupport ρ
  have hS : IsCompact S := isCompact_Icc.inter_right ((isClosed_tsupport ρ).preimage (by fun_prop))
  have hb : ∃ r < Real.pi / 2, ∀ x ∈ S, |x| ≤ r := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨0, by positivity, fun x hx => by simp [h] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn h (f := fun x => |x|) (by fun_prop)
      refine ⟨|x₀|, ?_, fun x hx => hmax hx⟩
      by_contra hcon
      have h1 : 0 < L * Real.cos x₀ := hs hx₀.2
      have h2 : Real.cos |x₀| ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hcon)
        (by linarith [abs_le.mpr hx₀.1])
      rw [Real.cos_abs] at h2
      nlinarith
  obtain ⟨r, hr, hrS⟩ := hb
  let r₁ := max r (Real.pi / 6)
  have h1 : r₁ < Real.pi / 2 := max_lt hr (by linarith)
  have h2 : 0 < r₁ := lt_max_of_lt_right (by positivity)
  refine ⟨⟨r₁, (r₁ + Real.pi / 2) / 2, h2, by linarith⟩, le_max_right _ _, ?_, fun x hx hx' => ?_⟩
  · change (r₁ + Real.pi / 2) / 2 < Real.pi / 2
    linarith
  · exact (hrS x ⟨abs_le.mp hx, hx'⟩).trans (le_max_left _ _)

/-- An integral over the circle with a cutoff is an integral over the line. -/
theorem integral_angle_cut {f : ℝ → ℂ} {B : ContDiffBump (0 : ℝ)} (hB : B.rOut < Real.pi / 2)
    {r : ℝ} (hr : Real.pi / 2 ≤ r) (h : ∀ x, |x| ≤ r → B.rIn < |x| → f x = 0) :
    ∫ x in (-r)..r, f x = ∫ x, (B x : ℂ) * f x := by
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have h1 : ∫ x in Icc (-r) r, f x = ∫ x in Icc (-r) r, (B x : ℂ) * f x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    by_cases hx1 : |x| ≤ B.rIn
    · rw [B.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx1), Complex.ofReal_one, one_mul]
    · rw [h x (abs_le.mpr hx) (not_le.mp hx1), mul_zero]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have h2 : r < |x| := by
    by_contra h3
    exact hx (abs_le.mp (not_lt.mp h3))
  rw [B.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; linarith), Complex.ofReal_zero, zero_mul]

/-- The glide profile as an integral over the angle. -/
theorem glideProfile_eq_angle {L : ℝ} (hL : L ≠ 0) {B : ContDiffBump (0 : ℝ)}
    (h₁ : Real.pi / 6 ≤ B.rIn) (h₂ : B.rOut < Real.pi / 2) (k : ℝ) :
    ((2 * Real.pi / L : ℝ) : ℂ) * glideProfile L k =
      ∫ x, wave k (L * Real.cos x) * ((k * Real.cos x - Complex.I / L) *
        (Real.cos x * ((B x : ℂ) * (glideWeight (Real.sin x) : ℂ)))) := by
  have hpi := Real.pi_pos
  let F : ℝ → ℂ := fun τ => ((k * Real.sqrt (1 - τ ^ 2) : ℝ) - Complex.I / L) *
        (wave k (L * Real.sqrt (1 - τ ^ 2)) * (glideWeight τ : ℂ))
  have hF : Continuous F := by
    have h3 := (glideWeight_smooth 1).continuous
    have h4 := (contDiff_wave k).continuous
    simp only [F]
    fun_prop
  have hzero (τ : ℝ) (h : 1 / 2 ≤ |τ|) : glideWeight τ = 0 :=
    glideBump.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      exact h)
  have h5 : ∫ τ, F τ = ∫ τ in (-1)..1, F τ := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h2 : 1 < |x| := by
      by_contra h3
      exact hx (abs_le.mp (not_lt.mp h3))
    simp [F, hzero x (by linarith)]
  have h6 : ∫ τ in (-1)..1, F τ =
      ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x • F (Real.sin x) := by
    have := intervalIntegral.integral_deriv_smul_comp (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos) (g := F) (fun x _ => Real.hasDerivAt_sin x)
      Real.continuous_cos.continuousOn hF
    rw [Real.sin_neg, Real.sin_pi_div_two] at this
    exact this.symm
  rw [glideProfile_eq_integral hL k]
  change ∫ τ, F τ = _
  rw [h5, h6, integral_angle_cut h₂ le_rfl]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    by_cases hx : |x| ≤ Real.pi / 2
    · have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc (abs_le.mp hx)
      have h7 : Real.sqrt (1 - Real.sin x ^ 2) = Real.cos x := by
        rw [← Real.cos_sq', Real.sqrt_sq hcos]
      simp only [F, h7, Complex.real_smul]
      push_cast
      ring
    · rw [B.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; linarith [not_le.mp hx])]
      simp
  · intro x hx hx'
    have h8 : 1 / 2 ≤ |Real.sin x| := by
      have h9 : Real.sin (Real.pi / 6) ≤ Real.sin |x| :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx (by linarith)
      rw [Real.sin_pi_div_six] at h9
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
      exact h9
    simp [F, hzero _ h8]

/-- **The integral over the angle is a multiple of the glide profile.** -/
theorem rapidDecay_angle_sub_glide {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ Ioi 0) (h1 : ρ =ᶠ[𝓝 L] 1) :
    RapidDecay fun k => (∫ x in (-Real.pi)..Real.pi, wave k (L * Real.cos x) *
      (k * ρ (L * Real.cos x) - Complex.I * deriv ρ (L * Real.cos x))) -
        ((2 * Real.pi / L : ℝ) : ℂ) * glideProfile L k := by
  have hpi := Real.pi_pos
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_angle_bump hL hs
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := hρ.iterate_deriv 1
  let A₁ : ℝ → ℂ := fun x => (B x : ℂ) * (ρ (L * Real.cos x) : ℂ)
  let A₂ : ℝ → ℂ := fun x => (B x : ℂ) * ((deriv ρ (L * Real.cos x) : ℝ) : ℂ)
  let V : ℝ → ℂ := fun x => (B x : ℂ) * (glideWeight (Real.sin x) : ℂ)
  have hBs : ContDiff ℝ ∞ fun x => (B x : ℂ) := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hBc : HasCompactSupport fun x => (B x : ℂ) :=
    B.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have hLc : ContDiff ℝ ∞ fun x => L * Real.cos x := contDiff_const.mul Real.contDiff_cos
  have hA₁ : ContDiff ℝ ∞ A₁ := hBs.mul (Complex.ofRealCLM.contDiff.comp (hρ.comp hLc))
  have hA₂ : ContDiff ℝ ∞ A₂ := hBs.mul (Complex.ofRealCLM.contDiff.comp (hρ'.comp hLc))
  have hϖ : ContDiff ℝ ∞ glideWeight := glideBump.contDiff
  have hV : ContDiff ℝ ∞ V := hBs.mul (Complex.ofRealCLM.contDiff.comp (hϖ.comp Real.contDiff_sin))
  have hV' : ContDiff ℝ ∞ (deriv V) := hV.iterate_deriv 1
  have cA₁ : HasCompactSupport A₁ := hBc.mul_right
  have cA₂ : HasCompactSupport A₂ := hBc.mul_right
  have cV : HasCompactSupport V := hBc.mul_right
  have hsub (f : ℝ → ℂ) : tsupport (fun x => (B x : ℂ) * f x) ⊆
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h2 : tsupport (fun x => (B x : ℂ) * f x) ⊆ tsupport B :=
      closure_mono fun x hx hx' => hx (by simp [hx'])
    refine h2.trans ?_
    rw [B.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have hB0 : ∀ᶠ x in 𝓝 (0 : ℝ), B x = 1 := B.eventuallyEq_one
  have hcos0 : Tendsto (fun x => L * Real.cos x) (𝓝 0) (𝓝 L) := by
    have : ContinuousAt (fun x => L * Real.cos x) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have hsin0 : Tendsto Real.sin (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using Real.continuous_sin.continuousAt (x := 0)
  have eA₁ : A₁ =ᶠ[𝓝 0] 1 := by
    filter_upwards [hB0, hcos0.eventually h1] with x h2 h3
    simp [A₁, h2, h3]
  have eA₂ : A₂ =ᶠ[𝓝 0] 0 := by
    have h4 : deriv ρ =ᶠ[𝓝 L] 0 := by
      have := h1.deriv
      simpa using this
    filter_upwards [hcos0.eventually h4] with x h3
    simp [A₂, h3]
  have eV : V =ᶠ[𝓝 0] 1 := by
    filter_upwards [hB0, hsin0.eventually glideWeight_near_one] with x h2 h3
    simp [V, h2, h3]
  have eV' : deriv V =ᶠ[𝓝 0] 0 := by simpa using eV.deriv
  have r1 : RapidDecay fun k => ∫ x, wave k (L * Real.cos x) * (A₁ x - V x) := by
    refine rapidDecay_angle hL (hA₁.sub hV) ?_ ?_
    · have h5 : (fun x => A₁ x - V x) = fun x => (B x : ℂ) *
          ((ρ (L * Real.cos x) : ℂ) - (glideWeight (Real.sin x) : ℂ)) := by
        funext x
        simp only [A₁, V]
        ring
      rw [h5]
      exact hsub _
    · filter_upwards [eA₁, eV] with x h2 h3
      simp [h2, h3]
  have hVs : tsupport (deriv V) ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    (closure_minimal support_deriv_subset (isClosed_tsupport _)).trans (hsub _)
  have r2 : RapidDecay fun k => ∫ x, wave k (L * Real.cos x) * A₂ x :=
    rapidDecay_angle hL hA₂ (hsub _) eA₂
  have r3 : RapidDecay fun k => ∫ x, wave k (L * Real.cos x) * (Real.sin x * deriv V x) := by
    refine rapidDecay_angle hL ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul hV') ?_ ?_
    · refine (closure_mono fun x hx => ?_).trans hVs
      exact right_ne_zero_of_mul hx
    · filter_upwards [eV'] with x h2
      simp [h2]
  have hw (k : ℝ) : Continuous fun x => wave k (L * Real.cos x) :=
    (contDiff_wave k).continuous.comp hLc.continuous
  have hcos : Continuous fun x : ℝ => ((Real.cos x : ℝ) : ℂ) := by fun_prop
  have hsin : Continuous fun x : ℝ => ((Real.sin x : ℝ) : ℂ) := by fun_prop
  have h6 := (((rapidDecay_pow_mul 1 r1).add (rapidDecay_const_mul (-Complex.I) r2)).add
    (rapidDecay_const_mul (-(Complex.I / L)) r3))
  refine rapidDecay_of_eq h6 fun k => ?_
  rw [glideProfile_eq_angle hL.ne' hB1 hB2 k, integral_angle_cut hB2 (by linarith)]
  · have int {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
        Integrable fun x => wave k (L * Real.cos x) * f x :=
      ((hw k).mul hf).integrable_of_hasCompactSupport hfc.mul_left
    have p := integral_angle_parts hL.ne' hV cV k
    have e1 : ∫ x, (B x : ℂ) * (wave k (L * Real.cos x) *
        (k * ρ (L * Real.cos x) - Complex.I * deriv ρ (L * Real.cos x))) =
          k * (∫ x, wave k (L * Real.cos x) * A₁ x) -
            Complex.I * ∫ x, wave k (L * Real.cos x) * A₂ x := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
        ((int hA₁.continuous cA₁).const_mul _) ((int hA₂.continuous cA₂).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [A₁, A₂]
      ring
    have j1 : Integrable fun x => wave k (L * Real.cos x) * ((Real.cos x : ℂ) ^ 2 * V x) :=
      int ((hcos.pow 2).mul hV.continuous) cV.mul_left
    have j2 : Integrable fun x => wave k (L * Real.cos x) * ((Real.sin x : ℂ) ^ 2 * V x) :=
      int ((hsin.pow 2).mul hV.continuous) cV.mul_left
    have j3 : Integrable fun x => wave k (L * Real.cos x) * ((Real.sin x : ℂ) * deriv V x) :=
      int (hsin.mul hV'.continuous) cV.deriv.mul_left
    have j4 : Integrable fun x => wave k (L * Real.cos x) *
        (Complex.I / L * (Real.cos x * V x)) := int (continuous_const.mul (hcos.mul hV.continuous) :
      Continuous fun x => Complex.I / (L : ℂ) * (Real.cos x * V x)) cV.mul_left.mul_left
    have e2 : ∫ x, wave k (L * Real.cos x) * ((k * Real.cos x - Complex.I / L) *
        (Real.cos x * ((B x : ℂ) * (glideWeight (Real.sin x) : ℂ)))) =
          k * (∫ x, wave k (L * Real.cos x) * ((Real.cos x : ℂ) ^ 2 * V x)) -
            ∫ x, wave k (L * Real.cos x) * (Complex.I / L * (Real.cos x * V x)) := by
      rw [← integral_const_mul, ← integral_sub (j1.const_mul _) j4]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [V]
      ring
    have e3 : ∫ x, wave k (L * Real.cos x) *
        (Complex.I / L * (Real.sin x * deriv V x) + k * (Real.sin x ^ 2 * V x)) =
          Complex.I / L * (∫ x, wave k (L * Real.cos x) * (Real.sin x * deriv V x)) +
            k * ∫ x, wave k (L * Real.cos x) * ((Real.sin x : ℂ) ^ 2 * V x) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j3.const_mul _)
        (j2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      ring
    have e4 : ∫ x, wave k (L * Real.cos x) * V x =
        (∫ x, wave k (L * Real.cos x) * ((Real.cos x : ℂ) ^ 2 * V x)) +
          ∫ x, wave k (L * Real.cos x) * ((Real.sin x : ℂ) ^ 2 * V x) := by
      rw [← integral_add j1 j2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h7 : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq x
      beta_reduce
      linear_combination (-(wave k (L * Real.cos x) * V x)) * h7
    have e5 : ∫ x, wave k (L * Real.cos x) * (A₁ x - V x) =
        (∫ x, wave k (L * Real.cos x) * A₁ x) - ∫ x, wave k (L * Real.cos x) * V x := by
      rw [← integral_sub (int hA₁.continuous cA₁) (int hV.continuous cV)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      ring
    rw [e1, e2, p, e3, e5, e4]
    ring
  · intro x hx hx'
    have h8 : L * Real.cos x ∉ tsupport ρ := fun h => absurd (hB3 x hx h) (not_le.mpr hx')
    have h9 : deriv ρ (L * Real.cos x) = 0 := by
      by_contra h
      exact h8 (support_deriv_subset h)
    rw [image_eq_zero_of_notMem_tsupport h8, h9]
    simp

end HearingTetrahedra.Wave.RowEvaluation
