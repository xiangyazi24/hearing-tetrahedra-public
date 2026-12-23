import HearingTetrahedra.Wave.WedgeFrontKernel.SheetReference
import HearingTetrahedra.Wave.WedgeFrontPole.OrderSum

/-!
# The cosine kernel of a wedge as a sum over the angular orders

Near a diffracted ray the time-tested cosine kernel is the difference of two sums over the
angular orders, at the difference and at the sum of the azimuths, of the free kernel along the
circular paths near the straight one. The error decays faster than every power of the frequency.
The azimuths may be optical.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The free kernel along the circular paths near the straight one. -/
def cutWave (ρ χ : ℝ → ℝ) (p : FrontParam) (K v : ℝ) : ℂ := (χ v : ℂ) * circleWave ρ p K v

/-- The free kernel along the circular paths near the straight one is smooth with compact
support. -/
theorem contDiff_cutWave {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : tsupport ρ ⊆ Ioi 0)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-1) 1) {p : FrontParam} (hr : 0 < p.1)
    (hr' : 0 < p.2.1) (K : ℝ) :
    ContDiff ℝ ∞ (cutWave ρ χ p K) ∧ HasCompactSupport (cutWave ρ χ p K) := by
  have hπ := Real.pi_gt_three
  have hc : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχs
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ tsupport χ
    · have h1 : 0 < lengthSquare p (Real.cos v) :=
        lengthSquare_pos hr hr' (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(hχs hv).1], by linarith [(hχs hv).2]⟩)
      have h2 : ContDiff ℝ ∞ fun v : ℝ => lengthSquare p (Real.cos v) :=
        contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
      have h3 : ContDiffAt ℝ ∞ (fun v : ℝ => Real.sqrt (lengthSquare p (Real.cos v))) v :=
        h2.contDiffAt.sqrt h1.ne'
      have h4 := (contDiff_rayKernel (contDiff_timeTest hρ K)
        ((tsupport_timeTest_subset ρ K).trans h0)).contDiffAt.comp v h3
      exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul h4
    · have h1 : cutWave ρ χ p K =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hv] with y hy
        rw [cutWave, hy, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · refine HasCompactSupport.intro hc.isCompact fun v hv => ?_
    rw [cutWave, image_eq_zero_of_notMem_tsupport hv, Complex.ofReal_zero, zero_mul]

/-- The free kernel along the circular paths is even in the angle. -/
theorem cutWave_neg {ρ χ : ℝ → ℝ} (he : ∀ v, χ (-v) = χ v) (p : FrontParam) (K v : ℝ) :
    cutWave ρ χ p K (-v) = cutWave ρ χ p K v := by
  rw [cutWave, cutWave, circleWave, circleWave, he, Real.cos_neg]

/-- The coefficient of the error of the rotation in the sum over the orders. -/
def errorWeight (ν s s' : ℝ) (j : ℕ) : ℂ :=
  (orderWeight ν s s' j : ℂ) * (Real.sin (Real.pi * (((j : ℝ) + 1) * ν)) : ℂ)

/-- The coefficients of the errors are bounded. -/
theorem norm_errorWeight_le (ν s s' : ℝ) (j : ℕ) : ‖errorWeight ν s s' j‖ ≤ 2 := by
  rw [errorWeight, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc _ ≤ 2 * 1 := mul_le_mul (abs_orderWeight_le ν s s' j) (Real.abs_sin_le_one _)
        (abs_nonneg _) (by norm_num)
    _ = 2 := mul_one 2

/-- The cosine kernel at two points of a wedge as a sum over the angular orders. -/
theorem spectral_orders {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (h0 : tsupport ρ ⊆ Ioi 0) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Icc (-1) 1) (he : ∀ v, χ (-v) = χ v) {x y : Point}
    (hx : x ∈ wedgeSet β) (hy : y ∈ wedgeSet β) (hrx : 0 < ‖planePart x‖)
    (hry : 0 < ‖planePart y‖) {K : ℝ}
    (hcirc : ∀ v ∈ Ico 0 Real.pi, cutWave ρ χ (pairParam 0 0 1 x y).1 K v =
      circleWave ρ (pairParam 0 0 1 x y).1 K v)
    (herr : Summable fun j : ℕ => errorWeight (Real.pi / β) (pairParam 0 0 1 x y).1.2.2.2
      (pairParam 0 0 (-1) x y).1.2.2.2 j *
        orderError ρ χ (pairParam 0 0 1 x y).1 (((j : ℝ) + 1) * (Real.pi / β)) K) :
    spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ K)) x y =
      (orderSum (Real.pi / β) (pairParam 0 0 1 x y).1.2.2.2
        (cutWave ρ χ (pairParam 0 0 1 x y).1 K) -
          orderSum (Real.pi / β) (pairParam 0 0 (-1) x y).1.2.2.2
            (cutWave ρ χ (pairParam 0 0 1 x y).1 K)) +
        ((2 * (Real.pi / β) / Real.pi : ℝ) : ℂ) * ∑' j : ℕ, errorWeight (Real.pi / β)
          (pairParam 0 0 1 x y).1.2.2.2 (pairParam 0 0 (-1) x y).1.2.2.2 j *
            orderError ρ χ (pairParam 0 0 1 x y).1 (((j : ℝ) + 1) * (Real.pi / β)) K := by
  have hπ := Real.pi_pos
  have hν : 1 < Real.pi / β := (one_lt_div hβ.1).mpr hβ.2
  have hμ (j : ℕ) : 1 < ((j : ℝ) + 1) * (Real.pi / β) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hφ := contDiff_timeTest hρ K
  have hts := tsupport_timeTest_subset ρ K
  have hφc : HasCompactSupport (WedgeFrontKernel.timeTest ρ K) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hts
  have hφ0 := hts.trans h0
  obtain ⟨C, -, hC⟩ := cosineTransform_decay hφ hφc 5
  have hk : Continuous (cosineTransform (WedgeFrontKernel.timeTest ρ K)) :=
    (WedgeFrontKernel.continuous_timeTransform hφ hφc).add ((WedgeFrontKernel.continuous_timeTransform hφ hφc).comp continuous_neg)
  obtain ⟨A, -, hA⟩ := exists_wedge_spectral hβ hk hC (max ‖planePart x‖ ‖planePart y‖)
  obtain ⟨-, -, -, hval⟩ := hA x hx y hy hrx (le_max_left _ _) hry (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_rayKernel_bound hφ hφc hφ0
  have e1 : (pairParam 0 0 1 x y).1.2.2.2 =
      Complex.arg (planePart x) - Complex.arg (planePart y) := by simp [pairParam]
  have e2 : (pairParam 0 0 (-1) x y).1.2.2.2 =
      Complex.arg (planePart x) + Complex.arg (planePart y) := by simp [pairParam]
  rw [← e1, ← e2] at hval
  generalize (pairParam 0 0 1 x y).1.2.2.2 = s at *
  generalize (pairParam 0 0 (-1) x y).1.2.2.2 = s' at *
  have hrp : 0 < (pairParam 0 0 1 x y).1.1 := hrx
  have hrp' : 0 < (pairParam 0 0 1 x y).1.2.1 := hry
  obtain ⟨hs, hsc⟩ := contDiff_cutWave hρ h0 hχ hχs hrp hrp' K
  have hev := cutWave_neg (ρ := ρ) he (pairParam 0 0 1 x y).1 K
  have hχ0 (v : ℝ) (hv : 1 < v) : χ v = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => absurd (hχs h).2 (not_le.mpr hv)
  have hmode (j : ℕ) : ∫ p, cosineTransform (WedgeFrontKernel.timeTest ρ K) (modeFrequency p) *
      modeDensity (((j : ℝ) + 1) * (Real.pi / β)) ‖planePart x‖ ‖planePart y‖ (x 2 - y 2) p
        ∂modeMeasure = ((4 * Real.pi : ℝ) : ℂ) *
          (phaseExp (((j : ℝ) + 1) * (Real.pi / β)) (-Real.pi) * (1 / 2 *
            ∫ v : ℝ, (Real.cos (((j : ℝ) + 1) * (Real.pi / β) * v) : ℂ) *
              cutWave ρ χ (pairParam 0 0 1 x y).1 K v) +
            (Real.sin (Real.pi * (((j : ℝ) + 1) * (Real.pi / β))) : ℂ) *
              orderError ρ χ (pairParam 0 0 1 x y).1 (((j : ℝ) + 1) * (Real.pi / β)) K) := by
    have hj := hμ j
    generalize ((j : ℝ) + 1) * (Real.pi / β) = μ at *
    have hw : Continuous fun v : ℝ => (Real.cos (μ * v) : ℂ) := by fun_prop
    have h1 := integral_even (f := fun v : ℝ => (Real.cos (μ * v) : ℂ) *
      cutWave ρ χ (pairParam 0 0 1 x y).1 K v) (fun v => by
        rw [hev, mul_neg, Real.cos_neg])
      ((hw.mul hs.continuous).integrable_of_hasCompactSupport hsc.mul_left)
    have hG : AEStronglyMeasurable (fun q => rayKernel (WedgeFrontKernel.timeTest ρ K)
        (rayLength (‖planePart x‖ ^ 2 + ‖planePart y‖ ^ 2 + (x 2 - y 2) ^ 2)
          (2 * (‖planePart x‖ * ‖planePart y‖)) q)) (volume.restrict (Ioi (-Real.pi))) :=
      ((contDiff_rayKernel hφ hφ0).continuous.measurable.comp
        (measurable_rayLength _ _)).aestronglyMeasurable
    have hi := (integrableOn_rayWeight (by linarith : 0 < μ)).ofReal.mul_bdd (c := M) hG
      (ae_of_all _ fun q => hM _)
    have h2 := integral_ray_order (p := (pairParam 0 0 1 x y).1) (μ := μ) hρ h0 hχ.continuous hχ0
      hcirc hi
    rw [← h1, integral_const_mul]
    rw [mode_wave hφ hφc hφ0 hj hrx hry]
    have h3 : ∫ q in Ioi (-Real.pi), ((4 * Real.pi * rayWeight μ q : ℝ) : ℂ) *
        rayKernel (WedgeFrontKernel.timeTest ρ K) (rayLength (‖planePart x‖ ^ 2 + ‖planePart y‖ ^ 2 +
          (x 2 - y 2) ^ 2) (2 * (‖planePart x‖ * ‖planePart y‖)) q) =
        ((4 * Real.pi : ℝ) : ℂ) * ∫ q in Ioi (-Real.pi), (rayWeight μ q : ℂ) *
          rayKernel (WedgeFrontKernel.timeTest ρ K) (rayLength (‖planePart x‖ ^ 2 + ‖planePart y‖ ^ 2 +
            (x 2 - y 2) ^ 2) (2 * (‖planePart x‖ * ‖planePart y‖)) q) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      beta_reduce
      push_cast
      ring
    rw [h3]
    congr 1
    refine Eq.trans h2 ?_
    simp only [cutWave]
    ring
  have hν0 : 0 < Real.pi / β := by linarith
  have s1 := summable_orderTerm hs hsc hν0 s
  have s2 := summable_orderTerm hs hsc hν0 s'
  have hterm (j : ℕ) : (orderWeight (Real.pi / β) s s' j : ℂ) *
      ∫ p, cosineTransform (WedgeFrontKernel.timeTest ρ K) (modeFrequency p) *
        modeDensity (((j : ℝ) + 1) * (Real.pi / β)) ‖planePart x‖ ‖planePart y‖ (x 2 - y 2) p
          ∂modeMeasure = ((2 * Real.pi : ℝ) : ℂ) *
            (orderTerm (Real.pi / β) s (cutWave ρ χ (pairParam 0 0 1 x y).1 K) j -
              orderTerm (Real.pi / β) s' (cutWave ρ χ (pairParam 0 0 1 x y).1 K) j) +
          ((4 * Real.pi : ℝ) : ℂ) * (errorWeight (Real.pi / β) s s' j *
            orderError ρ χ (pairParam 0 0 1 x y).1 (((j : ℝ) + 1) * (Real.pi / β)) K) := by
    rw [hmode, orderTerm_even hs.continuous hsc hev, orderTerm_even hs.continuous hsc hev,
      errorWeight, orderWeight]
    push_cast
    ring
  rw [spectralKernel, hval]
  simp only [hterm]
  rw [((s1.sub s2).mul_left _).tsum_add (herr.mul_left _), tsum_mul_left, tsum_mul_left,
    s1.tsum_sub s2, orderSum, orderSum]
  have h9 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  push_cast
  field_simp
  ring

/-- For small time windows the circular paths inside the window have small angles. -/
theorem exists_circle_window {χ : ℝ → ℝ} (hχ1 : χ =ᶠ[𝓝 0] 1) {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ,
      tsupport ρ ⊆ Ioo (straightLength p₀ - ε) (straightLength p₀ + ε) →
        ∀ᶠ p in 𝓝 p₀, ∀ K : ℝ, ∀ v ∈ Ico 0 Real.pi,
          cutWave ρ χ p K v = circleWave ρ p K v := by
  have hV : {q : ℝ | χ (q + Real.pi) = 1} ∈ 𝓝 (-Real.pi) := by
    have h1 : Continuous fun q : ℝ => q + Real.pi := by fun_prop
    have h2 := h1.tendsto (-Real.pi)
    rw [neg_add_cancel] at h2
    exact h2.eventually hχ1
  obtain ⟨ε, hε, h1⟩ := exists_ray_radius (w₀ := (p₀, (0 : ℝ))) hr hr' hV
  have h2 : ContinuousAt (fun p : FrontParam => (p, (0 : ℝ))) p₀ := by fun_prop
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  filter_upwards [h2.eventually h1] with p hp K v hv
  by_cases h3 : circleWave ρ p K v = 0
  · rw [cutWave, h3, mul_zero]
  · have h4 : Real.sqrt (lengthSquare p (Real.cos v)) ∈ tsupport ρ := by
      by_contra h5
      exact h3 (rayKernel_eq_zero fun h6 => h5 (tsupport_timeTest_subset ρ K h6))
    obtain ⟨a1, a2⟩ := hρ h4
    have h5 := hp (v - Real.pi) ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by
      rw [Real.cos_sub_pi, neg_neg]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h6 : χ v = 1 := by simpa using h5
    rw [cutWave, h6, Complex.ofReal_one, one_mul]

/-- Near a diffracted ray and for small time windows the cosine kernel is the difference of
two sums over the angular orders, up to a rapidly decaying term. -/
theorem exists_order_window {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Icc (-1) 1) (he : ∀ v, χ (-v) = χ v) (hχ1 : χ =ᶠ[𝓝 0] 1) {ψ φ : ℝ}
    {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {x₀ y₀ : Point} (hx : x₀ ∈ wedgeSet β)
    (hy : y₀ ∈ wedgeSet β) (hx0 : 0 < ‖planePart x₀‖) (hy0 : 0 < ‖planePart y₀‖)
    (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ 1 z.1 z.2) (x₀, y₀))
    (hb : (pairParam ψ φ 1 x₀ y₀).1 = p₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioi 0 →
      tsupport ρ ⊆ Ioo (straightLength p₀ - ε) (straightLength p₀ + ε) →
        ρ =ᶠ[𝓝 (straightLength p₀)] 1 →
          RapidNear (x₀, y₀) fun z K =>
            spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ K)) z.1 z.2 -
              (orderSum (Real.pi / β) (pairParam ψ φ 1 z.1 z.2).1.2.2.2
                (cutWave ρ χ (pairParam ψ φ 1 z.1 z.2).1 K) -
              orderSum (Real.pi / β) (pairParam ψ φ (-1) z.1 z.2).1.2.2.2
                (cutWave ρ χ (pairParam ψ φ (-1) z.1 z.2).1 K)) := by
  have hν0 : 0 < Real.pi / β := div_pos Real.pi_pos hβ.1
  obtain ⟨ε, hε, h1⟩ := exists_circle_window hχ1 hr hr'
  refine ⟨ε, hε, fun ρ hρ hc h0 hρs hρ1 => ?_⟩
  have hχ0 (v : ℝ) (hv : 1 < v) : χ v = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => absurd (hχs h).2 (not_le.mpr hv)
  have h2 := (orderRapid_orderError hρ hc h0 hχ hχ0 hr hr' hρ1 hχ1).comp
    (m := fun z : Point × Point => (pairParam ψ φ 1 z.1 z.2).1) hm.fst hb
  obtain ⟨h3, h4⟩ := h2.tsum hν0 (D := 2) (c := fun z j => errorWeight (Real.pi / β)
    (pairParam ψ φ 1 z.1 z.2).1.2.2.2 (pairParam ψ φ (-1) z.1 z.2).1.2.2.2 j) (by norm_num)
      fun z j => norm_errorWeight_le _ _ _ _
  have h5 : ∀ᶠ z : Point × Point in 𝓝 (x₀, y₀), ∀ K : ℝ, ∀ v ∈ Ico 0 Real.pi,
      cutWave ρ χ (pairParam ψ φ 1 z.1 z.2).1 K v =
        circleWave ρ (pairParam ψ φ 1 z.1 z.2).1 K v := by
    have h6 := h1 ρ hρs
    rw [← hb] at h6
    exact hm.fst.eventually h6
  refine (h4.const_mul ((2 * (Real.pi / β) / Real.pi : ℝ) : ℂ)).congr ?_
  filter_upwards [h3, h5, wedgePairs_mem_nhds hβ hx hy hx0 hy0] with z z1 z2 z3 K hK
  obtain ⟨z7, z8, z9, z10⟩ := z3
  have h6 := spectral_orders hβ hρ hc h0 hχ hχs he z7 z8 z9.1 z10.1 (z2 K) (z1 K hK)
  rw [h6]
  exact add_sub_cancel_left _ _

end HearingTetrahedra.Wave.WedgeFrontPole
