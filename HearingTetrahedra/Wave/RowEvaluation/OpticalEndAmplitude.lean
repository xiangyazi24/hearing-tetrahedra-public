import HearingTetrahedra.Wave.RowEvaluation.OpticalEndCircle
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndDerivative
import HearingTetrahedra.Wave.RowEvaluation.PoleFront

/-!
# The two amplitudes of the value of an optical end section

The value of an end section at an optical row is an integral over the closed directions. Its
first amplitude is the derivative of the numerator across the hyperplane of the pole, its second
one the density on the hyperplane. Near the central direction the first one is the running
amplitude of the row, and the second one is constant.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The radial component of the closed direction with the parameter `u`. -/
def closedRadius (a c d u : ℝ) : ℝ := d * Real.sqrt (1 - u ^ 2) - a * c * u / d

/-- The first amplitude: the derivative of the numerator across the hyperplane of the pole, with the
density of the chart. -/
def endFirst (a b c d : ℝ) (n : Dir → ℂ) (u : ℝ) : ℂ :=
  ((closedRadius a c d u ^ 2 / (4 * b * (1 - u ^ 2)) : ℝ) : ℂ) *
    fderiv ℝ n (mirrorClosed a b c d u) ![0, 1, 1]

/-- The second amplitude: the density on the hyperplane of the pole, with the density of the
chart. -/
def endPlane (a b c d : ℝ) (q : ℝ × ℝ → ℂ) (u : ℝ) : ℂ :=
  ((closedRadius a c d u / (2 * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) *
    q (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1)

/-- **The value of an end section at an optical row**, with the numerator `n`, the density `q` on
the hyperplane of the pole and the integral `M` of the transverse profile. -/
def endValue (L a b c d : ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ) (M k : ℝ) : ℂ :=
  frontConst k * ((2 * Real.pi / k : ℝ) : ℂ) *
    (((2 * Real.pi / k : ℝ) : ℂ) * (∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ))) +
      (M : ℂ) * ∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ)))

/-- The value as a sum of one part without and one part with a factor of the frequency. -/
theorem endValue_eq (L a b c d : ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ) (M : ℝ) {k : ℝ} (hk : k ≠ 0) :
    endValue L a b c d n q M k =
      (∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ))) +
      k * ∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (((M / (2 * Real.pi) : ℝ) : ℂ) * (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ))) := by
  have h1 := frontConst_mul k hk
  have h2 : ∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
      (((M / (2 * Real.pi) : ℝ) : ℂ) * (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ))) =
      ((M / (2 * Real.pi) : ℝ) : ℂ) * ∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have h3 : frontConst k * ((2 * Real.pi / k : ℝ) : ℂ) * (M : ℂ) =
      k * ((M / (2 * Real.pi) : ℝ) : ℂ) := by
    have h4 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have h5 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [frontConst]
    push_cast
    field_simp
    ring
  rw [endValue, h2]
  linear_combination (∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
      (endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ))) * h1 +
    (∫ u, wave k (L * Real.sqrt (1 - u ^ 2)) *
      (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ))) * h3

variable {a b c d : ℝ}

/-- The numerator is supported where the cutoff is. -/
theorem tsupport_numer {ν ψ φ : ℝ} {bc : Dir → ℝ} {n : Dir → ℂ} (hn : Continuous n)
    (hnum : ∀ x, poleCoord (-1) x ≠ 0 → n x = twoDensity ν ψ φ bc x * (poleCoord (-1) x : ℂ)) :
    tsupport n ⊆ tsupport bc := by
  refine closure_minimal (fun v hv => ?_) (isClosed_tsupport bc)
  by_contra h
  have h1 : Continuous fun t : ℝ => v + t • (![0, 1, 1] : Dir) := by fun_prop
  have h2 : Tendsto (fun t : ℝ => v + t • (![0, 1, 1] : Dir)) (𝓝 0) (𝓝 v) := by
    simpa using h1.tendsto 0
  have h3 := h2.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  have h4 := h2.eventually ((hn.continuousAt).eventually_ne hv)
  have h5 : ∀ᶠ t : ℝ in 𝓝[≠] 0, poleCoord (-1) (v + t • (![0, 1, 1] : Dir)) ≠ 0 := by
    have h6 : ∀ t : ℝ, poleCoord (-1) (v + t • (![0, 1, 1] : Dir)) = poleCoord (-1) v + 2 * t := by
      intro t
      change v 1 + t * 1 - -1 * (v 2 + t * 1) = v 1 - -1 * v 2 + 2 * t
      ring
    simp only [h6]
    by_cases h7 : poleCoord (-1) v = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h7, zero_add]
      exact mul_ne_zero two_ne_zero ht
    · have h8 : Continuous fun t : ℝ => poleCoord (-1) v + 2 * t := by fun_prop
      exact (h8.continuousAt.eventually_ne (by simpa using h7)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, e1, e2, e3⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    ((h4.filter_mono nhdsWithin_le_nhds).and h5)).exists
  refine e2 ?_
  rw [hnum _ e3, twoDensity, e1]
  simp

/-- The closed directions lie on the hyperplane of the pole. -/
theorem closed_mem_plane (a b c d u : ℝ) :
    polePlane (-1) (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1) =
      mirrorClosed a b c d u := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -1 * (-(b * u) / d) = b * u / d
    ring

/-- The parameters of the closed directions in a small ball are less than one. -/
theorem MirrorConstants.closed_small (h : MirrorConstants a b c d) {ε : ℝ} (hε : ε ≤ b / d) {u : ℝ}
    (hu : mirrorClosed a b c d u ∈ Metric.ball (![a, 0, 0] : Dir) ε) : |u| < 1 := by
  have h1 := (dist_le_pi_dist (mirrorClosed a b c d u) ![a, 0, 0] 2).trans_lt
    (Metric.mem_ball.mp hu)
  have h2 : dist (mirrorClosed a b c d u 2) ((![a, 0, 0] : Dir) 2) = b / d * |u| := by
    change dist (b * u / d) 0 = _
    rw [dist_zero_right, Real.norm_eq_abs, mul_div_right_comm, abs_mul,
      abs_of_pos (div_pos h.b_pos h.d_pos)]
  rw [h2] at h1
  exact (mul_lt_iff_lt_one_right (div_pos h.b_pos h.d_pos)).mp (h1.trans_le hε)

private theorem sqrt_smooth : ContDiffOn ℝ ∞ (fun u : ℝ => Real.sqrt (1 - u ^ 2))
    (Metric.ball 0 1) := by simpa using contDiffOn_closedLength 1

private theorem pos_of_unit {u : ℝ} (hu : u ∈ Metric.ball (0 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  have h1 : |u| < 1 := by simpa using hu
  have := (sq_lt_one_iff_abs_lt_one u).mpr h1
  linarith

private theorem closed_smooth (a b c d : ℝ) :
    ContDiffOn ℝ ∞ (mirrorClosed a b c d) (Metric.ball 0 1) := by
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiffOn_const.mul sqrt_smooth).add (contDiff_const.mul contDiff_id).contDiffOn
  · exact ((contDiff_const.mul contDiff_id).neg.div_const d).contDiffOn
  · exact ((contDiff_const.mul contDiff_id).div_const d).contDiffOn

private theorem radius_smooth (a c d : ℝ) :
    ContDiffOn ℝ ∞ (closedRadius a c d) (Metric.ball 0 1) :=
  (contDiffOn_const.mul sqrt_smooth).sub ((contDiff_const.mul contDiff_id).div_const d).contDiffOn

private theorem smooth_of_unit {A : ℝ → ℂ} (h : ContDiffOn ℝ ∞ A (Metric.ball 0 1))
    (hs : tsupport A ⊆ Metric.ball 0 1) : ContDiff ℝ ∞ A := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ tsupport A
  · exact h.contDiffAt (Metric.isOpen_ball.mem_nhds (hs hu))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hu)

/-- The first amplitude is smooth with support in the open unit interval. -/
theorem MirrorConstants.endFirst_facts (h : MirrorConstants a b c d) {n : Dir → ℂ}
    (hn : ContDiff ℝ ∞ n) {ε : ℝ} (hε : ε ≤ b / d)
    (hs : tsupport n ⊆ Metric.ball ![a, 0, 0] ε) :
    ContDiff ℝ ∞ (fun u => endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ)) ∧
      tsupport (fun u => endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ)) ⊆
        Metric.ball 0 1 := by
  have h2 : tsupport (fun u => endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ)) ⊆
      Metric.ball 0 1 := by
    have h3 : tsupport (fun u => endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ)) ⊆
        mirrorClosed a b c d ⁻¹' tsupport n := by
      refine closure_minimal (fun u hu => ?_)
        ((isClosed_tsupport n).preimage (continuous_mirrorClosed a b c d))
      by_contra h4
      refine hu ?_
      have h5 : fderiv ℝ n (mirrorClosed a b c d u) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h6 => h4 (tsupport_fderiv_subset ℝ h6)
      simp [endFirst, h5]
    intro u hu
    simpa using h.closed_small hε (hs (h3 hu))
  refine ⟨smooth_of_unit ?_ h2, h2⟩
  have h3 : ContDiffOn ℝ ∞ (fun u => fderiv ℝ n (mirrorClosed a b c d u) ![0, 1, 1])
      (Metric.ball 0 1) :=
    ((hn.fderiv_right (m := ∞) (by simp)).comp_contDiffOn (closed_smooth a b c d)).clm_apply
      contDiffOn_const
  have h4 : ContDiffOn ℝ ∞ (fun u : ℝ => closedRadius a c d u ^ 2 / (4 * b * (1 - u ^ 2)))
      (Metric.ball 0 1) := by
    refine ((radius_smooth a c d).pow 2).div (by fun_prop) fun u hu => ?_
    exact mul_ne_zero (mul_ne_zero four_ne_zero h.b_pos.ne') (pos_of_unit hu).ne'
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn h4).mul h3).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sqrt_smooth)

/-- The second amplitude is smooth with support in the open unit interval. -/
theorem MirrorConstants.endPlane_facts (h : MirrorConstants a b c d) {bc : Dir → ℝ}
    (hq : ContDiff ℝ ∞ (poleHalf (-1) bc)) {ε : ℝ} (hε : ε ≤ b / d)
    (hs : tsupport bc ⊆ Metric.ball ![a, 0, 0] ε) (m : ℂ) :
    ContDiff ℝ ∞ (fun u => m * (endPlane a b c d (poleHalf (-1) bc) u *
        (Real.sqrt (1 - u ^ 2) : ℂ))) ∧
      tsupport (fun u => m * (endPlane a b c d (poleHalf (-1) bc) u *
        (Real.sqrt (1 - u ^ 2) : ℂ))) ⊆ Metric.ball 0 1 := by
  have h2 : tsupport (fun u => m * (endPlane a b c d (poleHalf (-1) bc) u *
      (Real.sqrt (1 - u ^ 2) : ℂ))) ⊆ Metric.ball 0 1 := by
    have h3 : tsupport (fun u => m * (endPlane a b c d (poleHalf (-1) bc) u *
        (Real.sqrt (1 - u ^ 2) : ℂ))) ⊆ mirrorClosed a b c d ⁻¹' tsupport bc := by
      refine closure_minimal (fun u hu => ?_)
        ((isClosed_tsupport bc).preimage (continuous_mirrorClosed a b c d))
      by_contra h4
      refine hu ?_
      have h5 : bc (polePlane (-1) (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1)) = 0 := by
        rw [closed_mem_plane]
        exact image_eq_zero_of_notMem_tsupport h4
      simp [endPlane, poleHalf, h5]
    intro u hu
    simpa using h.closed_small hε (hs (h3 hu))
  refine ⟨smooth_of_unit ?_ h2, h2⟩
  have h3 : ContDiffOn ℝ ∞ (fun u => (mirrorClosed a b c d u 0, mirrorClosed a b c d u 1))
      (Metric.ball 0 1) :=
    (contDiffOn_pi.mp (closed_smooth a b c d) 0).prodMk (contDiffOn_pi.mp (closed_smooth a b c d) 1)
  have h4 : ContDiffOn ℝ ∞ (fun u : ℝ => closedRadius a c d u / (2 * Real.sqrt (1 - u ^ 2)))
      (Metric.ball 0 1) :=
    (radius_smooth a c d).div (contDiffOn_const.mul sqrt_smooth) fun u hu =>
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (pos_of_unit hu)).ne'
  exact contDiffOn_const.mul (((Complex.ofRealCLM.contDiff.comp_contDiffOn h4).mul
    (hq.comp_contDiffOn h3)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn sqrt_smooth))

end HearingTetrahedra.Wave.RowEvaluation
