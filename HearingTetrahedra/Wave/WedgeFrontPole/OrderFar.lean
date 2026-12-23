import HearingTetrahedra.Wave.WedgeFrontPole.QuadrantPhase

/-!
# The circular and the hyperbolic paths of one order away from the straight path

Away from the straight path the length decreases along the circular paths and increases along
the hyperbolic ones. Together with the exponent of an angular order it is never stationary, so
these parts of the kernel of one order decay faster than every power of the sum of the frequency
and the order.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- Decay of a line integral with a real phase and a linear exponent of the order. -/
theorem orderRapid_line {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {p₀ : P} {L : Set ℝ} (hL : IsCompact L) {O : Set (P × ℝ)}
    (hO : IsOpen O) (hLO : ∀ t ∈ L, (p₀, t) ∈ O) {l g : P × ℝ → ℝ} (hl : ContDiffOn ℝ ∞ l O)
    (hg : ContDiffOn ℝ ∞ g O) (hs : ∀ᶠ p in 𝓝 p₀, ∀ t, t ∉ L → g (p, t) = 0) {s : ℂ}
    (him : ∀ t ∈ L, 0 ≤ (s * (t : ℂ)).im)
    (hn : ∀ t ∈ L, ∃ d : ℝ, HasDerivAt (fun t => l (p₀, t)) d t ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, (θ : ℂ) * d + ((1 - θ : ℝ) : ℂ) * s ≠ 0) :
    OrderRapid p₀ fun p μ K => ∫ t : ℝ, wave K (l (p, t)) * phaseExp μ (s * t) *
      ((g (p, t) : ℝ) : ℂ) := by
  let m : (P × ℝ) × ℝ → P × ℝ := fun z => (z.1.1, z.2)
  have hm : ContDiff ℝ ∞ m := by fun_prop
  have hΦ : ContDiffOn ℝ ∞ (fun z : (P × ℝ) × ℝ => ((l (m z) : ℝ) : ℂ)) (m ⁻¹' O) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hl.comp hm.contDiffOn fun _ hz => hz)
  have hgc : ContDiffOn ℝ ∞ (fun z : (P × ℝ) × ℝ => ((g (m z) : ℝ) : ℂ)) (m ⁻¹' O) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hg.comp hm.contDiffOn fun _ hz => hz)
  have hΨ : ContDiff ℝ ∞ fun z : (P × ℝ) × ℝ => s * ((z.2 : ℝ) : ℂ) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have hO' : IsOpen (m ⁻¹' O) := hO.preimage hm.continuous
  have hfst (ϑ : ℝ) : Tendsto (fun z : P × ℝ => z.1) (𝓝 (p₀, ϑ)) (𝓝 p₀) := continuousAt_fst
  have hs' : ∀ᶠ p in 𝓝 p₀, ∀ t, t ∉ L → ((g (p, t) : ℝ) : ℂ) = 0 := by
    filter_upwards [hs] with p hp t ht
    rw [hp t ht, Complex.ofReal_zero]
  obtain ⟨U, hU, h⟩ := exists_order_decay volume (isCompact_singleton (x := (0 : ℝ))) hL hO'
    (fun ϑ _ t ht => hLO t ht) hΦ hΨ.contDiffOn hgc
    (fun ϑ _ => (hfst ϑ).eventually hs')
    (Eventually.of_forall fun p ϑ _ t ht => ⟨(Complex.ofReal_im _).ge, him t ht⟩)
    fun ϑ _ t ht θ hθ => by
      left
      obtain ⟨d, hd, h1⟩ := hn t ht
      refine ⟨1, ?_⟩
      have e1 : DifferentiableAt ℝ (fun z : (P × ℝ) × ℝ => ((l (m z) : ℝ) : ℂ)) ((p₀, ϑ), t) :=
        (hΦ.contDiffAt (hO'.mem_nhds (hLO t ht))).differentiableAt (by simp)
      have e2 : HasDerivAt (fun t : ℝ => s * (t : ℂ)) (s * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul s
      rw [fderiv_real_slice e1 hd.ofReal_comp,
        fderiv_real_slice (hΨ.differentiable (by simp) _) e2, mul_one]
      exact h1 θ hθ
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := h N
  refine ⟨C, hC, fun p hp μ hμ K hK => ?_⟩
  have h2 := h1 p hp 0 (mem_singleton 0) μ hμ K hK
  simp only [phaseExp_ofReal, m] at h2
  exact h2

/-- The length of the circular paths. -/
def circlePhase (z : FrontParam × ℝ) : ℝ := Real.sqrt (lengthSquare z.1 (Real.cos z.2))

/-- The squared length of the circular paths is smooth. -/
theorem contDiff_circleSquare :
    ContDiff ℝ ∞ fun z : FrontParam × ℝ => lengthSquare z.1 (Real.cos z.2) := by
  have h1 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => Real.cos z.2 :=
    Real.contDiff_cos.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => z.1.1 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2.1 ^ 2 := by
    fun_prop
  have h3 : ContDiff ℝ ∞ fun z : FrontParam × ℝ => 2 * (z.1.1 * z.1.2.1) := by fun_prop
  exact h2.add (h3.mul h1)

/-- The parameters where a squared length is positive. -/
def positiveDomain (l : FrontParam × ℝ → ℝ) : Set (FrontParam × ℝ) := {z | 0 < l z}

/-- The quotient of a smooth function of the length and the length is smooth. -/
theorem contDiffOn_lengthQuotient {l : FrontParam × ℝ → ℝ} (hl : ContDiff ℝ ∞ l) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) : ContDiffOn ℝ ∞ (fun z => σ (Real.sqrt (l z)) / Real.sqrt (l z))
      (positiveDomain l) := by
  have h1 : ContDiffOn ℝ ∞ (fun z => Real.sqrt (l z)) (positiveDomain l) :=
    hl.contDiffOn.sqrt fun _ hz => ne_of_gt hz
  exact (hσ.comp_contDiffOn h1).div h1 fun z hz => (Real.sqrt_pos.mpr hz).ne'

/-- The circular paths of one order away from the straight path. The cutoff `χ` lives in
`[-1, 1]`. -/
theorem orderRapid_circle {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {c : ℝ}
    (hc : 0 < c) {χ σ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ v, 1 < v → χ v = 0)
    (hσ : ContDiff ℝ ∞ σ) :
    OrderRapid p₀ fun p μ K => ∫ v : ℝ, wave K (Real.sqrt (lengthSquare p (Real.cos v))) *
      phaseExp μ (-1 * v) * ((rise c v * χ v * (σ (Real.sqrt (lengthSquare p (Real.cos v))) /
        Real.sqrt (lengthSquare p (Real.cos v))) : ℝ) : ℂ) := by
  have hπ := Real.pi_gt_three
  have hpos (v : ℝ) (hv : v ∈ Icc c 1) : 0 < lengthSquare p₀ (Real.cos v) :=
    lengthSquare_pos hr hr' (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hcut : ContDiff ℝ ∞ fun z : FrontParam × ℝ => rise c z.2 * χ z.2 :=
    ((contDiff_rise c).comp contDiff_snd).mul (hχ.comp contDiff_snd)
  refine orderRapid_line (l := circlePhase) (g := fun z => rise c z.2 * χ z.2 *
      (σ (Real.sqrt (lengthSquare z.1 (Real.cos z.2))) /
        Real.sqrt (lengthSquare z.1 (Real.cos z.2)))) (isCompact_Icc (a := c) (b := 1))
    (isOpen_lt continuous_const contDiff_circleSquare.continuous) hpos
    (contDiff_circleSquare.contDiffOn.sqrt fun _ hz => ne_of_gt hz)
    (hcut.contDiffOn.mul (contDiffOn_lengthQuotient contDiff_circleSquare hσ))
    (Eventually.of_forall fun p v hv => ?_) (fun v _ => by simp) fun v hv => ?_
  · by_cases h1 : v ≤ c
    · simp only [rise_eq_zero hc h1, zero_mul]
    · have h2 : 1 < v := by
        by_contra h3
        exact hv ⟨(not_le.mp h1).le, not_lt.mp h3⟩
      simp only [hχs v h2, mul_zero, zero_mul]
  · have h1 : HasDerivAt (fun v => lengthSquare p₀ (Real.cos v))
        (2 * (p₀.1 * p₀.2.1) * -Real.sin v) v :=
      ((Real.hasDerivAt_cos v).const_mul _).const_add _
    refine ⟨_, h1.sqrt (hpos v hv).ne', fun θ hθ => ?_⟩
    have h2 : 0 < Real.sin v :=
      Real.sin_pos_of_pos_of_lt_pi (hc.trans_le hv.1) (by linarith [hv.2])
    have h3 := Real.sqrt_pos.mpr (hpos v hv)
    have h4 : 0 < p₀.1 * p₀.2.1 := mul_pos hr hr'
    have h5 : 2 * (p₀.1 * p₀.2.1) * -Real.sin v /
        (2 * Real.sqrt (lengthSquare p₀ (Real.cos v))) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    generalize 2 * (p₀.1 * p₀.2.1) * -Real.sin v /
      (2 * Real.sqrt (lengthSquare p₀ (Real.cos v))) = d at *
    intro h
    have h6 : θ * d + (1 - θ) * (-1) = 0 := by exact_mod_cast h
    rcases hθ.1.eq_or_lt with h7 | h7
    · rw [← h7] at h6
      linarith
    · nlinarith [mul_neg_of_pos_of_neg h7 h5, hθ.2]

/-- The hyperbolic paths of one order away from the straight path. -/
theorem orderRapid_hyperbolic {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {c : ℝ}
    (hc : 0 < c) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {T : ℝ} (hT : ∀ t, T ≤ t → σ t = 0) :
    OrderRapid p₀ fun p μ K => ∫ v : ℝ, wave K (Real.sqrt (lengthSquare p (Real.cosh v))) *
      phaseExp μ (Complex.I * v) * ((rise c v * (σ (Real.sqrt (lengthSquare p (Real.cosh v))) /
        Real.sqrt (lengthSquare p (Real.cosh v))) : ℝ) : ℂ) := by
  obtain ⟨U, hU0, hU⟩ := eventually_cutoff_zero hr hr' hT
  have hpos (v : ℝ) : 0 < lengthSquare p₀ (Real.cosh v) :=
    lengthSquare_pos hr hr' (Real.cosh_pos v)
  have hcut : ContDiff ℝ ∞ fun z : FrontParam × ℝ => rise c z.2 :=
    (contDiff_rise c).comp contDiff_snd
  refine orderRapid_line (l := farPhase) (g := fun z => rise c z.2 *
      (σ (Real.sqrt (lengthSquare z.1 (Real.cosh z.2))) /
        Real.sqrt (lengthSquare z.1 (Real.cosh z.2)))) (isCompact_Icc (a := c) (b := U))
    (isOpen_lt continuous_const contDiff_farSquare.continuous) (fun v _ => hpos v)
    (contDiff_farSquare.contDiffOn.sqrt fun _ hz => ne_of_gt hz)
    (hcut.contDiffOn.mul (contDiffOn_lengthQuotient contDiff_farSquare hσ))
    ?_ (fun v hv => by simpa using hc.le.trans hv.1) fun v hv => ?_
  · filter_upwards [hU] with p hp v hv
    by_cases h1 : v ≤ c
    · simp only [rise_eq_zero hc h1, zero_mul]
    · have h2 : U < |v| := by
        by_contra h3
        exact hv ⟨(not_le.mp h1).le, (le_abs_self v).trans (not_lt.mp h3)⟩
      simp only [hp v h2, zero_div, mul_zero]
  · have h1 : HasDerivAt (fun v => lengthSquare p₀ (Real.cosh v))
        (2 * (p₀.1 * p₀.2.1) * Real.sinh v) v :=
      ((Real.hasDerivAt_cosh v).const_mul _).const_add _
    refine ⟨_, h1.sqrt (hpos v).ne', fun θ hθ => ?_⟩
    have h2 : 0 < Real.sinh v := Real.sinh_pos_iff.mpr (hc.trans_le hv.1)
    have h3 := Real.sqrt_pos.mpr (hpos v)
    have h5 : 0 < 2 * (p₀.1 * p₀.2.1) * Real.sinh v /
        (2 * Real.sqrt (lengthSquare p₀ (Real.cosh v))) := by positivity
    generalize 2 * (p₀.1 * p₀.2.1) * Real.sinh v /
      (2 * Real.sqrt (lengthSquare p₀ (Real.cosh v))) = d at *
    intro h
    have h6 := congrArg Complex.re h
    have h7 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im, mul_zero, mul_one, add_zero, zero_add] at h6 h7
    have h8 : θ = 1 := by linarith
    rw [h8, one_mul] at h6
    exact h5.ne' h6

end HearingTetrahedra.Wave.WedgeFrontPole
