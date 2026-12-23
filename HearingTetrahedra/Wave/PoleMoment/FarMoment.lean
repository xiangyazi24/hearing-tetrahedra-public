import HearingTetrahedra.Wave.PoleMoment.BaseMarks

/-!
# The marks at the base point and a density away from the centre

For the apertures and cutoffs of `BaseMarks` the base integral of a front with a smooth density
is the integral over the closed directions near the centre. If the density vanishes near the
centre, the base integral is rapidly small.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {q : Dir → ℂ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- **A density that vanishes near the centre** gives a rapidly small base integral. -/
theorem exists_far_moment (hS : SectionData o p₀ ν M q χ J Ψ ζ ε) (hq : q =ᶠ[𝓝 (χ 0)] 0)
    (e : Point ≃ᵃⁱ[ℝ] Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    {σ : ℝ} {a : Plane → ℝ} {l : ℝ → ℝ} {C b : Point → ℝ} (hm : BaseMarks c p₀ σ a l C b)
    {r₁ : ℝ} (hr₁ : r₁ < σ / 32) {f : ℝ → ℝ} (hf : StepFunction r₁ f) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral e (frameAperture o p₀ a l) c f p₀ (o 0) κ k
          (fun x => dirWave ν M q k x.1 x.2)‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  have hσ := hm.pos
  obtain ⟨hc₀, hc₀c, _, _⟩ := hm.first o
  obtain ⟨ha', hac', _⟩ := complex_cutoff hm.plane_smooth hm.plane_support
  obtain ⟨hl', hlc', _⟩ := complex_cutoff hm.line_smooth hm.line_support
  obtain ⟨hC', hCc', hCs'⟩ := complex_cutoff hm.shift_smooth hm.shift_support
  obtain ⟨hb', hbc', _⟩ := complex_cutoff hm.freq_smooth hm.freq_support
  have hj : Continuous fun u : ℝ => ((0 : Plane), u) := by fun_prop
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    (((hS.chart.continuous.comp hj).tendsto 0).eventually hq)
  obtain ⟨χ', hχ', hχs, _, η₁, hη₁, hflux⟩ := exists_section_flux hS.length hS.slope
    (hS.dir.comp hS.chart) hS.length_zero hS.slope_zero hS.radius hS.unit_near hS.slope_closed
    (hS.jacobian.mul (hS.density.comp hS.chart)) hS.chart_compact
    (fun x hx => hS.unit _ (right_ne_zero_of_mul hx)) hS.length_crit hS.slope_crit
    (R := σ / 16) (by positivity) hl' hlc' hC' hCc' (ρ₀ := σ / 64) (by positivity)
    (fun r hr => by rw [hm.shift_one r hr.le, Complex.ofReal_one]) hf.smooth (r₁ := r₁)
    (ρ := σ / 32) hf.zero hf.one (fun z hz => by
      rw [hm.line_one z (by rw [Real.norm_eq_abs]; linarith), Complex.ofReal_one])
    (o.norm_eq_one 0) hCs' hb' hm.freq_ball hm.freq_eventually ha' hac' (fun y hy => by
      rw [hm.plane_one y hy.le, Complex.ofReal_one]) hδ₀
  obtain ⟨η₂, hη₂, hker⟩ := exists_base_kernel e hc hcc hf.smooth p₀ (o 0) hc₀.continuous hc₀c
    (ρ := σ / 64) (by positivity) (hm.second_one o) hC'.continuous hCc'
    (fun r hr => by rw [hm.shift_one r hr.le, Complex.ofReal_one]) hS.dir hS.shift
    hS.density.continuous hS.compact hS.unit
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun N => ?_⟩
  obtain ⟨D₁, hD₁, h₁⟩ := hflux (N + 3)
  obtain ⟨D₂, hD₂, h₂⟩ := hker (fun y => (b y : ℂ)) hb' hm.freq_ball (1 / 16) (by norm_num)
    (fun w hw => by rw [hm.freq_one w hw.le, Complex.ofReal_one]) hm.freq_bound N
  refine ⟨D₂ + D₁, by positivity, fun κ hκ hκA hκs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  have hsub {η' : ℝ} (h : min η₁ η₂ ≤ η') : tsupport κ ⊆ Icc (-η') η' :=
    hκs.trans (Icc_subset_Icc (neg_le_neg h) h)
  have h3 := h₂ κ hκ hκA (hsub (min_le_right _ _)) k hk
  have h4 := integral_base_section o p₀ hS.dir hS.shift hS.density.continuous hS.compact hS.change
    hS.phase ha'.continuous hac' hl'.continuous hlc' hC'.continuous hCc' hf.smooth.continuous
    hb'.continuous hbc' hκ hκc k
  have h5 := moment_bound (continuous_section_time hS.length.continuous hS.slope.continuous
    (hS.dir.comp hS.chart).continuous (hS.jacobian.mul (hS.density.comp hS.chart)).continuous
    hS.chart_compact hl'.continuous hlc' hC'.continuous hCc' hf.smooth.continuous (o 0)
    hb'.continuous hbc' ha'.continuous hac' k) hk0 (N := N) (fun s hs => by
      have h6 := h₁ s (hs.trans (min_le_left _ _)) k hk
      simpa only [finrank_euclideanSpace_fin, Nat.reduceAdd] using h6) hκ hκs
  have h7 : baseKernelIntegral (frameAperture o p₀ a l) (fun y => (C y : ℂ)) f p₀ (o 0)
      (fun y => (b y : ℂ)) ν M q κ k = _ := Eq.trans (integral_congr_ae (ae_of_all _ fun z => by
        simp only [frameAperture, Complex.ofReal_mul]; rfl)) h4
  have h8 : ∫ u : ℝ, wave k (Ψ (0, u)) * ((χ' (0, u) : ℂ) * (J (0, u) * q (χ (0, u))) *
      ((⟪ν (χ (0, u)), o 0⟫ : ℝ) : ℂ)) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    by_cases hu : χ' (0, u) = 0
    · simp [hu]
    · have h9 := mem_ball_zero_iff.mp (hχs (subset_tsupport χ' hu))
      rw [Prod.norm_def] at h9
      have h10 : q (χ (0, u)) = 0 := hball (y := u) (by
        rw [dist_zero_right]
        exact (le_max_right _ _).trans_lt h9)
      simp [h10]
  rw [h7] at h3
  have h9 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h5)
  have h10 := h8
  simp only [comp_apply] at h9
  rw [h10, mul_zero, mul_zero, sub_zero] at h9
  refine h9.trans_eq ?_
  ring

end HearingTetrahedra.Wave.PoleMoment
