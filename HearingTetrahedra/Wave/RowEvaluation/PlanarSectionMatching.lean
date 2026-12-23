import HearingTetrahedra.Wave.RowEvaluation.PlanarSection

/-! # Reading a matched section with unrelated direction and circle cutoffs -/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The centered angular density in the sine coordinate. -/
def centeredSineDensity (K : Key) (slope H : ℝ) (u : ℝ) : ℝ :=
  K.wedge (slope * circleTangent u) - H

/-- A centered running angle is regular at its centre for an active key. -/
theorem contDiffAt_centeredSineDensity (K : Key) (slope H : ℝ) :
    ContDiffAt ℝ ω (centeredSineDensity K slope H) 0 := by
  have hs : ContDiffAt ℝ ω (fun u : ℝ => Real.sqrt (1-u^2)) 0 :=
    ContDiffAt.sqrt (by fun_prop) (by norm_num)
  have ht : ContDiffAt ℝ ω circleTangent 0 := contDiffAt_id.div hs (by norm_num)
  have ha : ContDiffAt ℝ ω (fun u : ℝ => Real.arctan (slope*circleTangent u)) 0 :=
    Real.contDiff_arctan.contDiffAt.comp 0 (contDiffAt_const.mul ht)
  have hd : ContDiffAt ℝ ω (fun u : ℝ => K.den (slope*circleTangent u)) 0 := by
    unfold Key.den
    exact ((contDiffAt_const.mul ha).cos).sub contDiffAt_const
  have h0 : K.den (slope*circleTangent 0) ≠ 0 := by
    simpa [circleTangent] using den_zero_ne K
  exact (contDiffAt_const.div hd h0).sub contDiffAt_const

/-- The matched angular section changes to the sine coordinate without
an additional weight, because its cosine is the Jacobian. -/
theorem matchedAngularSection_eq_sine (K : Key) (s slope H w L : ℝ)
    {χ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 1) (hχ : CircleCutoff χ δ) (k : ℝ) :
    matchedAngularSection K s slope H w L χ k =
      Complex.I * L * w / (4 * Real.pi * s) *
      ∫ u : ℝ, wave k (L * Real.sqrt (1-u^2)) *
        (((χ (Real.arcsin u) : ℝ) : ℂ) * ((centeredSineDensity K slope H u : ℝ) : ℂ)) := by
  have hp := Real.pi_gt_three
  let g : ℝ → ℂ := fun u => wave k (L * Real.sqrt (1-u^2)) *
    (((χ (Real.arcsin u) : ℝ) : ℂ) * ((centeredSineDensity K slope H u : ℝ) : ℂ))
  let A : Set ℝ := Ioo (-(Real.pi/2)) (Real.pi/2)
  have hzero : ∀ φ, φ ∉ A → χ φ = 0 := by
    intro φ hφ
    by_contra h
    have h1 := hχ.support (subset_tsupport χ h)
    exact hφ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have himage : ∀ u, u ∉ Real.sin '' A → g u = 0 := by
    intro u hu
    have h1 : χ (Real.arcsin u) = 0 := by
      by_contra h
      have h2 : Real.arcsin u ∈ A := by
        by_contra h3
        exact h (hzero _ h3)
      exact hu ⟨_, h2, Real.sin_arcsin (Real.neg_pi_div_two_lt_arcsin.mp h2.1).le
        (Real.arcsin_lt_pi_div_two.mp h2.2).le⟩
    simp [g,h1]
  have h := integral_image_eq_integral_abs_deriv_smul (s := A) measurableSet_Ioo
    (fun φ _ => (Real.hasDerivAt_sin φ).hasDerivWithinAt)
    (Real.injOn_sin.mono Ioo_subset_Icc_self) g
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero himage] at h
  unfold matchedAngularSection
  congr 1
  change _ = ∫ u, g u
  rw [h, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun φ hφ => by
    simp [hzero φ hφ]]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hc : Real.sqrt (1 - Real.sin φ ^ 2) = Real.cos φ :=
    (Real.cos_eq_sqrt_one_sub_sin_sq hφ.1.le hφ.2.le).symm
  have ht : circleTangent (Real.sin φ) = Real.tan φ := by
    rw [circleTangent,hc,Real.tan_eq_sin_div_cos]
  simp only [g,centeredSineDensity,hc,ht,Real.arcsin_sin hφ.1.le hφ.2.le,
    abs_of_pos (Real.cos_pos_of_mem_Ioo hφ),Complex.real_smul]
  push_cast
  ring

private theorem hasDerivAt_sinePhase (L : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) (-(L * u / Real.sqrt (1 - u ^ 2))) u := by
  have h0 : 0 < 1 - u ^ 2 := by
    linarith [(sq_lt_one_iff_abs_lt_one u).2 hu]
  have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_sub 1
  refine ((h1.sqrt h0.ne').const_mul L).congr_deriv ?_
  field_simp [(Real.sqrt_pos.2 h0).ne']

/-- A matched centred section can be read with any small sine-coordinate
cutoff, not just the pullback of the chosen circle cutoff. -/
theorem exists_matchedAngular_read (K : Key) (s slope H w : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β →
      tsupport β ⊆ Metric.ball 0 δ → β =ᶠ[𝓝 0] 1 →
      RapidDecay fun k => Complex.I * L * w / (4 * Real.pi * s) *
        (∫ u : ℝ, wave k (L*Real.sqrt (1-u^2)) *
          (β u * ((centeredSineDensity K slope H u : ℝ) : ℂ))) -
        matchedAngularSection K s slope H w L χ k := by
  obtain ⟨ε,hε,hF⟩ := exists_contDiffOn_ball (contDiffAt_centeredSineDensity K slope H)
  refine ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, fun χ hχ β hβ hβs hβ1 => ?_⟩
  obtain ⟨hα,hαs,hα1⟩ := circleCutoff_arcsin (min_le_left _ _) hχ
  let α : ℝ → ℂ := fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)
  let O : Set ℝ := Metric.ball 0 (min 1 ε)
  let D : ℝ → ℂ := fun u => (centeredSineDensity K slope H u : ℂ)
  have hD : ContDiffOn ℝ ∞ D O := Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hF.mono (Metric.ball_subset_ball (min_le_right _ _)))
  have hcomp : ∀ f : ℝ → ℂ, tsupport f ⊆ O → HasCompactSupport f := fun f hf =>
    (isCompact_closedBall (0 : ℝ) (min 1 ε)).of_isClosed_subset (isClosed_tsupport _)
      (hf.trans Metric.ball_subset_closedBall)
  have hsm : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ O →
      ContDiff ℝ ∞ (fun u => f u * D u) := fun f h1 h2 =>
    contDiff_mul_of_support Metric.isOpen_ball h1 h2 hD
  have hint : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ O → ∀ k : ℝ,
      Integrable fun u => wave k (L * Real.sqrt (1 - u ^ 2)) *
        (f u * D u) := fun f h1 h2 k =>
    (((contDiff_wave k).continuous.comp (by fun_prop)).mul
      (hsm f h1 h2).continuous).integrable_of_hasCompactSupport
        ((hcomp f h2).mul_right.mul_left)
  let g : ℝ → ℂ := fun u => (β u - α u) * D u
  have hdiff : tsupport (fun u => β u - α u) ⊆ O := by
    refine (closure_minimal ?_ ((isClosed_tsupport β).union (isClosed_tsupport α))).trans
      (union_subset hβs hαs)
    intro u hu
    by_contra h
    rw [mem_union,not_or] at h
    exact hu (by simp only [image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2,sub_zero])
  have hg : ContDiff ℝ ∞ g := hsm _ (hβ.sub hα) hdiff
  have hgs : tsupport g ⊆ tsupport fun u => β u - α u := by
    apply closure_mono
    intro u hu h
    exact hu (by simp only [g,h,zero_mul])
  have hg0 : ∀ u ∈ tsupport g, u ≠ 0 := by
    rintro _ hu rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hu
    filter_upwards [hβ1,hα1] with u h1 h2
    simp only [g,α]
    rw [h1,h2]
    simp
  have hu1 : ∀ u ∈ O, |u| < 1 := fun u hu => by
    have : |u| < min 1 ε := by simpa [O] using hu
    exact this.trans_le (min_le_left _ _)
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) O := by
    refine contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
    linarith [(sq_lt_one_iff_abs_lt_one u).2 (hu1 u hu)]
  have h := rapidDecay_nonstationary (volume : Measure ℝ) Metric.isOpen_ball hφ hg
    (hcomp g (hgs.trans hdiff)) (hgs.trans hdiff) 1 (fun u hu => by
      have h1 := hu1 u (hdiff (hgs hu))
      rw [(hasDerivAt_sinePhase L h1).hasFDerivAt.fderiv]
      have h3 : 0 < 1 - u ^ 2 := by
        linarith [(sq_lt_one_iff_abs_lt_one u).2 h1]
      have h4 := (Real.sqrt_pos.2 h3).ne'
      simpa using ⟨⟨hL.ne',hg0 u hu⟩,h4⟩)
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    (rapidDecay_const_mul (Complex.I * L * w / (4 * Real.pi * s)) h)
  rw [matchedAngularSection_eq_sine K s slope H w L (min_le_left _ _) hχ, ← mul_sub,
    ← integral_sub (hint β hβ hβs k) (hint α hα hαs k)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [g,D]
  ring

end HearingTetrahedra.Wave.RowEvaluation
