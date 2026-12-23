import HearingTetrahedra.Wave.PeriodicTrace.RowCircle
import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary

/-!
# The row circle in the sine coordinate

Rows with a half-turn closure, `Q = 1`. In the coordinate `u = sin φ` the circle integral of a
row is an oscillatory integral with phase `L √(1 - u²)`, and its density is the regular wedge
function at `σ tan φ` minus the frozen number. Up to rapid decay the integral does not depend on
the cutoff.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A function that is analytic at a point is smooth in a ball. -/
theorem exists_contDiffOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (h : ContDiffAt ℝ ω f x) :
    ∃ ε : ℝ, 0 < ε ∧ ContDiffOn ℝ ∞ f (Metric.ball x ε) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (h.eventually (by simp))
  exact ⟨ε, hε, fun y hy => ((hb y hy).of_le le_top).contDiffWithinAt⟩

/-- The tangent as a function of the sine. -/
def circleTangent (u : ℝ) : ℝ := u / Real.sqrt (1 - u ^ 2)

/-- The density of a row with a half-turn closure in the sine coordinate. -/
def circleDensity (r : Row) (u : ℝ) : ℝ :=
  r.key.wedge (r.key.skew * circleTangent u) - r.fixed.value

/-- The wedge function is even. -/
theorem wedge_neg (K : Key) (t : ℝ) : K.wedge (-t) = K.wedge t := by
  simp only [Key.wedge, Key.den, Real.arctan_neg, mul_neg, Real.cos_neg]

/-- A row with `Q = 1` has amplitude one. -/
theorem amplitude_eq_one {r : Row} (hQ : r.key.Q = 1) : r.owner.amplitude = 1 := by
  obtain ⟨o, K, f, hs⟩ := r
  cases o with
  | c3 => exact absurd hQ (ne_of_lt hs)
  | _ => norm_num [Slot.amplitude]

/-- The row term at the square of the tangent. -/
theorem term_sq {r : Row} (hQ : r.key.Q = 1) (t : ℝ) :
    r.term waveVaryingFn waveOneFn (t ^ 2) =
      r.key.skew⁻¹ * (r.key.wedge (r.key.skew * t) - r.fixed.value) := by
  have h0 : r.key.c₀ = 0 := by simp [Key.c₀, hQ]
  have h1 : r.key.c₁ = r.key.skew := by simp [Key.c₁, hQ]
  have h2 : waveVaryingFn r.key (t ^ 2) = r.key.wedge (r.key.skew * t) := by
    simp only [waveVaryingFn, h0, h1, Real.sqrt_sq_eq_abs, zero_add, zero_sub, wedge_neg]
    rcases abs_choice t with h | h
    · rw [h]
      ring
    · rw [h, mul_neg, wedge_neg]
      ring
  simp only [Row.term, Row.coeff, amplitude_eq_one hQ, hQ, Pi.smul_apply, Pi.sub_apply, h2,
    waveOneFn, smul_eq_mul, one_mul, mul_one, one_div]

/-- At normal incidence the running denominator does not vanish. -/
theorem den_zero_ne (K : Key) : K.den 0 ≠ 0 := by
  intro h
  have h1 : Real.cos (Real.pi * K.nu) = 1 := by
    simp only [Key.den, Real.arctan_zero, mul_zero, Real.cos_zero] at h
    linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h1
  apply K.active (2 * n)
  have h2 : Real.pi * K.nu = Real.pi * (2 * (n : ℝ)) := by rw [← hn]; ring
  have h3 := mul_left_cancel₀ Real.pi_ne_zero h2
  rw [Key.nu] at h3
  rw [h3]
  push_cast
  ring

/-- The density is analytic at the centre. -/
theorem contDiffAt_circleDensity (r : Row) : ContDiffAt ℝ ω (circleDensity r) 0 := by
  have h1 : ContDiffAt ℝ ω (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 0 :=
    ContDiffAt.sqrt (by fun_prop) (by norm_num)
  have h2 : ContDiffAt ℝ ω circleTangent 0 := contDiffAt_id.div h1 (by norm_num)
  have h3 : ContDiffAt ℝ ω (fun u => r.key.den (r.key.skew * circleTangent u)) 0 := by
    unfold Key.den
    have h5 : ContDiffAt ℝ ω (fun u => Real.arctan (r.key.skew * circleTangent u)) 0 :=
      Real.contDiff_arctan.contDiffAt.comp 0 (contDiffAt_const.mul h2)
    exact ((contDiffAt_const.mul h5).cos).sub contDiffAt_const
  have h4 : r.key.den (r.key.skew * circleTangent 0) ≠ 0 := by
    simpa [circleTangent] using den_zero_ne r.key
  exact (contDiffAt_const.div h3 h4).sub contDiffAt_const

/-- An angular cutoff in the sine coordinate. -/
theorem circleCutoff_arcsin {χ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 1) (hχ : CircleCutoff χ δ) :
    ContDiff ℝ ∞ (fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)) ∧
      tsupport (fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)) ⊆ Metric.ball 0 δ ∧
        (fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)) =ᶠ[𝓝 0] 1 := by
  have hp := Real.pi_gt_three
  have hin : ∀ u, Real.arcsin u ∈ tsupport χ → |u| < δ := by
    intro u hu
    have h1 := hχ.support hu
    have h2 : u < 1 := Real.arcsin_lt_pi_div_two.mp (by linarith [h1.2])
    have h3 : -1 < u := Real.neg_pi_div_two_lt_arcsin.mp (by linarith [h1.1])
    rw [← Real.sin_arcsin h3.le h2.le]
    exact Real.abs_sin_le_abs.trans_lt (abs_lt.mpr h1)
  have hsupp : tsupport (fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)) ⊆
      Real.arcsin ⁻¹' tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport χ).preimage Real.continuous_arcsin)
    intro u hu
    exact subset_tsupport χ fun h => hu (by simp [h])
  have hball : tsupport (fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)) ⊆ Metric.ball 0 δ := by
    intro u hu
    simpa using hin u (hsupp hu)
  refine ⟨?_, hball, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ tsupport fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)
    · have h1 := abs_lt.mp ((hin u (hsupp hu)).trans_le hδ)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp u (hχ.smooth.contDiffAt.comp u
        (Real.contDiffAt_arcsin h1.1.ne' h1.2.ne))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hu)
  · have h1 : Tendsto Real.arcsin (𝓝 0) (𝓝 0) := by
      simpa using Real.continuous_arcsin.tendsto 0
    filter_upwards [h1.eventually hχ.near_one] with u hu
    simp [hu]

/-- The row circle as an integral over the sine. -/
theorem rowCircle_eq_sine {r : Row} (hQ : r.key.Q = 1) {χ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    (hχ : CircleCutoff χ δ) (L k : ℝ) :
    rowCircle χ L r k = Complex.I * L / (4 * Real.pi * r.key.skew) *
      ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (((χ (Real.arcsin u) : ℝ) : ℂ) * ((circleDensity r u : ℝ) : ℂ)) := by
  have hp := Real.pi_gt_three
  let g : ℝ → ℂ := fun u => wave k (L * Real.sqrt (1 - u ^ 2)) *
    (((χ (Real.arcsin u) : ℝ) : ℂ) * ((r.key.skew⁻¹ * circleDensity r u : ℝ) : ℂ))
  let s : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hzero : ∀ φ, φ ∉ s → χ φ = 0 := by
    intro φ hφ
    by_contra h
    have h1 := hχ.support (subset_tsupport χ h)
    exact hφ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have himage : ∀ u, u ∉ Real.sin '' s → g u = 0 := by
    intro u hu
    have h1 : χ (Real.arcsin u) = 0 := by
      by_contra h
      have h2 : Real.arcsin u ∈ s := by
        by_contra h3
        exact h (hzero _ h3)
      exact hu ⟨_, h2, Real.sin_arcsin (Real.neg_pi_div_two_lt_arcsin.mp h2.1).le
        (Real.arcsin_lt_pi_div_two.mp h2.2).le⟩
    simp [g, h1]
  have h := integral_image_eq_integral_abs_deriv_smul (s := s) measurableSet_Ioo
    (fun φ _ => (Real.hasDerivAt_sin φ).hasDerivWithinAt)
    (Real.injOn_sin.mono Ioo_subset_Icc_self) g
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero himage] at h
  have h1 : ∫ φ : ℝ, Complex.exp (Complex.I * ((k * L * Real.cos φ : ℝ) : ℂ)) *
      ((Real.cos φ * χ φ * r.term waveVaryingFn waveOneFn (Real.tan φ ^ 2) : ℝ) : ℂ) =
      ∫ u, g u := by
    rw [h, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) fun φ hφ => by
      simp [hzero φ hφ]]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have h2 : Real.sqrt (1 - Real.sin φ ^ 2) = Real.cos φ :=
      (Real.cos_eq_sqrt_one_sub_sin_sq hφ.1.le hφ.2.le).symm
    have h3 : circleTangent (Real.sin φ) = Real.tan φ := by
      rw [circleTangent, h2, Real.tan_eq_sin_div_cos]
    simp only [g, circleDensity, h2, h3, Real.arcsin_sin hφ.1.le hφ.2.le, term_sq hQ,
      abs_of_pos (Real.cos_pos_of_mem_Ioo hφ), wave, Complex.real_smul]
    push_cast
    ring_nf
  have hσ : (r.key.skew : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.key.skewPos.ne'
  have h4 : ∫ u, g u = (r.key.skew : ℂ)⁻¹ * ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
      (((χ (Real.arcsin u) : ℝ) : ℂ) * ((circleDensity r u : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [g]
    push_cast
    ring
  rw [rowCircle, h1, h4]
  field_simp

/-- The derivative of the circle phase in the sine coordinate. -/
private theorem hasDerivAt_circlePhase (L : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) (-(L * u / Real.sqrt (1 - u ^ 2))) u := by
  have h0 : 0 < 1 - u ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one u).mpr hu
    linarith
  have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_sub 1
  refine ((h1.sqrt h0.ne').const_mul L).congr_deriv ?_
  have h2 := (Real.sqrt_pos.mpr h0).ne'
  field_simp

/-- The row circle may be read with any small cutoff in the sine coordinate. -/
theorem exists_circle_read {r : Row} (hQ : r.key.Q = 1) {L : ℝ} (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β →
      tsupport β ⊆ Metric.ball 0 δ → β =ᶠ[𝓝 0] 1 →
        RapidDecay fun k => Complex.I * L / (4 * Real.pi * r.key.skew) *
          (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
            (β u * ((circleDensity r u : ℝ) : ℂ))) - rowCircle χ L r k := by
  obtain ⟨ε, hε, hF⟩ := exists_contDiffOn_ball (contDiffAt_circleDensity r)
  refine ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, fun χ hχ β hβ hβs hβ1 => ?_⟩
  obtain ⟨hα, hαs, hα1⟩ := circleCutoff_arcsin (min_le_left _ _) hχ
  let α : ℝ → ℂ := fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)
  let O : Set ℝ := Metric.ball 0 (min 1 ε)
  have hD : ContDiffOn ℝ ∞ (fun u => ((circleDensity r u : ℝ) : ℂ)) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hF.mono (Metric.ball_subset_ball (min_le_right _ _)))
  have hcomp : ∀ f : ℝ → ℂ, tsupport f ⊆ O → HasCompactSupport f := fun f hf =>
    (isCompact_closedBall (0 : ℝ) (min 1 ε)).of_isClosed_subset (isClosed_tsupport _)
      (hf.trans Metric.ball_subset_closedBall)
  have hsm : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ O →
      ContDiff ℝ ∞ (fun u => f u * ((circleDensity r u : ℝ) : ℂ)) := fun f h1 h2 =>
    contDiff_mul_of_support Metric.isOpen_ball h1 h2 hD
  have hint : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ O → ∀ k : ℝ,
      Integrable fun u => wave k (L * Real.sqrt (1 - u ^ 2)) *
        (f u * ((circleDensity r u : ℝ) : ℂ)) := fun f h1 h2 k =>
    (((contDiff_wave k).continuous.comp (by fun_prop)).mul
      (hsm f h1 h2).continuous).integrable_of_hasCompactSupport
        ((hcomp f h2).mul_right.mul_left)
  let g : ℝ → ℂ := fun u => (β u - α u) * ((circleDensity r u : ℝ) : ℂ)
  have hdiff : tsupport (fun u => β u - α u) ⊆ O := by
    refine (closure_minimal ?_ ((isClosed_tsupport β).union (isClosed_tsupport α))).trans
      (union_subset hβs hαs)
    intro u hu
    by_contra h
    rw [mem_union, not_or] at h
    exact hu (by simp only [image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2, sub_zero])
  have hg : ContDiff ℝ ∞ g := hsm _ (hβ.sub hα) hdiff
  have hgs : tsupport g ⊆ tsupport fun u => β u - α u := by
    apply closure_mono
    intro u hu h
    exact hu (by simp only [g, h, zero_mul])
  have hg0 : ∀ u ∈ tsupport g, u ≠ 0 := by
    rintro _ hu rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hu
    filter_upwards [hβ1, hα1] with u h1 h2
    simp only [g, α]
    rw [h1, h2]
    simp
  have hu1 : ∀ u ∈ O, |u| < 1 := fun u hu => by
    have : |u| < min 1 ε := by simpa [O] using hu
    exact this.trans_le (min_le_left _ _)
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) O := by
    refine contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
    have := (sq_lt_one_iff_abs_lt_one u).mpr (hu1 u hu)
    linarith
  have h := rapidDecay_nonstationary (volume : Measure ℝ) Metric.isOpen_ball hφ hg
    (hcomp g (hgs.trans hdiff)) (hgs.trans hdiff) 1 (fun u hu => by
      have h1 := hu1 u (hdiff (hgs hu))
      have h2 := (hasDerivAt_circlePhase L h1).hasFDerivAt.fderiv
      rw [h2]
      have h3 : 0 < 1 - u ^ 2 := by
        have := (sq_lt_one_iff_abs_lt_one u).mpr h1
        linarith
      have h4 := (Real.sqrt_pos.mpr h3).ne'
      simpa using ⟨⟨hL.ne', hg0 u hu⟩, h4⟩)
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    (rapidDecay_const_mul (Complex.I * L / (4 * Real.pi * r.key.skew)) h)
  rw [rowCircle_eq_sine hQ (min_le_left _ _) hχ, ← mul_sub,
    ← integral_sub (hint β hβ hβs k) (hint α hα hαs k)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [g]
  ring

end HearingTetrahedra.Wave.RowEvaluation
