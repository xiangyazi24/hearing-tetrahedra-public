import HearingTetrahedra.Wave.PoleMoment.MirrorPoleLimit
import HearingTetrahedra.Wave.PoleMoment.PrincipalValue
import HearingTetrahedra.Wave.PoleMoment.SuperposedReading
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection

/-!
# The principal value over the closed directions as a circle integral

Two-mirror rows with an optical centre. The numerator on the closed directions is the coordinate
across the pole times the running wedge term. The length of the closed path is even, so the
principal value is an ordinary integral of the even part. The law of the total delay reads half
of the circle integral of the row from it.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- The odd part of a function divided by the variable. -/
def oddQuotient (g : ℝ → ℂ) (v : ℝ) : ℂ := (g v - g (-v)) / (2 * (v : ℂ))

/-- The odd part of a smooth function with compact support, divided by the variable, is
integrable. -/
theorem integrable_oddQuotient {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (oddQuotient g) := by
  obtain ⟨K, hK⟩ := (hg.lipschitzWith_of_hasCompactSupport hc (by simp))
  obtain ⟨B, hB⟩ := hc.isCompact.isBounded.exists_norm_le
  have hm : Measurable (oddQuotient g) := by
    have h1 := hg.continuous.measurable
    unfold oddQuotient
    exact (h1.sub (h1.comp measurable_neg)).div
      ((Complex.measurable_ofReal).const_mul (2 : ℂ))
  have hb (v : ℝ) : ‖oddQuotient g v‖ ≤
      (Metric.closedBall (0 : ℝ) B).indicator (fun _ => (K : ℝ)) v := by
    by_cases hv : v ∈ Metric.closedBall (0 : ℝ) B
    · rw [indicator_of_mem hv]
      by_cases h0 : v = 0
      · simp [oddQuotient, h0]
      have h1 := hK.dist_le_mul v (-v)
      rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul] at h1
      rw [oddQuotient, norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        div_le_iff₀ (by positivity)]
      simpa using h1
    · rw [indicator_of_notMem hv]
      have h1 : g v = 0 := by
        by_contra h
        exact hv (mem_closedBall_zero_iff.mpr (hB v (subset_tsupport g h)))
      have h2 : g (-v) = 0 := by
        by_contra h
        have h3 := hB (-v) (subset_tsupport g h)
        rw [norm_neg] at h3
        exact hv (mem_closedBall_zero_iff.mpr h3)
      simp [oddQuotient, h1, h2]
  exact ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    (integrableOn_const (isCompact_closedBall (0 : ℝ) B).measure_lt_top.ne)).mono'
      hm.aestronglyMeasurable (ae_of_all _ hb)

/-- If the phase is even where the numerator does not vanish, the principal value is an ordinary
integral of the odd quotient. -/
theorem poleValue_even {g : ℝ → ℂ} {Ψ : ℝ → ℝ} (l : ℝ)
    (h : ∀ v, g v ≠ 0 ∨ g (-v) ≠ 0 → Ψ (-v) = Ψ v) :
    poleValue (fun v => wave l (Ψ v) * g v) = ∫ v, wave l (Ψ v) * oddQuotient g v := by
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  by_cases hv : g v ≠ 0 ∨ g (-v) ≠ 0
  · rw [h v hv, oddQuotient]
    ring
  · rw [not_or, not_not, not_not] at hv
    simp [oddQuotient, hv.1, hv.2]

/-- The numerator on the closed directions of one directed two-mirror orbit: near the centre the
length and the numerator have their explicit values. The coordinate across the pole of the closed
direction with the vertical cosine `u` is `-2 b u / d`. -/
structure ClosedNumerator (r : Row) (L b d η δ : ℝ) (Ψ X : ℝ → ℝ) (g : ℝ → ℂ) : Prop where
  /-- The length is smooth. -/
  length_smooth : ContDiff ℝ ∞ Ψ
  /-- The numerator is smooth. -/
  numer_smooth : ContDiff ℝ ∞ g
  /-- The cutoff is smooth. -/
  cutoff_smooth : ContDiff ℝ ∞ X
  /-- The cutoff is even. -/
  cutoff_even : ∀ v, X (-v) = X v
  /-- The cutoff is one near the centre. -/
  cutoff_one : X =ᶠ[𝓝 0] 1
  /-- The support of the cutoff is small. -/
  cutoff_small : ∀ u, X (2 * b * u / d) ≠ 0 → |u| < δ
  /-- The length of the closed path. -/
  length_eq : ∀ u, |u| < δ → Ψ (-(2 * b * u / d)) = L * Real.sqrt (1 - u ^ 2)
  /-- The numerator is the coordinate times the running term. -/
  numer_eq : ∀ u, |u| < δ → u ≠ 0 → g (-(2 * b * u / d)) =
    Complex.I * ((-(2 * b * u / d) * (d / (4 * b ^ 2 * Real.sqrt (1 - u ^ 2))) *
      mirrorRunning r.key r.fixed.value (η * u) : ℝ) : ℂ)

namespace ClosedNumerator

variable {r : Row} {L b d η δ : ℝ} {Ψ X : ℝ → ℝ} {g : ℝ → ℂ}

/-- The numerator with the cutoff. -/
def cut (X : ℝ → ℝ) (g : ℝ → ℂ) (v : ℝ) : ℂ := (X v : ℂ) * g v

/-- The cutoff in the sine coordinate vanishes for large arguments. -/
theorem cutoff_zero (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d) {v : ℝ}
    (hv : X v ≠ 0) : |d * v / (2 * b)| < δ := by
  refine h.cutoff_small _ ?_
  rwa [show 2 * b * (d * v / (2 * b)) / d = v by field_simp]

/-- The numerator with the cutoff is smooth with compact support. -/
theorem cut_facts (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d) :
    ContDiff ℝ ∞ (cut X g) ∧ HasCompactSupport (cut X g) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp h.cutoff_smooth).mul h.numer_smooth,
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * b / d * δ)) fun v hv => ?_⟩
  by_contra h1
  have h2 : X v ≠ 0 := fun h3 => h1 (by simp [cut, h3])
  have h3 := h.cutoff_zero hb hd h2
  rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by positivity : 0 < 2 * b),
    div_lt_iff₀ (by positivity)] at h3
  refine hv (mem_closedBall_zero_iff.mpr ?_)
  rw [Real.norm_eq_abs]
  calc |v| = d * |v| / d := by field_simp
    _ ≤ δ * (2 * b) / d := by gcongr
    _ = 2 * b / d * δ := by ring

/-- The length is even where the cutoff does not vanish. -/
theorem length_even (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d) {v : ℝ}
    (hv : X v ≠ 0) : Ψ (-v) = Ψ v := by
  have h1 := h.cutoff_zero hb hd hv
  have h2 := h.length_eq (d * v / (2 * b)) h1
  have h3 := h.length_eq (-(d * v / (2 * b))) (by rwa [abs_neg])
  rw [show 2 * b * (d * v / (2 * b)) / d = v by field_simp] at h2
  rw [show 2 * b * -(d * v / (2 * b)) / d = -v by field_simp, neg_neg, neg_sq] at h3
  rw [h2, h3]

/-- The value of the density at a closed direction. -/
theorem density_eq (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d)
    (hη : η = 1 ∨ η = -1) (hδ : δ ≤ 1) (ρ : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) :
    ((Ψ (-(2 * b * u / d)) * ρ (Ψ (-(2 * b * u / d))) : ℝ) : ℂ) *
        oddQuotient (cut X g) (-(2 * b * u / d)) =
      Complex.I * ((L * d / (4 * b ^ 2) : ℝ) : ℂ) *
        (((X (2 * b * u / d) * ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) * mirrorEven r u) := by
  have hXn : X (-(2 * b * u / d)) = X (2 * b * u / d) := h.cutoff_even _
  by_cases hX : X (2 * b * u / d) = 0
  · simp [oddQuotient, cut, hXn, hX]
  have hu1 := h.cutoff_small u hX
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by
    have := (sq_lt_one_iff_abs_lt_one u).mpr (hu1.trans_le hδ)
    linarith)
  have e1 := h.numer_eq u hu1 hu
  have e2 := h.numer_eq (-u) (by rwa [abs_neg]) (neg_ne_zero.mpr hu)
  have hw : 2 * b * -u / d = -(2 * b * u / d) := by ring
  rw [hw, neg_neg, neg_sq, mul_neg] at e2
  have hE : mirrorEven r u = (((mirrorRunning r.key r.fixed.value (η * u) : ℝ) : ℂ) +
      ((mirrorRunning r.key r.fixed.value (-(η * u)) : ℝ) : ℂ)) / 2 := by
    rw [mirrorEven_eq]
    rcases hη with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, neg_neg, add_comm]
  rw [h.length_eq u hu1, oddQuotient, cut, cut, neg_neg, hXn, e1, e2, hE]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hsC : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  generalize Real.sqrt (1 - u ^ 2) = w at hsC ⊢
  push_cast
  field_simp
  ring

/-- The density in the sine coordinate is integrable for every smooth law. -/
theorem density_integrable (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d)
    (hη : η = 1 ∨ η = -1) (hδ : δ ≤ 1) (hL : 0 < L) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    Integrable fun u => ((X (2 * b * u / d) * ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) *
      mirrorEven r u := by
  obtain ⟨hs, hc⟩ := h.cut_facts hb hd
  let γ : ℝ → ℂ := fun v => ((Ψ v * ρ (Ψ v) : ℝ) : ℂ)
  have hγ : Continuous γ := Complex.continuous_ofReal.comp
    (h.length_smooth.continuous.mul (hρ.continuous.comp h.length_smooth.continuous))
  have h1 : Integrable fun v => γ v * oddQuotient (cut X g) v := by
    let K : Set ℝ := Metric.closedBall 0 (2 * b / d * δ)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (2 * b / d * δ)).exists_bound_of_continuousOn
      hγ.continuousOn
    have h2 := integrable_oddQuotient hs hc
    refine (h2.norm.const_mul M).mono' (hγ.aestronglyMeasurable.mul h2.1) (ae_of_all _ fun v => ?_)
    rw [norm_mul]
    by_cases hv : X v = 0
    · have h3 : oddQuotient (cut X g) v = 0 := by simp [oddQuotient, cut, h.cutoff_even, hv]
      simp [h3]
    · refine mul_le_mul_of_nonneg_right (hM v (mem_closedBall_zero_iff.mpr ?_)) (norm_nonneg _)
      have h3 := h.cutoff_zero hb hd hv
      rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by positivity : 0 < 2 * b),
        div_lt_iff₀ (by positivity)] at h3
      rw [Real.norm_eq_abs]
      calc |v| = d * |v| / d := by field_simp
        _ ≤ δ * (2 * b) / d := by gcongr
        _ = 2 * b / d * δ := by ring
  have hne : -(2 * b / d) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hC : Complex.I * ((L * d / (4 * b ^ 2) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  refine ((h1.comp_mul_left' hne).const_mul
    (Complex.I * ((L * d / (4 * b ^ 2) : ℝ) : ℂ))⁻¹).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
  have h4 := h.density_eq hb hd hη hδ ρ (u := u) hu
  have h5 : -(2 * b / d) * u = -(2 * b * u / d) := by ring
  simp only [γ, h5]
  rw [h4, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

/-- The integral over the closed directions in the sine coordinate. -/
theorem integral_eq (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d)
    (hη : η = 1 ∨ η = -1) (hδ : δ ≤ 1) (ρ : ℝ → ℝ) (k : ℝ) :
    1 / (2 * Real.pi) * (∫ v, wave k (Ψ v) * (((Ψ v * ρ (Ψ v) : ℝ) : ℂ) *
        oddQuotient (cut X g) v)) =
      Complex.I * L / (4 * Real.pi * b) * ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (((X (2 * b * u / d) * ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) * mirrorEven r u) := by
  let F : ℝ → ℂ := fun v => wave k (Ψ v) * (((Ψ v * ρ (Ψ v) : ℝ) : ℂ) * oddQuotient (cut X g) v)
  have hq : 0 < 2 * b / d := by positivity
  have h1 := Measure.integral_comp_mul_left F (-(2 * b / d))
  rw [abs_inv, abs_neg, abs_of_pos hq, Complex.real_smul] at h1
  have h2 : ∫ v, F v = ((2 * b / d : ℝ) : ℂ) * ∫ u, F (-(2 * b / d) * u) := by
    rw [h1, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hq.ne', Complex.ofReal_one, one_mul]
  have h3 : ∫ u, F (-(2 * b / d) * u) = Complex.I * ((L * d / (4 * b ^ 2) : ℝ) : ℂ) *
      ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (((X (2 * b * u / d) * ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) * mirrorEven r u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    have h5 : -(2 * b / d) * u = -(2 * b * u / d) := by ring
    simp only [F, h5]
    rw [h.density_eq hb hd hη hδ ρ hu]
    by_cases hX : X (2 * b * u / d) = 0
    · simp [hX]
    · rw [h.length_eq u (h.cutoff_small u hX)]
      ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  change 1 / (2 * Real.pi) * (∫ v, F v) = _
  rw [h2, h3]
  generalize (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
    (((X (2 * b * u / d) * ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) * mirrorEven r u)) = Z
  push_cast
  field_simp

end ClosedNumerator

/-- **The principal value reads half of the circle integral.** There is a radius, depending only
on the row, such that every numerator with its closed form in half of this radius reads half of
the circle integral of the row, up to rapid decay. -/
theorem exists_circle_reading {r : Row} (ho : r.owner = .c3) (hc : r.key.den r.key.c₀ = 0)
    {L : ℝ} (hL : 0 < L) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ {b d η δ : ℝ} {Ψ X : ℝ → ℝ}
      {g : ℝ → ℂ}, 0 < b → 0 < d → b = r.key.Q * r.key.skew → (η = 1 ∨ η = -1) → δ ≤ δ₀ / 2 →
      ClosedNumerator r L b d η δ Ψ X g → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ρ =ᶠ[𝓝 L] 1 →
        ∀ χ : ℝ → ℝ, CircleCutoff χ δ₀ → RapidDecay fun k =>
          1 / (2 * Real.pi) * (∫ v, wave k (Ψ v) * (((Ψ v * ρ (Ψ v) : ℝ) : ℂ) *
            oddQuotient (ClosedNumerator.cut X g) v)) - rowCircle χ L r k / 2 := by
  obtain ⟨δ₀, hδ₀, hδ₁, hread⟩ := exists_mirrorEven_read ho hc hL
  refine ⟨δ₀, hδ₀, hδ₁, fun {b d η δ Ψ X g} hb hd hbQ hη hδ h ρ hρ hρ1 χ hχ => ?_⟩
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow (T := 1 / 2) (by norm_num) (by norm_num)
  let A : ℝ → ℂ := fun u => ((X (2 * b * u / d) * ρ (L * s (u ^ 2)) : ℝ) : ℂ)
  have hin : ContDiff ℝ ∞ fun u : ℝ => 2 * b * u / d := (contDiff_const.mul contDiff_id).div_const d
  have hls : ContDiff ℝ ∞ fun u : ℝ => L * s (u ^ 2) :=
    contDiff_const.mul (hs.1.comp (contDiff_id.pow 2))
  have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp
    ((h.cutoff_smooth.comp hin).mul (hρ.comp hls))
  have hAs : tsupport A ⊆ Metric.ball 0 δ₀ := by
    refine (closure_minimal (fun u hu => ?_) (Metric.isClosed_closedBall (x := (0 : ℝ))
      (ε := δ₀ / 2))).trans (Metric.closedBall_subset_ball (by linarith))
    have h1 : X (2 * b * u / d) ≠ 0 := fun h1 => hu (by simp [A, h1])
    have h2 := ((h.cutoff_small u h1).trans_le hδ).le
    simpa using h2
  have hs0 : s 0 = 1 := by
    rw [hs.2 0 (by norm_num)]
    simp
  have hA1 : A =ᶠ[𝓝 0] 1 := by
    have h1 : Tendsto (fun u : ℝ => 2 * b * u / d) (𝓝 0) (𝓝 0) := by
      simpa using hin.continuous.tendsto 0
    have h2 : Tendsto (fun u : ℝ => L * s (u ^ 2)) (𝓝 0) (𝓝 L) := by
      simpa [hs0] using hls.continuous.tendsto 0
    filter_upwards [h1.eventually h.cutoff_one, h2.eventually hρ1] with u e1 e2
    simp only [A, e1, e2, Pi.one_apply, mul_one, Complex.ofReal_one]
  have hAE (u : ℝ) : A u = ((X (2 * b * u / d) * ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ) := by
    by_cases hX : X (2 * b * u / d) = 0
    · simp [A, hX]
    · have h1 := (h.cutoff_small u hX).trans_le hδ
      have h2 : |u ^ 2| < 1 / 2 := by
        rw [abs_pow]
        nlinarith [abs_nonneg u]
      simp only [A, hs.2 _ h2]
  have hi := h.density_integrable hb hd hη (by linarith) hL hρ
  simp only [← hAE] at hi
  refine (congrArg RapidDecay (funext fun k => ?_)).mp (hread χ hχ A hA hAs hA1 hi)
  rw [h.integral_eq hb hd hη (by linarith) ρ k]
  have hbC : (b : ℂ) = r.key.Q * r.key.skew := by
    rw [hbQ]
    push_cast
    rfl
  simp only [hAE]
  rw [hbC]

end HearingTetrahedra.Wave.PoleMoment
