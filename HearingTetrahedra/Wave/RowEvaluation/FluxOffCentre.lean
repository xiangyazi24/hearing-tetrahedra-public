import HearingTetrahedra.Wave.RowEvaluation.FluxMatching

/-!
# The flux away from the central direction

The integral over the marks and the directions at a section does not feel the directions away
from the centre. If the transverse frequency is not small, the integral over the transverse
aperture decays. If it is small, the phase has no critical point in the circle coordinate,
uniformly in the marks and in short times.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The parameters of the marks: the longitudinal position, the displacement and the relative
frequency. -/
abbrev MarkParam (V : Type*) := ℝ × (V × V)

/-- The phase in the circle coordinate, with all other variables and the time as parameters. -/
def circlePhase (n : V → ℝ) (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V)
    (z : ((MarkParam V × W) × ℝ) × ℝ) : ℝ :=
  z.1.1.1.1 * ζ (z.1.1.2, z.2) + Ψ (z.1.1.2, z.2) +
    (⟪z.1.1.1.2.1, z.1.1.1.2.2⟫ + -(z.1.2 * n (ν (z.1.1.2, z.2) - z.1.1.1.2.2)))

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] in
/-- The phase is smooth. -/
theorem contDiff_circlePhase {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (circlePhase n Ψ ζ ν) := by
  have h1 : ContDiff ℝ ∞ fun z : ((MarkParam V × W) × ℝ) × ℝ => (z.1.1.2, z.2) := by fun_prop
  unfold circlePhase
  exact ((ContDiff.mul (by fun_prop) (hζ.comp h1)).add (hΨ.comp h1)).add
    ((ContDiff.inner ℝ (by fun_prop) (by fun_prop)).add
      (ContDiff.mul (by fun_prop) (hn.comp ((hν.comp h1).sub (by fun_prop)))).neg)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] in
/-- At vanishing transverse frequency and time the slope in the circle coordinate is the slope
of the length. -/
private theorem circleSlope_zero {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν)
    (t : MarkParam V) (u : ℝ) (h : fderiv ℝ ζ (0, u) (0, 1) = 0) :
    sliceDeriv (fun _ => (1 : ℝ)) (circlePhase n Ψ ζ ν) (((t, 0), 0), u) =
      fderiv ℝ Ψ (0, u) (0, 1) := by
  rw [← fderiv_slice (fun _ => (1 : ℝ)) (contDiff_circlePhase hn hΨ hζ hν)]
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : W) u
  have h1 := ((hζ.differentiable (by simp) (0, u)).hasFDerivAt.comp u hi).const_mul t.1
  have h2 := (hΨ.differentiable (by simp) (0, u)).hasFDerivAt.comp u hi
  have h3 := (h1.add h2).add_const ⟪t.2.1, t.2.2⟫
  have h4 : (fun q => circlePhase n Ψ ζ ν (((t, 0), 0), q)) =
      fun q => t.1 * ζ (0, q) + Ψ (0, q) + ⟪t.2.1, t.2.2⟫ := by
    funext q
    simp [circlePhase]
  rw [h4]
  refine (congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h3.fderiv).trans ?_
  simp [h]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] in
/-- The slope in the circle coordinate does not vanish for small transverse frequencies and
short times. -/
theorem exists_circle_slope {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {Ψ ζ : W × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hζ : ContDiff ℝ ∞ ζ) {ν : W × ℝ → V} (hν : ContDiff ℝ ∞ ν)
    {A : Set (MarkParam V)} (hA : IsCompact A) {K : Set (W × ℝ)} (hK : IsCompact K)
    (hΨ1 : ∀ u, (0, u) ∈ K → fderiv ℝ Ψ (0, u) (0, 1) ≠ 0)
    (hζ1 : ∀ u, (0, u) ∈ K → fderiv ℝ ζ (0, u) (0, 1) = 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t ∈ A, ∀ w u, (w, u) ∈ K → ∀ s, ‖w‖ ≤ μ → |s| ≤ μ →
      sliceDeriv (fun _ => (1 : ℝ)) (circlePhase n Ψ ζ ν) (((t, w), s), u) ≠ 0 := by
  let S := sliceDeriv (fun _ => (1 : ℝ)) (circlePhase n Ψ ζ ν)
  have hS : Continuous S :=
    (contDiff_sliceDeriv contDiff_const (contDiff_circlePhase hn hΨ hζ hν)).continuous
  let F : (MarkParam V × (W × ℝ)) × ℝ → ℝ := fun z =>
    |S (((z.1.1, z.1.2.1), z.2), z.1.2.2)| + (‖z.1.2.1‖ + |z.2|)
  have hF : Continuous F := (hS.comp (by fun_prop)).abs.add (by fun_prop)
  have hpos : ∀ z ∈ (A ×ˢ K) ×ˢ Icc (-1 : ℝ) 1, 0 < F z := by
    rintro ⟨⟨t, w, u⟩, s⟩ ⟨⟨_, hwu⟩, _⟩
    by_cases h : ‖w‖ + |s| = 0
    · have h1 := (add_eq_zero_iff_of_nonneg (norm_nonneg w) (abs_nonneg s)).mp h
      obtain rfl := norm_eq_zero.mp h1.1
      obtain rfl := abs_eq_zero.mp h1.2
      have h2 : S (((t, 0), 0), u) ≠ 0 := by
        rw [show S (((t, 0), 0), u) = _ from circleSlope_zero hn hΨ hζ hν t u (hζ1 u hwu)]
        exact hΨ1 u hwu
      exact add_pos_of_pos_of_nonneg (abs_pos.mpr h2) (by positivity)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (lt_of_le_of_ne (by positivity) (Ne.symm h))
  obtain ⟨μ, hμ, hle⟩ := ((hA.prod hK).prod isCompact_Icc).exists_forall_le' hF.continuousOn hpos
  refine ⟨min 1 (μ / 3), lt_min one_pos (by positivity), fun t ht w u hwu s hw hs h0 => ?_⟩
  have h1 := hle ((t, (w, u)), s) ⟨⟨ht, hwu⟩, abs_le.mp (hs.trans (min_le_left _ _))⟩
  have h2 : S (((t, w), s), u) = 0 := h0
  simp only [F, h2, abs_zero, zero_add] at h1
  linarith [hw.trans (min_le_right _ _), hs.trans (min_le_right _ _)]

/-- The integral over the marks other than the transverse position. -/
def innerAmplitude (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ)
    (ζ : W × ℝ → ℝ) (ν : W × ℝ → V) (s k : ℝ) (x : W × ℝ) : ℂ :=
  ∫ t : MarkParam V, wave k (t.1 * ζ x) * (wave k (⟪t.2.1, t.2.2⟫ + -(s * ‖ν x - t.2.2‖)) *
    markAmplitude l C f p b t)

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- The inner amplitude is continuous in the time and the directions. -/
theorem continuous_innerAmplitude_joint {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) {ζ : W × ℝ → ℝ}
    (hζ : Continuous ζ) {ν : W × ℝ → V} (hν : Continuous ν) (k : ℝ) :
    Continuous fun z : ℝ × (W × ℝ) => innerAmplitude l C f p b ζ ν z.1 k z.2 := by
  let T := markAmplitude l C f p b
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have hT : Continuous T := (hl.comp continuous_fst).mul (((hC.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp ((hf.comp continuous_fst).sub (hf.comp
      (continuous_fst.add ((by fun_prop : Continuous fun t : ℝ × (V × V) => t.2.1).inner
        continuous_const)))))).mul (hb.comp (by fun_prop)))
  have hTi : Integrable T := hT.integrable_of_hasCompactSupport
    ((hlc.isCompact.prod (hCc.isCompact.prod hbc.isCompact)).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_markAmplitude l C f p b))
  refine continuous_of_dominated (fun x => ?_) (fun x => ae_of_all _ fun t => ?_) hTi.norm
    (ae_of_all _ fun t => ?_)
  · exact ((hw.comp (by fun_prop)).mul ((hw.comp ((Continuous.inner (by fun_prop)
      (by fun_prop)).add (by fun_prop))).mul hT)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_wave, norm_wave, one_mul, one_mul]
  · exact (hw.comp (continuous_const.mul (hζ.comp continuous_snd))).mul ((hw.comp
      (continuous_const.add (continuous_fst.mul ((hν.comp continuous_snd).sub
        continuous_const).norm).neg)).mul continuous_const)

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- The inner amplitude is continuous in the directions. -/
theorem continuous_innerAmplitude {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) {ζ : W × ℝ → ℝ}
    (hζ : Continuous ζ) {ν : W × ℝ → V} (hν : Continuous ν) (s k : ℝ) :
    Continuous (innerAmplitude l C f p b ζ ν s k) :=
  (continuous_innerAmplitude_joint hl hlc hC hCc hf p hb hbc hζ hν k).comp
    (continuous_const.prodMk continuous_id : Continuous fun x : W × ℝ => (s, x))

/-- The amplitude of the marks is a product. -/
theorem cutAmplitude_eq {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) (a : W → ℂ)
    (ζ : W × ℝ → ℝ) (ν : W × ℝ → V) (s k : ℝ) (x : W × ℝ) :
    cutAmplitude a l C f p b ζ ν s k x =
      apertureTransform a k x.1 * innerAmplitude l C f p b ζ ν s k x := by
  rw [innerAmplitude, (integral_markAmplitude hl hlc hC hCc hf p hb hbc (ν x) (ζ x) s k).2,
    apertureTransform, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [real_inner_comm]
  ring

/-- The part with transverse frequencies that are not small. -/
theorem exists_far_bound {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) {a : W → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (Ψ ζ : W × ℝ → ℝ) (ν : W × ℝ → V)
    {H : W × ℝ → ℂ} (hH : Continuous H) (hHc : HasCompactSupport H) {R : ℝ} (hR : 0 < R)
    (hHR : ∀ x, H x ≠ 0 → R ≤ ‖x.1‖) (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s k : ℝ, 1 ≤ k →
      ‖∫ x, wave k (Ψ x) * H x * cutAmplitude a l C f p b ζ ν s k x‖ ≤ D / k ^ N := by
  obtain ⟨D, hD, hdec⟩ := exists_aperture_decay ha hac hR N
  let J := ∫ t, ‖markAmplitude l C f p b t‖
  have hJ : 0 ≤ J := integral_nonneg fun t => norm_nonneg _
  have hHi : Integrable H := hH.integrable_of_hasCompactSupport hHc
  refine ⟨(∫ x, ‖H x‖) * (D / R ^ N * J), mul_nonneg (integral_nonneg fun x => norm_nonneg _)
    (by positivity), fun s k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  refine (norm_integral_le_of_norm_le (hHi.norm.mul_const (D / R ^ N * J / k ^ N))
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, norm_wave, one_mul]
    by_cases hx : H x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [cutAmplitude_eq hl hlc hC hCc hf p hb hbc, norm_mul]
    have h1 : ‖innerAmplitude l C f p b ζ ν s k x‖ ≤ J := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_mul, norm_wave, one_mul, J]
    have h2 : ‖apertureTransform a k x.1‖ ≤ D / R ^ N / k ^ N := by
      refine (hdec x.1 (hHR x hx) k hk0).trans ?_
      rw [div_div, mul_comm (R ^ N), ← mul_pow]
      have := hHR x hx
      gcongr
    calc _ ≤ D / R ^ N / k ^ N * J := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [integral_mul_const]
    ring

end HearingTetrahedra.Wave.RowEvaluation
