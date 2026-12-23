import HearingTetrahedra.Wave.RowEvaluation.LinkAperture

/-!
# The apertures and cutoffs of the marks at the base point

The second mark has an aperture that is one on a ball about the base point. The first mark has a
small product aperture. The displacement of the marks and the relative frequency have cutoffs
that are one near the origin.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- The apertures of the first mark in the coordinates of the frame, and the cutoffs of the
displacement and of the relative frequency. The aperture `c` of the second mark is one within `σ`
of the base point. -/
structure BaseMarks (c : Point → ℂ) (p₀ : Point) (σ : ℝ) (a : Plane → ℝ) (l : ℝ → ℝ)
    (C b : Point → ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < σ
  /-- The second mark is one near the base point. -/
  second : ∀ z, ‖z - p₀‖ < σ → c z = 1
  /-- The transverse aperture is smooth. -/
  plane_smooth : ContDiff ℝ ∞ a
  /-- The support of the transverse aperture. -/
  plane_support : tsupport a ⊆ Metric.closedBall 0 (σ / 8)
  /-- The transverse aperture is one near the origin. -/
  plane_one : ∀ y, ‖y‖ ≤ σ / 16 → a y = 1
  /-- The transverse aperture is radial. -/
  plane_radial : ∀ y y', ‖y‖ = ‖y'‖ → a y = a y'
  /-- The longitudinal aperture is smooth. -/
  line_smooth : ContDiff ℝ ∞ l
  /-- The support of the longitudinal aperture. -/
  line_support : tsupport l ⊆ Metric.closedBall 0 (σ / 8)
  /-- The longitudinal aperture is one near the origin. -/
  line_one : ∀ t, ‖t‖ ≤ σ / 16 → l t = 1
  /-- The cutoff of the displacement is smooth. -/
  shift_smooth : ContDiff ℝ ∞ C
  /-- The support of the cutoff of the displacement. -/
  shift_support : tsupport C ⊆ Metric.closedBall 0 (σ / 32)
  /-- The cutoff of the displacement is one near the origin. -/
  shift_one : ∀ r, ‖r‖ ≤ σ / 64 → C r = 1
  /-- The cutoff of the relative frequency is smooth. -/
  freq_smooth : ContDiff ℝ ∞ b
  /-- The support of the cutoff of the relative frequency. -/
  freq_support : tsupport b ⊆ Metric.closedBall 0 (1 / 8)
  /-- The cutoff of the relative frequency is one near the origin. -/
  freq_one : ∀ w, ‖w‖ ≤ 1 / 16 → b w = 1
  /-- The cutoff of the relative frequency lies between zero and one. -/
  freq_bound : ∀ w, ‖1 - (b w : ℂ)‖ ≤ 1

/-- There are apertures and cutoffs for every radius. -/
theorem exists_baseMarks {c : Point → ℂ} {p₀ : Point} {σ : ℝ} (hσ : 0 < σ)
    (hc : ∀ z, ‖z - p₀‖ < σ → c z = 1) : ∃ a l C b, BaseMarks c p₀ σ a l C b := by
  obtain ⟨a, ha, _, has, ha1, har⟩ := exists_radial_bump (V := Plane) (r := σ / 16) (R := σ / 8)
    (by positivity) (by linarith)
  obtain ⟨l, hl, _, hls, hl1, _⟩ := exists_unit_bump (V := ℝ) (r := σ / 16) (R := σ / 8)
    (by positivity) (by linarith)
  obtain ⟨C, hC, _, hCs, hC1, _⟩ := exists_unit_bump (V := Point) (r := σ / 64) (R := σ / 32)
    (by positivity) (by linarith)
  obtain ⟨b, hb, _, hbs, hb1, hb2⟩ := exists_unit_bump (V := Point) (r := 1 / 16) (R := 1 / 8)
    (by norm_num) (by norm_num)
  exact ⟨a, l, C, b, hσ, hc, ha, has, ha1, har, hl, hls, hl1, hC, hCs, hC1, hb, hbs, hb1, hb2⟩

/-- A real smooth function with support in a closed ball, as a complex function. -/
theorem complex_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : V → ℝ} (hg : ContDiff ℝ ∞ g) {R : ℝ}
    (hs : tsupport g ⊆ Metric.closedBall 0 R) : ContDiff ℝ ∞ (fun y => (g y : ℂ)) ∧
      HasCompactSupport (fun y => (g y : ℂ)) ∧
        tsupport (fun y => (g y : ℂ)) ⊆ Metric.closedBall 0 R := by
  have h1 : tsupport (fun y => (g y : ℂ)) ⊆ tsupport g :=
    closure_mono fun y hy h => hy (by simp [h])
  exact ⟨Complex.ofRealCLM.contDiff.comp hg, (isCompact_closedBall (0 : V) R).of_isClosed_subset
    (isClosed_tsupport _) (h1.trans hs), h1.trans hs⟩

namespace BaseMarks

variable {c : Point → ℂ} {p₀ : Point} {σ : ℝ} {a : Plane → ℝ} {l : ℝ → ℝ} {C b : Point → ℝ}

/-- The aperture of the first mark is smooth with small compact support, and it is one near the
base point. -/
theorem first (h : BaseMarks c p₀ σ a l C b) (o : OrthonormalBasis (Fin 3) ℝ Point) :
    ContDiff ℝ ∞ (frameAperture o p₀ a l) ∧ HasCompactSupport (frameAperture o p₀ a l) ∧
      tsupport (frameAperture o p₀ a l) ⊆ Metric.closedBall p₀ (3 * (σ / 8)) ∧
        ∀ z, ‖z - p₀‖ < σ / 32 → frameAperture o p₀ a l z = 1 := by
  have hσ := h.pos
  have hfr := contDiff_frameCoord o p₀
  have hs := tsupport_frameAperture o p₀ h.plane_support h.line_support
  refine ⟨(h.plane_smooth.comp (contDiff_fst.comp hfr)).mul
    (h.line_smooth.comp (contDiff_snd.comp hfr)),
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs, hs, fun z hz => ?_⟩
  have h0 (i : Fin 3) : |⟪z - p₀, o i⟫| ≤ ‖z - p₀‖ := by
    have := abs_real_inner_le_norm (z - p₀) (o i)
    rwa [o.norm_eq_one, mul_one] at this
  have h1 : ‖(frameCoord o p₀ z).1‖ ≤ σ / 16 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    change ‖⟪z - p₀, o 1⟫‖ ^ 2 + ‖⟪z - p₀, o 2⟫‖ ^ 2 ≤ _
    have h2 := (h0 1).trans hz.le
    have h3 := (h0 2).trans hz.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg ⟪z - p₀, o 1⟫, abs_nonneg ⟪z - p₀, o 2⟫]
  have h2 : ‖(frameCoord o p₀ z).2‖ ≤ σ / 16 := (h0 0).trans (hz.le.trans (by linarith))
  simp only [frameAperture, h.plane_one _ h1, h.line_one _ h2, mul_one]

/-- The second mark is one near the support of the first mark. -/
theorem second_one (h : BaseMarks c p₀ σ a l C b) (o : OrthonormalBasis (Fin 3) ℝ Point) :
    ∀ x ∈ tsupport (frameAperture o p₀ a l), ∀ r : Point, ‖r‖ < σ / 64 → c (x + r) = 1 := by
  intro x hx r hr
  have hσ := h.pos
  have h1 := Metric.mem_closedBall.mp ((h.first o).2.2.1 hx)
  rw [dist_eq_norm] at h1
  refine h.second _ ?_
  have h2 := norm_add_le (x - p₀) r
  rw [show x - p₀ + r = x + r - p₀ by abel] at h2
  linarith

/-- The support of the cutoff of the relative frequency, as a complex function. -/
theorem freq_ball (h : BaseMarks c p₀ σ a l C b) :
    tsupport (fun w => (b w : ℂ)) ⊆ Metric.ball 0 (1 / 4) :=
  (complex_cutoff h.freq_smooth h.freq_support).2.2.trans
    (Metric.closedBall_subset_ball (by norm_num))

/-- The cutoff of the relative frequency is one near the origin, as a complex function. -/
theorem freq_eventually (h : BaseMarks c p₀ σ a l C b) : (fun w => (b w : ℂ)) =ᶠ[𝓝 0] 1 := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : Point) (by norm_num : (0 : ℝ) < 1 / 16)]
    with w hw
  simp [h.freq_one w (mem_closedBall_zero_iff.mp hw)]

end BaseMarks

end HearingTetrahedra.Wave.PoleMoment
