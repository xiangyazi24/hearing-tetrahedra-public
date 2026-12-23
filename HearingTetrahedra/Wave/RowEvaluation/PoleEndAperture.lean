import HearingTetrahedra.Wave.RowEvaluation.OpticalSectionStatements
import HearingTetrahedra.Wave.RowEvaluation.PoleEndMarks

/-!
# The apertures at the end of a glide band

The apertures at the base point are chosen first. Every end section with small support,
transverse to the band, then has marks: the profile is even across the band, and the first
aperture is one near the support of the second one.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A product aperture whose factors vanish outside an interval has small support. -/
theorem tsupport_productAperture (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point)
    {α β l : ℝ → ℝ} {t : ℝ} (hα : ∀ s, 2 * t < |s| → α s = 0) (hβ : ∀ s, 2 * t < |s| → β s = 0)
    (hl : ∀ s, 2 * t < |s| → l s = 0) :
    tsupport (frameAperture o p₀ (crossAperture α β) l) ⊆ Metric.closedBall p₀ (8 * t) := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  let x := frameCoord o p₀ z
  have hz' : α (x.1 0) * β (x.1 1) * l x.2 ≠ 0 := hz
  have h0 : |x.1 0| ≤ 2 * t := not_lt.mp fun h => hz' (by rw [hα _ h]; ring)
  have h1 : |x.1 1| ≤ 2 * t := not_lt.mp fun h => hz' (by rw [hβ _ h]; ring)
  have h2 : |x.2| ≤ 2 * t := not_lt.mp fun h => hz' (by rw [hl _ h]; ring)
  have ht : 0 ≤ t := by linarith [abs_nonneg (x.1 0)]
  have h3 : ‖x.1‖ ≤ 3 * t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x.1 0), abs_nonneg (x.1 1)]
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_sub_le_frameCoord o p₀ z).trans (by change 2 * ‖x.1‖ + |x.2| ≤ _; linarith)

/-- A smooth aperture that is one on a large ball. -/
theorem exists_base_aperture (p₀ : Point) {t : ℝ} (ht : 0 < t) : ∃ b : Point → ℝ,
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ Metric.closedBall p₀ (12 * t) ∧
      ∀ z, ‖z - p₀‖ ≤ 10 * t → b z = 1 := by
  obtain ⟨b, hb, -, hbs, hb1, -⟩ := exists_radial_bump (V := Point) (r := 10 * t)
    (R := 12 * t) (by positivity) (by linarith)
  have hs : tsupport (fun z => b (z - p₀)) ⊆ Metric.closedBall p₀ (12 * t) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_eq_norm, ← mem_closedBall_zero_iff]
    exact hbs (subset_tsupport b hy)
  exact ⟨fun z => b (z - p₀), hb.comp (contDiff_id.sub contDiff_const),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs, hs,
      fun z hz => hb1 _ hz⟩

/-- The product of one cutoff in the three coordinates of a frame. -/
theorem productAperture_facts (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) {β : ℝ → ℝ}
    {t : ℝ} (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ s, 2 * t < |s| → β s = 0)
    (hβ1 : ∀ s, |s| ≤ t → β s = 1) :
    ContDiff ℝ ∞ (frameAperture o p₀ (crossAperture β β) β) ∧
      HasCompactSupport (frameAperture o p₀ (crossAperture β β) β) ∧
      ∀ z ∈ Metric.ball p₀ t, frameAperture o p₀ (crossAperture β β) β z = 1 := by
  refine ⟨?_, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_productAperture o p₀ hβ0 hβ0 hβ0), fun z hz => ?_⟩
  · have hfr := contDiff_frameCoord o p₀
    have h1 (i : Fin 2) : ContDiff ℝ ∞ fun z => (frameCoord o p₀ z).1 i := by
      have h2 : ContDiff ℝ ∞ fun y : Plane => y i := by fun_prop
      exact h2.comp (contDiff_fst.comp hfr)
    exact ((hβ.comp (h1 0)).mul (hβ.comp (h1 1))).mul (hβ.comp (contDiff_snd.comp hfr))
  · rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 (i : Fin 3) : β ⟪z - p₀, o i⟫ = 1 := hβ1 _ (((abs_real_inner_le_norm _ _).trans_eq
      (by rw [o.norm_eq_one, mul_one])).trans hz.le)
    change β ⟪z - p₀, o 1⟫ * β ⟪z - p₀, o 2⟫ * β ⟪z - p₀, o 0⟫ = 1
    rw [h1, h1, h1]
    norm_num

/-- The marks of the section: the line, the gap, the step and the frequency cutoff. -/
theorem exists_section_marks {p : Point} (hp : ‖p‖ = 1) {β : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ Metric.closedBall 0 (2 * t))
    (hβ1 : ∀ s, |s| ≤ t → β s = 1) : ∃ C g : Point → ℝ, (∀ r, ‖r‖ < t / 4 → C r = 1) ∧
      (∀ w, ‖w‖ < 1 / 16 → g w = 1) ∧ (∀ w, ‖1 - (g w : ℂ)‖ ≤ 1) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < t / 2 ∧ (∀ s ≤ -ℓ, f s = 0) ∧
        ∀ s, ℓ ≤ s → f s = 1) → SectionMarks (fun s => (β s : ℂ)) (fun r => (C r : ℂ)) f p
          (fun w => (g w : ℂ)) := by
  obtain ⟨C, hC, -, hCs, hC1, hCr⟩ := exists_radial_bump (V := Point) (r := t / 4) (R := t / 2)
    (by positivity) (by linarith)
  let g : Point → ℝ := radialCutoff (1 / 16) (1 / 8)
  have hg : ContDiff ℝ ∞ g := contDiff_radialCutoff _ _
  have hgs : tsupport g ⊆ Metric.closedBall 0 (1 / 8) :=
    tsupport_radialCutoff (by norm_num) (by norm_num)
  have hg1 (w : Point) (hw : ‖w‖ ≤ 1 / 16) : g w = 1 :=
    radialCutoff_one (by norm_num) (by norm_num) hw
  obtain ⟨hC', hCc', hCs'⟩ := complex_cutoff hC hCs
  obtain ⟨hg', hgc', hgs'⟩ := complex_cutoff hg hgs
  obtain ⟨hβ', hβc', -⟩ := complex_cutoff hβ hβs
  refine ⟨C, g, fun r hr => hC1 r hr.le, fun w hw => hg1 w hw.le,
    fun w => norm_one_sub_radialCutoff _ _ w, fun f hf hends => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, hz0, hz1⟩ := hends
  exact {
    line := hβ'
    line_compact := hβc'
    shift := hC'
    shift_compact := hCc'
    shift_one := ⟨t / 4, by positivity, fun r hr => by rw [hC1 r hr.le, Complex.ofReal_one]⟩
    step := hf
    step_ends := ⟨ℓ, t / 2, hz0, hz1, fun z hz => by
      rw [hβ1 z (by linarith), Complex.ofReal_one], hCs'⟩
    unit := hp
    freq := hg'
    freq_support := hgs'.trans (Metric.closedBall_subset_ball (by norm_num))
    freq_one := Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 16))
      fun w hw => by
        change (g w : ℂ) = 1
        rw [hg1 w (mem_ball_zero_iff.mp hw).le, Complex.ofReal_one]
    shift_map := fun S r => by rw [hCr (S r) r (S.norm_map r)]
    freq_map := fun S r => by rw [show g (S r) = g r from radialCutoff_map _ _ S r] }

/-- The cut of the second aperture across the band does not change a profile with small support. -/
theorem profile_mul_aperture (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point)
    {P : SectionProfile} {inner outer t : ℝ} (hP : EndProfile P inner outer) (ho : outer ≤ t)
    (horg : P.origin = p₀) (hframe : P.frame 1 = o 1 ∨ P.frame 1 = -o 1) {β : ℝ → ℝ}
    (hβ1 : ∀ s, |s| ≤ t → β s = 1) :
    (fun z => P.profile (P.across z) * frameAperture o p₀ (crossAperture β β) β z) =
      frameAperture o p₀ (crossAperture P.profile β) β := by
  funext z
  have h1 : P.profile (P.across z) = P.profile ⟪z - p₀, o 1⟫ := by
    rw [SectionProfile.across, horg]
    rcases hframe with h2 | h2
    · rw [h2]
    · rw [h2, inner_neg_right, hP.even]
  rw [h1]
  change P.profile ⟪z - p₀, o 1⟫ * (β ⟪z - p₀, o 1⟫ * β ⟪z - p₀, o 2⟫ * β ⟪z - p₀, o 0⟫) =
    P.profile ⟪z - p₀, o 1⟫ * β ⟪z - p₀, o 2⟫ * β ⟪z - p₀, o 0⟫
  by_cases h2 : t < |⟪z - p₀, o 1⟫|
  · rw [hP.zero _ (by linarith)]
    ring
  · rw [hβ1 _ (not_lt.mp h2)]
    ring

/-- **Marks for every section with small support.** The first aperture is one near the support of
the second one. The transverse profile enters only with its values. -/
theorem exists_end_apertures (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) {R : ℝ}
    (hR : 0 < R) : ∃ (b b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b p₀ R ∧ IsAperture b₁ p₀ R ∧
      0 < r₁ ∧ 0 < size ∧ (∀ z ∈ Metric.ball p₀ r₁, b z = 1 ∧ b₁ z = 1) ∧
      ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step → ContDiff ℝ ∞ P.profile →
        HasCompactSupport P.profile → EndProfile P inner outer → outer < size → P.origin = p₀ →
        (P.frame 1 = o 1 ∨ P.frame 1 = -o 1) →
        (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧ ∀ t, ℓ ≤ t → P.step t = 1) →
        ∃ (β l : ℝ → ℝ) (C g : Point → ℝ), PoleEndMarks o p₀ b P.profile β l C g P.step ∧
          (fun z => P.profile (P.across z) * b₁ z) =
            frameAperture o p₀ (crossAperture P.profile β) l := by
  obtain ⟨t, ht, hRt⟩ : ∃ t : ℝ, 0 < t ∧ R = 16 * t := ⟨R / 16, by positivity, by ring⟩
  obtain ⟨b, hb, hbc, hbs, hb1⟩ := exists_base_aperture p₀ ht
  obtain ⟨β, hβ, hβc, hβs, hβ1, -⟩ := exists_radial_bump (V := ℝ) (r := t) (R := 2 * t) ht
    (by linarith)
  have hβ0 (s : ℝ) (hs : 2 * t < |s|) : β s = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    absurd (mem_closedBall_zero_iff.mp (hβs h)) (not_le.mpr hs)
  obtain ⟨hb₁, hb₁c, hb₁1⟩ := productAperture_facts o p₀ hβ hβ0 hβ1
  have hone (z : Point) (hz : z ∈ Metric.ball p₀ t) :
      b z = 1 ∧ frameAperture o p₀ (crossAperture β β) β z = 1 := by
    refine ⟨hb1 z ?_, hb₁1 z hz⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hev := Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ ht) hone
  obtain ⟨C, g, hC1, hg1, hg2, hmarks⟩ := exists_section_marks (o.norm_eq_one 0) ht hβ hβs hβ1
  refine ⟨b, frameAperture o p₀ (crossAperture β β) β, t, t / 2,
    ⟨hb, hbc, hbs.trans (Metric.closedBall_subset_ball (by linarith)), hev.mono fun z hz => hz.1⟩,
    ⟨hb₁, hb₁c, (tsupport_productAperture o p₀ hβ0 hβ0 hβ0).trans
      (Metric.closedBall_subset_ball (by linarith)), hev.mono fun z hz => hz.2⟩, ht,
    by positivity, hone, fun P inner outer hstep hprof hprofc hP hout horg hframe hends => ?_⟩
  have hin := hP.inner_pos
  have hlt := hP.inner_lt
  have hP0 (s : ℝ) (hs : 2 * t < |s|) : P.profile s = 0 := hP.zero s (by linarith)
  refine ⟨β, β, C, g, ?_, profile_mul_aperture o p₀ hP (by linarith) horg hframe hβ1⟩
  exact {
    marks := hmarks P.step hstep hends
    cross_smooth := hprof
    cross_compact := hprofc
    cross_even := hP.even
    normal_smooth := hβ
    normal_compact := hβc
    line_smooth := hβ
    line_compact := hβc
    cross_one := ⟨inner, hin, fun s hs => ⟨hP.one s hs.le, hβ1 s (hs.le.trans (by linarith))⟩⟩
    base_smooth := hb
    base_compact := hbc
    base_one := ⟨t / 4, by positivity, fun x hx r hr => by
      have h1 := tsupport_productAperture o p₀ hP0 hβ0 hβ0 hx
      rw [Metric.mem_closedBall, dist_eq_norm] at h1
      refine hb1 _ ?_
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith), fun r hr => hC1 r hr⟩
    freq_near := ⟨1 / 16, by norm_num, hg1⟩
    freq_bound := hg2 }

end HearingTetrahedra.Wave.RowEvaluation
