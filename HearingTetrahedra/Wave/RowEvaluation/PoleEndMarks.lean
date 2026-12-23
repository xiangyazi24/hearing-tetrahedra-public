import HearingTetrahedra.Wave.PoleMoment.SliceResponse
import HearingTetrahedra.Wave.RowEvaluation.PoleCrossMoment
import HearingTetrahedra.Wave.RowEvaluation.PolePlaneFlux

/-!
# The marks at the end of a glide band

After the exchange of the two marks the first one carries the transverse profile of the section
and the second one is equal to one near it. The base integral of a plane wave is close to the
kernel of the short gap, which is the moment of the integral over the marks in the chart.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The marks at the end of a band. The mark at the frame coordinates `((y₀, y₁), t)` has the
aperture `α y₀ β y₁ l t`, where `α` contains the transverse profile. The aperture `b` of the other
mark is one near the first one. The functions `C` and `g` are the cutoffs of the displacement and
of the relative frequency, and `f` is the step function along the rays. -/
structure PoleEndMarks (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (b : Point → ℝ)
    (α β l : ℝ → ℝ) (C g : Point → ℝ) (f : ℝ → ℝ) : Prop where
  /-- The cutoffs of the marks along the rays. -/
  marks : SectionMarks (fun t => (l t : ℂ)) (fun r => (C r : ℂ)) f (o 0) (fun w => (g w : ℂ))
  /-- The transverse profile is smooth. -/
  cross_smooth : ContDiff ℝ ∞ α
  /-- The transverse profile has compact support. -/
  cross_compact : HasCompactSupport α
  /-- The transverse profile is even. -/
  cross_even : ∀ t, α (-t) = α t
  /-- The aperture along the normal is smooth. -/
  normal_smooth : ContDiff ℝ ∞ β
  /-- The aperture along the normal has compact support. -/
  normal_compact : HasCompactSupport β
  /-- The aperture along the rays is smooth. -/
  line_smooth : ContDiff ℝ ∞ l
  /-- The aperture along the rays has compact support. -/
  line_compact : HasCompactSupport l
  /-- The two transverse factors are one near the origin. -/
  cross_one : ∃ R : ℝ, 0 < R ∧ ∀ t, |t| < R → α t = 1 ∧ β t = 1
  /-- The aperture of the other mark is smooth. -/
  base_smooth : ContDiff ℝ ∞ b
  /-- The aperture of the other mark has compact support. -/
  base_compact : HasCompactSupport b
  /-- The aperture of the other mark is one near the support of the first one, and the cutoff of
  the displacement is one near the origin. -/
  base_one : ∃ ρ : ℝ, 0 < ρ ∧ (∀ x ∈ tsupport (frameAperture o p₀ (crossAperture α β) l),
    ∀ r : Point, ‖r‖ < ρ → b (x + r) = 1) ∧ ∀ r : Point, ‖r‖ < ρ → C r = 1
  /-- The cutoff of the relative frequency is one near the origin. -/
  freq_near : ∃ R : ℝ, 0 < R ∧ ∀ w : Point, ‖w‖ < R → g w = 1
  /-- The cutoff of the relative frequency lies between zero and one. -/
  freq_bound : ∀ w, ‖1 - (g w : ℂ)‖ ≤ 1

namespace PoleEndMarks

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {b : Point → ℝ} {α β l : ℝ → ℝ}
  {C g : Point → ℝ} {f : ℝ → ℝ} (hm : PoleEndMarks o p₀ b α β l C g f)

include hm

/-- The transverse aperture is smooth with compact support, and it is one near the origin. -/
theorem plane_facts : ContDiff ℝ ∞ (crossAperture α β) ∧ HasCompactSupport (crossAperture α β) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ y, ‖y‖ < R → crossAperture α β y = 1 := by
  have hc (i : Fin 2) : ContDiff ℝ ∞ fun y : Plane => y i := by fun_prop
  refine ⟨(hm.cross_smooth.comp (hc 0)).mul (hm.normal_smooth.comp (hc 1)), ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hm.cross_compact.isCompact.isBounded.exists_norm_le
    obtain ⟨r', hr'⟩ := hm.normal_compact.isCompact.isBounded.exists_norm_le
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (|r| + |r'|)) fun y hy => ?_
    by_contra h0
    have h1 : |y 0| ≤ r := hr _ (subset_tsupport α fun h => h0 (by simp [crossAperture, h]))
    have h2 : |y 1| ≤ r' := hr' _ (subset_tsupport β fun h => h0 (by simp [crossAperture, h]))
    refine hy (mem_closedBall_zero_iff.mpr ?_)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h3 : ‖y 0‖ ≤ |r| := h1.trans (le_abs_self r)
    have h4 : ‖y 1‖ ≤ |r'| := h2.trans (le_abs_self r')
    nlinarith [norm_nonneg (y 0), norm_nonneg (y 1), abs_nonneg r, abs_nonneg r']
  · obtain ⟨R, hR, h1⟩ := hm.cross_one
    refine ⟨R, hR, fun y hy => ?_⟩
    rw [crossAperture, (h1 _ ((PiLp.norm_apply_le y 0).trans_lt hy)).1,
      (h1 _ ((PiLp.norm_apply_le y 1).trans_lt hy)).2, one_mul]

/-- The aperture of the first mark is smooth with compact support. -/
theorem frame_facts : ContDiff ℝ ∞ (frameAperture o p₀ (crossAperture α β) l) ∧
    HasCompactSupport (frameAperture o p₀ (crossAperture α β) l) := by
  obtain ⟨h1, h2, -⟩ := hm.plane_facts
  have hc := contDiff_frameCoord o p₀
  refine ⟨(h1.comp (contDiff_fst.comp hc)).mul (hm.line_smooth.comp (contDiff_snd.comp hc)), ?_⟩
  refine HasCompactSupport.intro ((h2.isCompact.prod hm.line_compact.isCompact).image
    (continuous_framePoint o p₀)) fun z hz => ?_
  by_contra h0
  exact hz ⟨frameCoord o p₀ z, ⟨subset_tsupport _ fun h => h0 (by simp [frameAperture, h]),
    subset_tsupport l fun h => h0 (by simp [frameAperture, h])⟩, framePoint_frameCoord o p₀ z⟩

/-- The transform of the transverse aperture as a complex function. -/
theorem complex_plane : ContDiff ℝ ∞ (fun y => (crossAperture α β y : ℂ)) ∧
    HasCompactSupport (fun y => (crossAperture α β y : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hm.plane_facts.1,
    hm.plane_facts.2.1.comp_left (g := Complex.ofReal) rfl⟩

/-- The aperture along the normal as a complex function. -/
theorem complex_normal : ContDiff ℝ ∞ (fun t => (β t : ℂ)) ∧
    HasCompactSupport (fun t => (β t : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hm.normal_smooth,
    hm.normal_compact.comp_left (g := Complex.ofReal) rfl⟩

/-- **The plane wave and the kernel of the short gap**, for the exchanged marks. -/
theorem exists_kernel {ξ : Dir → Point} (hξ : ContDiff ℝ ∞ ξ) {M : Point × Dir → ℝ}
    (hM : ContDiff ℝ ∞ M) (e : Point ≃ᵃⁱ[ℝ] Point) : ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k → ∀ d, ‖ξ d‖ = 1 →
        ‖planeResponse e (frameAperture o p₀ (crossAperture α β) l) (fun y => (b y : ℂ)) f p₀ (o 0)
            ξ M κ k d - ((k / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
          kernelResponse (frameAperture o p₀ (crossAperture α β) l) (fun r => (C r : ℂ)) f p₀ (o 0)
            (fun w => (g w : ℂ)) ξ M κ k d‖ ≤ D / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨h1, h2⟩ := hm.frame_facts
  obtain ⟨ρ, hρ, h3, h4⟩ := hm.base_one
  obtain ⟨R, hR, h5⟩ := hm.freq_near
  obtain ⟨η, hη, h6⟩ := exists_response_kernel e h1.continuous h2
    (c := fun y => (b y : ℂ)) (Complex.ofRealCLM.contDiff.comp hm.base_smooth)
    (hm.base_compact.comp_left (g := Complex.ofReal) rfl) hm.marks.step p₀ (o 0) hρ
    (fun x hx r hr => by rw [h3 x hx r hr, Complex.ofReal_one]) hm.marks.shift.continuous
    hm.marks.shift_compact (fun r hr => by rw [h4 r hr, Complex.ofReal_one]) hξ hM
  exact ⟨η, hη, h6 _ hm.marks.freq hm.marks.freq_support R hR
    (fun w hw => by rw [h5 w hw, Complex.ofReal_one]) hm.freq_bound⟩

/-- The kernel of the short gap at a direction of the chart. -/
theorem kernel_chart {ξ : Dir → Point} (hξ : ContDiff ℝ ∞ ξ) {M : Point × Dir → ℝ}
    (hM : ContDiff ℝ ∞ M) {χ : Plane × ℝ → Dir} {Ψ ζ : Plane × ℝ → ℝ} {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ) (x : Plane × ℝ)
    (hphase : ∀ y t, dirPhase ξ M (framePoint o p₀ (y, t)) (framePoint o p₀ (y, t)) (χ x) =
      ⟪y, x.1⟫ + t * ζ x + Ψ x) :
    kernelResponse (frameAperture o p₀ (crossAperture α β) l) (fun r => (C r : ℂ)) f p₀ (o 0)
        (fun w => (g w : ℂ)) ξ M κ k (χ x) =
      ∫ s, κ s * (wave k s * (wave k (Ψ x) *
        (apertureTransform (fun y => (crossAperture α β y : ℂ)) k x.1 *
          innerAmplitude (fun t => (l t : ℂ)) (fun r => (C r : ℂ)) f (o 0) (fun w => (g w : ℂ)) ζ
            (fun x => ξ (χ x)) s k x))) := by
  rw [kernelResponse_chart hξ hM hm.plane_facts.1.continuous hm.line_smooth.continuous
    hm.marks.shift.continuous hm.marks.shift_compact hm.marks.step.continuous
    hm.marks.freq.continuous hm.marks.freq_compact hκ hκc hm.frame_facts.2 k x hphase]
  simp only [cutAmplitude_eq hm.marks.line.continuous hm.marks.line_compact
    hm.marks.shift.continuous hm.marks.shift_compact hm.marks.step.continuous (o 0)
    hm.marks.freq.continuous hm.marks.freq_compact]

end PoleEndMarks

end HearingTetrahedra.Wave.RowEvaluation
