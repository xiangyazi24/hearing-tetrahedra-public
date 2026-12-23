import HearingTetrahedra.Wave.WedgeFrontPole.TimeFiber

/-!
# The angle cutoff at an optical azimuth

The cutoff in the angles lives in a given neighbourhood of the direction of the straight path.
It is one where a time cutoff near the length of the straight path or a direction cutoff near
the straight path does not vanish.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The region of the cutoff is a neighbourhood of the critical point. -/
theorem opticalRegion_mem_nhds {e : ℝ} (he : 0 < e) {p : FrontParam} (hr : 0 < p.1)
    (hr' : 0 < p.2.1) : opticalRegion e ∈ 𝓝 (criticalPoint p) := by
  have h1 : IsOpen (opticalRegion e) := by
    have c1 : Continuous fun q : Direction => |q.2.1| := by fun_prop
    have c2 : Continuous fun q : Direction => |q.2.2| := by fun_prop
    have c3 : Continuous fun q : Direction => |q.2.2 - q.1| := by fun_prop
    have c4 : Continuous fun q : Direction => |q.1| := by fun_prop
    exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt c2 continuous_const).inter
      ((isOpen_lt c3 continuous_const).inter (isOpen_lt c4 continuous_const)))
  refine h1.mem_nhds ⟨?_, ?_, ?_, ?_⟩
  · exact abs_lt.mpr (straightLatitude_mem hr hr')
  · simp [criticalPoint]
  · simp [criticalPoint]
  · simpa [criticalPoint] using he

/-- An angle cutoff in a given neighbourhood of the critical point, adapted to small time
and direction windows. -/
theorem exists_local_cutoff {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    {R : Set Direction} (hRn : R ∈ 𝓝 (criticalPoint p₀)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ κ : Direction → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ tsupport κ ⊆ R ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, |directionPhase p q - straightLength p₀| < ε →
          κ q = 1) ∧
        DirectionAdapted σ κ (sinePoint (straightLatitude p₀) 0 0) ε := by
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hRn
  let κ : ContDiffBump (criticalPoint p₀) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hone : ∀ q, dist q (criticalPoint p₀) ≤ r / 4 → κ q = 1 := fun q hq =>
    κ.one_of_mem_closedBall hq
  have hF1 : Continuous fun z : FrontParam × Direction =>
      directionPhase z.1 z.2 - straightLength p₀ :=
    contDiff_directionPhase.continuous.sub continuous_const
  obtain ⟨ε₁, hε₁, h1⟩ := exists_level_radius (p₀ := p₀) isCompact_directionBox
    (Metric.isOpen_ball (x := criticalPoint p₀) (ε := r / 4)) hF1 fun q hq h => by
      rw [eq_criticalPoint hr hr' hq (sub_eq_zero.mp h)]
      exact Metric.mem_ball_self (by linarith)
  let S : Set Direction := Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ
    Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF2 : Continuous fun z : Unit × Direction =>
      sinePoint z.2.1 z.2.2.1 z.2.2.2 - sinePoint (straightLatitude p₀) 0 0 := by
    have h2 : Continuous fun q : Direction => sinePoint q.1 q.2.1 q.2.2 :=
      (contDiff_sinePoint (by fun_prop) (by fun_prop) (by fun_prop)).continuous
    exact (h2.comp continuous_snd).sub continuous_const
  have hlat := straightLatitude_mem hr hr'
  obtain ⟨ε₂, hε₂, h2⟩ := exists_level_radius (p₀ := ()) hS
    (Metric.isOpen_ball (x := (straightLatitude p₀, (0 : ℝ), (0 : ℝ))) (ε := r / 16)) hF2
    fun q hq h => by
      obtain ⟨e1, e2, e3⟩ := sinePoint_injective hlat hq.1 hq.2.1 hq.2.2 (sub_eq_zero.mp h)
      have e4 : q = (straightLatitude p₀, (0 : ℝ), (0 : ℝ)) := Prod.ext e1 (Prod.ext e2 e3)
      rw [e4]
      exact Metric.mem_ball_self (by linarith)
  have h2' := h2.self_of_nhds
  refine ⟨κ, κ.contDiff, κ.hasCompactSupport, ?_, min ε₁ (min ε₂ (r / 16)),
    lt_min hε₁ (lt_min hε₂ (by linarith)), ?_, ?_⟩
  · rw [κ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hball
  · filter_upwards [h1] with p hp q hq h
    exact hone q (Metric.mem_ball.mp (hp q hq (h.trans_le (min_le_left _ _)))).le
  · intro θ hθ α hα α' hα' h a a' ha ha'
    have h3 := h2' (θ, α, α') ⟨Ioo_subset_Icc_self hθ, Ioo_subset_Icc_self hα,
      Ioo_subset_Icc_self hα'⟩ (h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h3
    obtain ⟨k1, k2, k3⟩ := h3
    simp only [Real.dist_eq, sub_zero] at k1 k2 k3
    have k4 := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have k5 := ha'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    apply hone
    rw [criticalPoint, Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    have b1 : |α - a| ≤ |α| + |a| := abs_sub _ _
    have b2 : |α - a - σ * (α' - a')| ≤ |α - a| + |α' - a'| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul]
      rcases hσ with rfl | rfl <;> simp
    have b3 : |α' - a'| ≤ |α'| + |a'| := abs_sub _ _
    exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- An optical azimuth is isolated if the opening is not the quotient of a straight angle by
an integer. -/
theorem exists_isolatedOptical {ν s₀ : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hopt : Real.cos (ν * s₀) = Real.cos (Real.pi * ν)) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ IsolatedOptical ν s₀ ℓ := by
  have hπ := Real.pi_pos
  have h1 : Real.cos (2 * (ν * s₀)) ≠ 1 := by
    intro h
    rw [Real.cos_two_mul, hopt] at h
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * ν)
    have h3 : Real.sin (Real.pi * ν) ^ 2 = 0 := by linarith
    exact hsin (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have c1 : Continuous fun q : ℝ => Real.cos (2 * (ν * s₀) + ν * q) := by fun_prop
  have h2 : ∀ᶠ q : ℝ in 𝓝 0, Real.cos (2 * (ν * s₀) + ν * q) ≠ 1 :=
    c1.continuousAt.eventually_ne (by rwa [mul_zero, add_zero])
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h2
  have hd : 0 < Real.pi / (2 * ν) := by positivity
  refine ⟨min (r / 2) (Real.pi / (2 * ν)), lt_min (half_pos hr) hd, hopt,
    (lt_min (half_pos hr) hd).le, ?_, fun q hq hqℓ hreg => ?_⟩
  · calc ν * min (r / 2) (Real.pi / (2 * ν)) ≤ ν * (Real.pi / (2 * ν)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hν.le
      _ = Real.pi / 2 := by field_simp
      _ < Real.pi := half_lt_self hπ
  · have k1 := hqℓ.trans (min_le_left _ _)
    have k2 := hqℓ.trans (min_le_right _ _)
    rw [← hopt] at hreg
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hreg
    · have h3 : Real.cos (ν * q) = 1 := by
        have e : ν * q = ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast
          linear_combination -hk
        rw [e, Real.cos_int_mul_two_pi]
      have h4 : |ν * q| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hν]
        calc ν * |q| ≤ ν * (Real.pi / (2 * ν)) := mul_le_mul_of_nonneg_left k2 hν.le
          _ = Real.pi / 2 := by field_simp
      obtain ⟨h5, h6⟩ := abs_le.mp h4
      have h7 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp h3
      exact hq ((mul_eq_zero.mp h7).resolve_left hν.ne')
    · refine hball q (mem_ball_zero_iff.mpr ?_) ?_
      · rw [Real.norm_eq_abs]
        linarith
      · have e : 2 * (ν * s₀) + ν * q = (k : ℝ) * (2 * Real.pi) := by linear_combination hk
        rw [e, Real.cos_int_mul_two_pi]

end HearingTetrahedra.Wave.WedgeFrontPole
