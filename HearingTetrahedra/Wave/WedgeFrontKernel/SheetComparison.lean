import HearingTetrahedra.Wave.WedgeFrontKernel.SheetDirections

/-!
# The hyperbolic paths and one sheet of the front kernel

The cutoff in the angles is chosen first. It is one where a time cutoff near the length of the
straight path or a direction cutoff near the straight path does not vanish. The integral over
the hyperbolic paths then agrees with the integral over directions up to every power of the
frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The region of the angle cutoff is a neighbourhood of the critical point. -/
theorem cutoffRegion_mem_nhds {ν : ℝ} {p : FrontParam} (hr : 0 < p.1) (hr' : 0 < p.2.1)
    (hs : RegularAzimuth ν p.2.2.2) : cutoffRegion ν p ∈ 𝓝 (criticalPoint p) := by
  have h1 : IsOpen (cutoffRegion ν p) := by
    have c1 : Continuous fun q : Direction => |q.2.1| := by fun_prop
    have c2 : Continuous fun q : Direction => |q.2.2| := by fun_prop
    have c3 : Continuous fun q : Direction => |q.2.2 - q.1| := by fun_prop
    have c4 : Continuous fun q : Direction => p.2.2.2 + q.1 := by fun_prop
    exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt c2 continuous_const).inter
      ((isOpen_lt c3 continuous_const).inter ((isOpen_regularAzimuth ν).preimage c4)))
  refine h1.mem_nhds ⟨?_, ?_, ?_, ?_⟩
  · exact abs_lt.mpr (straightLatitude_mem hr hr')
  · simp [criticalPoint]
  · simp [criticalPoint]
  · simpa [criticalPoint] using hs

/-- The angles of a pair of directions are determined by the pair. -/
theorem sinePoint_injective {θ₀ θ α α' : ℝ} (hθ₀ : θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hα : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hα' : α' ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (h : sinePoint θ α α' = sinePoint θ₀ 0 0) :
    θ = θ₀ ∧ α = 0 ∧ α' = 0 := by
  have hπ := Real.pi_pos
  have h0 : Real.sin θ = Real.sin θ₀ := congrFun h 0
  have h1 : Real.cos θ * Real.sin α = Real.cos θ₀ * Real.sin 0 := congrFun h 1
  have h2 : Real.cos θ * Real.sin α' = Real.cos θ₀ * Real.sin 0 := congrFun h 2
  have e0 : θ = θ₀ := Real.injOn_sin hθ (Ioo_subset_Icc_self hθ₀) h0
  have hc : Real.cos θ ≠ 0 := by
    rw [e0]
    exact (Real.cos_pos_of_mem_Ioo hθ₀).ne'
  rw [Real.sin_zero, mul_zero] at h1 h2
  have e (t : ℝ) (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (h : Real.cos θ * Real.sin t = 0) :
      t = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])).mp
      ((mul_eq_zero.mp h).resolve_left hc)
  exact ⟨e0, e α hα h1, e α' hα' h2⟩

/-- An angle cutoff adapted to small time and direction windows. -/
theorem exists_angle_cutoff {ν : ℝ} {p₀ : FrontParam} (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1)
    (hs : RegularAzimuth ν p₀.2.2.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ κ : Direction → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ cutoffRegion ν p₀ ∧ ∃ ε : ℝ, 0 < ε ∧
        (∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, |directionPhase p q - straightLength p₀| < ε →
          κ q = 1) ∧
        ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
          ∀ α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
            ‖sinePoint θ α α' - sinePoint (straightLatitude p₀) 0 0‖ < ε →
              ∀ a a' : ℝ, |a| < ε → |a'| < ε →
                κ ((α - a) - σ * (α' - a'), θ, α - a) = 1 := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (cutoffRegion_mem_nhds hr hr' hs)
  let κ : ContDiffBump (criticalPoint p₀) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hone : ∀ q, dist q (criticalPoint p₀) ≤ R / 4 → κ q = 1 := fun q hq =>
    κ.one_of_mem_closedBall hq
  have hF1 : Continuous fun z : FrontParam × Direction =>
      directionPhase z.1 z.2 - straightLength p₀ :=
    contDiff_directionPhase.continuous.sub continuous_const
  obtain ⟨ε₁, hε₁, h1⟩ := exists_level_radius (p₀ := p₀) isCompact_directionBox
    (Metric.isOpen_ball (x := criticalPoint p₀) (ε := R / 4)) hF1 fun q hq h => by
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
    (Metric.isOpen_ball (x := (straightLatitude p₀, (0 : ℝ), (0 : ℝ))) (ε := R / 16)) hF2
    fun q hq h => by
      obtain ⟨e1, e2, e3⟩ := sinePoint_injective hlat hq.1 hq.2.1 hq.2.2 (sub_eq_zero.mp h)
      have e4 : q = (straightLatitude p₀, (0 : ℝ), (0 : ℝ)) := Prod.ext e1 (Prod.ext e2 e3)
      rw [e4]
      exact Metric.mem_ball_self (by linarith)
  have h2' := h2.self_of_nhds
  refine ⟨κ, κ.contDiff, κ.hasCompactSupport, ?_, min ε₁ (min ε₂ (R / 16)),
    lt_min hε₁ (lt_min hε₂ (by linarith)), ?_, ?_⟩
  · rw [κ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R / 2 < R; linarith)).trans hball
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

/-- The integral over the hyperbolic paths agrees with the integral over directions. -/
theorem rapidNear_sheet {ν : ℝ} {p₀ : FrontParam} {m₀ : ℝ × ℝ} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hs : RegularAzimuth ν p₀.2.2.2) {κ : Direction → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκs : tsupport κ ⊆ cutoffRegion ν p₀)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (h0 : tsupport ρ ⊆ Ioi 0)
    (h1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1)
    (hκ1 : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, directionPhase p q ∈ tsupport ρ → κ q = 1)
    {B : DirectionParam × Direction → ℝ} (hB : ContDiff ℝ ∞ B)
    (hB1 : B =ᶠ[𝓝 ((p₀, m₀), criticalPoint p₀)] 1) :
    RapidNear (p₀, m₀) fun z K => hyperbolicSide ν ρ z.1 K -
      Complex.I * ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * directionPiece ν κ B z K := by
  have hπ := Real.pi_gt_three
  obtain ⟨η, hη, hmain⟩ := hyperbolic_to_circular hr hr' hs hρ hc h0 h1
  have hm : 0 < min η 1 := lt_min hη one_pos
  let χ : ContDiffBump (0 : ℝ) := ⟨min η 1 / 4, min η 1 / 2, by linarith, by linarith⟩
  have hχt : tsupport χ = Metric.closedBall 0 (min η 1 / 2) := χ.tsupport_eq
  have hχ2 : ∀ v ∈ tsupport χ, |v| ≤ min η 1 / 2 := fun v hv => by
    rw [hχt, mem_closedBall_zero_iff] at hv
    exact hv
  have hχη : tsupport χ ⊆ Ioo (-η) η := fun v hv =>
    abs_lt.mp ((hχ2 v hv).trans_lt (by linarith [min_le_left η 1]))
  have hχ1 : tsupport χ ⊆ Icc (-1) 1 := fun v hv =>
    abs_le.mp ((hχ2 v hv).trans (by linarith [min_le_right η 1]))
  have a1 := (hmain χ χ.contDiff χ.hasCompactSupport hχη (fun v => χ.neg v)
    χ.eventuallyEq_one).comp (m := (Prod.fst : DirectionParam → FrontParam)) (x₀ := (p₀, m₀))
      continuousAt_fst rfl
  have a2 := rapidNear_comparison (m₀ := m₀) hr hr' hκ hκc hκs hρ χ.contDiff h1
    χ.eventuallyEq_one hB hB1
  have k1 : ContinuousAt (fun p : FrontParam => p.1) p₀ := by fun_prop
  have k2 : ContinuousAt (fun p : FrontParam => p.2.1) p₀ := by fun_prop
  have hreg : ∀ᶠ p in 𝓝 p₀, TimeRegular κ χ ρ p := by
    filter_upwards [hκ1, k1.eventually_const_lt hr, k2.eventually_const_lt hr'] with p hp h2 h3
    refine ⟨hp, fun v hv => lengthSquare_pos h2 h3 (Real.cos_pos_of_mem_Ioo ?_)⟩
    have h4 := hχ1 hv
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have a3 := circularSide_eq (m₀ := m₀) hκ hκc hκs hρ h0 χ.contDiff hχ1 hreg
  refine (a1.add (a2.const_mul (-(Complex.I / (4 * Real.pi ^ 2))))).congr ?_
  filter_upwards [a3] with z hz K _
  rw [← hz K]
  have h9 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
