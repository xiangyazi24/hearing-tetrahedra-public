import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkLimit

/-!
# The even part of the running term at an optical centre

If the centre of the running wedge term is optical, then the term has a simple pole at the
closed central ray, and only its even part enters. The integral of the even part with any small
cutoff is half of the circle integral of the row, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- At an optical centre the denominator of the running term vanishes only at the centre. -/
theorem exists_mirror_den (K : Key) (h : K.den K.c₀ = 0) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : ℝ, u ≠ 0 → |u| < δ → K.den (K.c₀ - K.c₁ * circleTangent u) ≠ 0 := by
  have hs : Real.sin (2 * K.nu * Real.arctan K.c₀) ≠ 0 := by
    intro hs
    have hc : Real.cos (2 * K.nu * Real.arctan K.c₀) = Real.cos (Real.pi * K.nu) :=
      sub_eq_zero.mp h
    have h0 : Real.sin (Real.pi * K.nu) = 0 := by
      have h1 := Real.sin_sq_add_cos_sq (2 * K.nu * Real.arctan K.c₀)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * K.nu)
      rw [hs, hc] at h1
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    exact K.active n (mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))).symm
  have hroot : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 0 0 := by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1
    simpa using h1.sqrt (by norm_num)
  have ht : HasDerivAt circleTangent 1 0 := by
    have h1 : HasDerivAt circleTangent _ 0 := (hasDerivAt_id (0 : ℝ)).div hroot (by norm_num)
    simpa using h1
  have ht0 : circleTangent 0 = 0 := by simp [circleTangent]
  have h1 : HasDerivAt (fun u : ℝ => K.c₀ - K.c₁ * circleTangent u) (-K.c₁) 0 := by
    simpa using (ht.const_mul K.c₁).const_sub K.c₀
  have h2 := (((h1.arctan).const_mul (2 * K.nu)).cos).sub_const (Real.cos (Real.pi * K.nu))
  have hn : K.nu ≠ 0 := (div_pos Real.pi_pos K.anglePos).ne'
  have hc : K.c₁ ≠ 0 := (div_pos K.skewPos K.Qpos).ne'
  have hd : (1 + K.c₀ ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 := h2.eventually_ne (c := 0) (by
    rw [ht0, mul_zero, sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hs) (mul_ne_zero (mul_ne_zero two_ne_zero hn)
      (mul_ne_zero (div_ne_zero one_ne_zero hd) (neg_ne_zero.mpr hc))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h3)
  exact ⟨min 1 δ, lt_min one_pos hδ, min_le_left _ _, fun u hu hu' =>
    hball (by simpa using hu'.trans_le (min_le_right _ _)) hu⟩

/-- The even part of the running term minus the frozen value. -/
def mirrorEven (r : Row) (u : ℝ) : ℂ :=
  ((waveVaryingFn r.key (circleTangent u ^ 2) - r.fixed.value : ℝ) : ℂ)

/-- The even part is the average of the two running terms. -/
theorem mirrorEven_eq (r : Row) (u : ℝ) : mirrorEven r u =
    (((mirrorRunning r.key r.fixed.value u : ℝ) : ℂ) +
      ((mirrorRunning r.key r.fixed.value (-u) : ℝ) : ℂ)) / 2 := by
  have h := mirrorRunning_even r.key r.fixed.value u
  rw [← Complex.ofReal_add, h, mirrorEven]
  push_cast
  ring

/-- The even part is smooth away from the centre. -/
theorem contDiffOn_mirrorEven (r : Row) {δ : ℝ} (hδ : δ ≤ 1)
    (h : ∀ u : ℝ, u ≠ 0 → |u| < δ → r.key.den (r.key.c₀ - r.key.c₁ * circleTangent u) ≠ 0) :
    ContDiffOn ℝ ∞ (mirrorEven r) (Metric.ball 0 δ \ {0}) := by
  let O : Set ℝ := Metric.ball 0 δ \ {0}
  have hO : ∀ u ∈ O, u ≠ 0 ∧ |u| < δ := fun u hu => ⟨hu.2, by simpa using hu.1⟩
  have hR : ContDiffOn ℝ ∞ (fun u => ((mirrorRunning r.key r.fixed.value u : ℝ) : ℂ)) O := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn fun u hu => ?_
    obtain ⟨hu0, hu1⟩ := hO u hu
    have h1 : 0 < 1 - u ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one u).mpr (hu1.trans_le hδ)
      linarith
    have h2 : ContDiffAt ℝ ∞ circleTangent u :=
      contDiffAt_id.div (ContDiffAt.sqrt (by fun_prop) h1.ne') (Real.sqrt_pos.mpr h1).ne'
    have h3 : ContDiffAt ℝ ∞ (fun u => r.key.c₀ - r.key.c₁ * circleTangent u) u :=
      contDiffAt_const.sub (contDiffAt_const.mul h2)
    have h4 : ContDiffAt ℝ ∞ (fun u => r.key.den (r.key.c₀ - r.key.c₁ * circleTangent u)) u := by
      unfold Key.den
      exact ((contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp u h3)).cos).sub
        contDiffAt_const
    exact ((contDiffAt_const.div h4 (h u hu0 hu1)).sub contDiffAt_const).contDiffWithinAt
  have hneg : ∀ u ∈ O, -u ∈ O := fun u hu => ⟨by simpa using hu.1, by simpa using hu.2⟩
  exact ((hR.add (hR.comp contDiff_neg.contDiffOn hneg)).div_const 2).congr
    fun u _ => mirrorEven_eq r u

/-- **The integral of the even part** with a small cutoff is half of the circle integral of the
row, up to rapid decay. -/
theorem exists_mirrorEven_read {r : Row} (ho : r.owner = .c3) (hc : r.key.den r.key.c₀ = 0)
    {L : ℝ} (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ A : ℝ → ℂ, ContDiff ℝ ∞ A →
      tsupport A ⊆ Metric.ball 0 δ → A =ᶠ[𝓝 0] 1 → Integrable (fun u => A u * mirrorEven r u) →
        RapidDecay fun k => Complex.I * L / (4 * Real.pi * (r.key.Q * r.key.skew)) *
          (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (A u * mirrorEven r u)) -
            rowCircle χ L r k / 2 := by
  obtain ⟨δ, hδ, hδ1, hden⟩ := exists_mirror_den r.key hc
  refine ⟨δ, hδ, hδ1, fun χ hχ A hA hAs hA1 hAi => ?_⟩
  obtain ⟨hB, hBs, hB1⟩ := circleCutoff_arcsin hδ1 hχ
  let B : ℝ → ℂ := fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)
  let O : Set ℝ := Metric.ball 0 δ \ {0}
  have hO : IsOpen O := Metric.isOpen_ball.sdiff isClosed_singleton
  let g₀ : ℝ → ℂ := fun u => A u - B u
  have h0 : (0 : ℝ) ∉ tsupport g₀ := notMem_tsupport_iff_eventuallyEq.mpr (by
    filter_upwards [hA1, hB1] with u h1 h2
    change A u - B u = 0
    rw [h1, show B u = 1 from h2, Pi.one_apply, sub_self])
  have hgs : tsupport g₀ ⊆ O := fun u hu => by
    refine ⟨(closure_minimal (fun w hw => ?_) ((isClosed_tsupport A).union (isClosed_tsupport B))
      |>.trans (union_subset hAs hBs)) hu, fun h => h0 (h ▸ hu)⟩
    by_contra h
    rw [mem_union, not_or] at h
    exact hw (by simp only [g₀, image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2, sub_self])
  let g : ℝ → ℂ := fun u => g₀ u * mirrorEven r u
  have hg : ContDiff ℝ ∞ g := contDiff_mul_of_support hO (hA.sub hB) hgs
    (contDiffOn_mirrorEven r hδ1 hden)
  have hgO : tsupport g ⊆ O := tsupport_mul_subset_left.trans hgs
  have hgc : HasCompactSupport g := (isCompact_closedBall (0 : ℝ) δ).of_isClosed_subset
    (isClosed_tsupport _) (hgO.trans (sdiff_subset.trans Metric.ball_subset_closedBall))
  have hpos : ∀ u ∈ O, 0 < 1 - u ^ 2 := fun u hu => by
    have h1 : |u| < δ := by simpa using hu.1
    have := (sq_lt_one_iff_abs_lt_one u).mpr (h1.trans_le hδ1)
    linarith
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) O :=
    contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun u hu => (hpos u hu).ne')
  have h := rapidDecay_nonstationary (volume : Measure ℝ) hO hφ hg hgc hgO 1 (fun u hu => by
    have h3 := hpos u (hgO hu)
    have h4 := (Real.sqrt_pos.mpr h3).ne'
    have h5 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
      simpa using ((hasDerivAt_id u).pow 2).const_sub 1
    have h2 := ((h5.sqrt h3.ne').const_mul L).hasFDerivAt.fderiv
    rw [h2]
    simpa using ⟨hL.ne', (hgO hu).2, h4⟩)
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    (rapidDecay_const_mul (Complex.I * L / (4 * Real.pi * (r.key.Q * r.key.skew))) h)
  have hw : Continuous fun u : ℝ => wave k (L * Real.sqrt (1 - u ^ 2)) :=
    (contDiff_wave k).continuous.comp (by fun_prop)
  have hbdd {F : ℝ → ℂ} (hF : Integrable F) :
      Integrable fun u => wave k (L * Real.sqrt (1 - u ^ 2)) * F u :=
    hF.norm.mono' (hw.aestronglyMeasurable.mul hF.1)
      (ae_of_all _ fun u => by
        change ‖wave k (L * Real.sqrt (1 - u ^ 2)) * F u‖ ≤ ‖F u‖
        rw [norm_mul, RowEvaluation.norm_wave, one_mul])
  have hBi : Integrable fun u => B u * mirrorEven r u := by
    refine (hAi.sub (hg.continuous.integrable_of_hasCompactSupport hgc)).congr
      (ae_of_all _ fun u => ?_)
    simp only [Pi.sub_apply, g, g₀]
    ring
  have hsum : (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * g u) =
      (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (A u * mirrorEven r u)) -
        ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (B u * mirrorEven r u) := by
    rw [← integral_sub (hbdd hAi) (hbdd hBi)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [g, g₀]
    ring
  rw [hsum, rowCircle_twoMirror_sine ho hδ1 hχ]
  change _ = _ - _ * (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (B u * mirrorEven r u)) / 2
  ring

end HearingTetrahedra.Wave.PoleMoment
