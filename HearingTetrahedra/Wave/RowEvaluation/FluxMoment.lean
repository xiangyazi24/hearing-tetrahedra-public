import HearingTetrahedra.Wave.RowEvaluation.FreeTransport

/-!
# The first moment of the free half-wave

The free half-wave group moves a plane wave with direction `ν` during the time `s` by the vector
`s ν`. The first moment of its kernel against the plane wave in a direction `p` is therefore
`s ⟪ν, p⟫`, up to every power of the frequency. This is the flux factor at the section where a
periodic ray is cut.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time phase of the free half-wave in the frequency relative to a direction, with a
smooth norm and a scaled time. -/
def momentPhase (n : V → ℝ) (η : ℝ) (z : V × (V × ℝ)) : ℝ := -(η * z.2.2 * n (z.2.1 - z.1))

omit [FiniteDimensional ℝ V] in
/-- The time phase is smooth. -/
theorem contDiff_momentPhase {n : V → ℝ} (hn : ContDiff ℝ ∞ n) (η : ℝ) :
    ContDiff ℝ ∞ (momentPhase n η) := by
  unfold momentPhase
  exact ((contDiff_const.mul (by fun_prop)).mul (hn.comp (by fun_prop))).neg

omit [FiniteDimensional ℝ V] in
private theorem hasFDerivAt_momentPhase {n : V → ℝ} (hn : ContDiff ℝ ∞ n) (η : ℝ) (w : V)
    (u : V × ℝ) : HasFDerivAt (fun w => momentPhase n η (w, u))
      ((η * u.2) • fderiv ℝ n (u.1 - w)) w := by
  have h1 := (hn.differentiable (by simp) (u.1 - w)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : V => u.1 - w) (-ContinuousLinearMap.id ℝ V) w :=
    (hasFDerivAt_id w).const_sub u.1
  have h3 := ((h1.comp w h2).const_mul (η * u.2)).neg
  refine h3.congr_fderiv ?_
  ext e
  simp

/-- A small bound of the times makes the slope of the phase small on a compact set. -/
theorem exists_time_scale {n : V → ℝ} (hn : ContDiff ℝ ∞ n) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : V × (V × ℝ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 2 → ∀ e : V,
      |fderiv ℝ (momentPhase n η) z (e, 0)| ≤ r * ‖e‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) 3).exists_bound_of_continuousOn
    (hn.continuous_fderiv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨r / (2 * (M + 1)), by positivity, fun z h1 h2 e => ?_⟩
  obtain ⟨w, ν, t⟩ := z
  have hν : ‖ν‖ ≤ 2 := (norm_fst_le (ν, t)).trans h2
  have ht : |t| ≤ 2 := (norm_snd_le (ν, t)).trans h2
  have h3 := ((contDiff_momentPhase hn (r / (2 * (M + 1)))).differentiable (by simp)
    (w, (ν, t))).hasFDerivAt.comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w (ν, t))
  have h4 := congrArg (fun T => T e)
    (h3.unique (hasFDerivAt_momentPhase hn (r / (2 * (M + 1))) w (ν, t)))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h4
  rw [h4, smul_apply, smul_eq_mul, abs_mul]
  have h5 : ‖fderiv ℝ n (ν - w)‖ ≤ M := hM _ (by
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by simp only at h1; linarith))
  have h6 : |fderiv ℝ n (ν - w) e| ≤ M * ‖e‖ :=
    ((fderiv ℝ n (ν - w)).le_opNorm e).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
  rw [abs_mul, abs_of_pos (by positivity : 0 < r / (2 * (M + 1)))]
  calc r / (2 * (M + 1)) * |t| * |fderiv ℝ n (ν - w) e|
      ≤ r / (2 * (M + 1)) * 2 * (M * ‖e‖) := by gcongr
    _ = r * ‖e‖ * (M / (M + 1)) := by field_simp
    _ ≤ r * ‖e‖ * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = _ := mul_one _

variable [MeasurableSpace V] [BorelSpace V]

/-- Multiplication by a linear function of the position is a derivative in the frequency. -/
theorem linear_mul_planeWave {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) {b : V → ℂ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (p y : V) {k : ℝ} (hk : 0 < k) :
    ((⟪y, p⟫ : ℝ) : ℂ) * ∫ w, wave k (⟪y, w⟫ + ψ w) * b w =
      -(∫ w, wave k (⟪y, w⟫ + ψ w) * (((fderiv ℝ ψ w p : ℝ) : ℂ) * b w)) +
        Complex.I / k * ∫ w, wave k (⟪y, w⟫ + ψ w) * fderiv ℝ b w p := by
  let f : V → ℂ := fun w => wave k (⟪y, w⟫ + ψ w)
  have hf : ContDiff ℝ ∞ f := (contDiff_wave k).comp ((innerSL ℝ y).contDiff.add hψ)
  have hd (w : V) : fderiv ℝ f w p =
      Complex.I * k * f w * ((⟪y, p⟫ : ℝ) + ((fderiv ℝ ψ w p : ℝ) : ℂ)) := by
    have h1 : HasFDerivAt (fun w : V => ⟪y, w⟫ + ψ w) (innerSL ℝ y + fderiv ℝ ψ w) w :=
      (innerSL ℝ y).hasFDerivAt.add (hψ.differentiable (by simp) w).hasFDerivAt
    have h2 := (hasDerivAt_wave k (⟪y, w⟫ + ψ w)).hasFDerivAt.comp w h1
    have h3 : fderiv ℝ f w = _ := h2.fderiv
    rw [h3]
    simp [f]
    ring
  have hψ' : Continuous fun w => fderiv ℝ ψ w p :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb' : Continuous fun w => fderiv ℝ b w p :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable fun w => f w * (((fderiv ℝ ψ w p : ℝ) : ℂ) * b w) :=
    (hf.continuous.mul ((Complex.continuous_ofReal.comp hψ').mul
      hb.continuous)).integrable_of_hasCompactSupport hbc.mul_left.mul_left
  have i2 : Integrable fun w => f w * b w :=
    (hf.continuous.mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left
  have i3 : Integrable fun w => f w * fderiv ℝ b w p :=
    (hf.continuous.mul hb').integrable_of_hasCompactSupport (hbc.fderiv_apply (𝕜 := ℝ) p).mul_left
  have e1 : (fun w => fderiv ℝ f w p * b w) = fun w => Complex.I * k * (⟪y, p⟫ : ℝ) * (f w * b w) +
      Complex.I * k * (f w * (((fderiv ℝ ψ w p : ℝ) : ℂ) * b w)) := by
    funext w
    rw [hd]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := b)
    (v := p) (by rw [e1]; exact (i2.const_mul _).add (i1.const_mul _)) i3 i2
    (fun w _ => hf.differentiable (by simp) w) (fun w _ => hb.differentiable (by simp) w)
  rw [e1, integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let X := ∫ w, f w * b w
  let Y := ∫ w, f w * (((fderiv ℝ ψ w p : ℝ) : ℂ) * b w)
  let Z := ∫ w, f w * fderiv ℝ b w p
  have h' : Z = -(Complex.I * k * (⟪y, p⟫ : ℝ) * X + Complex.I * k * Y) := h
  change ((⟪y, p⟫ : ℝ) : ℂ) * X = -Y + Complex.I / k * Z
  clear_value X Y Z
  rw [h']
  field_simp
  linear_combination (((⟪y, p⟫ : ℝ) : ℂ) * X + Y) * Complex.I_sq

/-- The first moment. The aperture `C` is one near the origin, the frequency cutoff `b` is one
near zero, and the time is small. -/
theorem exists_moment_bound (p : V) {C : V → ℂ} (hC : ContDiff ℝ ∞ C) (hCc : HasCompactSupport C)
    {R : ℝ} (hR : 0 < R) (hone : ∀ y, ‖y‖ < R → C y = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : V → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 (1 / 4) →
      b =ᶠ[𝓝 0] 1 → ∀ N : ℕ, ∃ D : ℝ, ∀ (ν : V) (s : ℝ), ‖ν‖ = 1 → |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
        ‖(∫ y, C y * (((⟪y, p⟫ : ℝ) : ℂ) * ∫ w, wave k (⟪y, w⟫ + -(s * ‖ν - w‖)) * b w)) +
          ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * (((s * ⟪ν, p⟫ : ℝ) : ℂ) * wave k (-s))‖ ≤
            D / k ^ N := by
  obtain ⟨n, hn, hn1⟩ := exists_smooth_norm (V := V)
  obtain ⟨η, hη, hslope⟩ := exists_time_scale hn (half_pos hR)
  refine ⟨η, hη, fun b hb hbs hb1 N => ?_⟩
  let U := V × ℝ
  let Φ : V × U → ℝ := momentPhase n η
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_momentPhase hn η
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := PeriodicTrace.exists_smooth_selector
    (isCompact_closedBall (0 : U) 1) (Metric.isOpen_ball (x := (0 : U)) (ε := 2)).isClosed_compl (by
      rw [disjoint_compl_right_iff_subset]
      exact Metric.closedBall_subset_ball (by norm_num))
  have hqs : tsupport q ⊆ Metric.ball 0 2 := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (hq4 z h) hz
  have hbc : HasCompactSupport b := (isCompact_closedBall (0 : V) (1 / 4)).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  let slope : V × (V × ℝ) → ℂ := fun z => ((η * z.2.2 * fderiv ℝ n (z.2.1 - z.1) p : ℝ) : ℂ)
  have hslopeC : ContDiff ℝ ∞ slope := Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (by fun_prop)).mul
      (((hn.fderiv_right (m := ∞) (by simp)).comp (by fun_prop :
        ContDiff ℝ ∞ fun z : V × (V × ℝ) => z.2.1 - z.1)).clm_apply contDiff_const))
  let b' : V → ℂ := fun w => fderiv ℝ b w p
  have hb' : ContDiff ℝ ∞ b' := (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hQ : ContDiff ℝ ∞ fun z : V × U => (q z.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hq1.comp contDiff_snd)
  let G₁ : V × U → ℂ := fun z => slope z * b z.1 * (q z.2 : ℂ)
  let G₂ : V × U → ℂ := fun z => b' z.1 * (q z.2 : ℂ)
  have hG₁ : ContDiff ℝ ∞ G₁ := (hslopeC.mul (hb.comp contDiff_fst)).mul hQ
  have hG₂ : ContDiff ℝ ∞ G₂ := (hb'.comp contDiff_fst).mul hQ
  have hclosed : IsClosed (tsupport b ×ˢ tsupport q : Set (V × U)) :=
    (isClosed_tsupport b).prod (isClosed_tsupport q)
  have hs₁ : tsupport G₁ ⊆ tsupport b ×ˢ tsupport q := by
    refine closure_minimal (fun z hz => ?_) hclosed
    exact ⟨subset_tsupport b fun h => hz (by simp [G₁, h]),
      subset_tsupport q fun h => hz (by simp [G₁, h])⟩
  have hs₂ : tsupport G₂ ⊆ tsupport b ×ˢ tsupport q := by
    refine closure_minimal (fun z hz => ?_) hclosed
    refine ⟨?_, subset_tsupport q fun h => hz (by simp [G₂, h])⟩
    by_contra h
    exact hz (by simp [G₂, b', fderiv_of_notMem_tsupport ℝ h])
  have hK : IsCompact (tsupport b ×ˢ tsupport q : Set (V × U)) := hbc.isCompact.prod hq2.isCompact
  have hsl : ∀ z ∈ tsupport b ×ˢ tsupport q, ∀ e : V, |fderiv ℝ Φ z (e, 0)| ≤ R / 2 * ‖e‖ := by
    intro z hz e
    have h1 := mem_ball_zero_iff.mp (hbs hz.1)
    have h2 := mem_ball_zero_iff.mp (hqs hz.2)
    exact hslope z (by linarith) h2.le e
  obtain ⟨D₁, hD₁⟩ := exists_matching_bound hΦ hG₁ (hK.of_isClosed_subset (isClosed_tsupport _) hs₁)
    hC.continuous hCc (half_pos hR).le (half_lt_self hR) (fun z hz => hsl z (hs₁ hz)) hone N
  obtain ⟨D₂, hD₂⟩ := exists_matching_bound hΦ hG₂ (hK.of_isClosed_subset (isClosed_tsupport _) hs₂)
    hC.continuous hCc (half_pos hR).le (half_lt_self hR) (fun z hz => hsl z (hs₂ hz)) hone N
  refine ⟨D₁ + |D₂|, fun ν s hν hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  let u : U := (ν, s / η)
  have hu : η * (s / η) = s := by field_simp
  have hu1 : u ∈ Metric.closedBall (0 : U) 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_mk, hν, Real.norm_eq_abs, abs_div, abs_of_pos hη]
    exact max_le le_rfl ((div_le_one hη).mpr hs)
  have hq : q u = 1 := (hq3 u hu1).self_of_nhds
  let ψ : V → ℝ := fun w => Φ (w, u)
  have hψ : ContDiff ℝ ∞ ψ := hΦ.comp (by fun_prop)
  have hψd (w : V) : fderiv ℝ ψ w p = s * fderiv ℝ n (ν - w) p := by
    have h1 : fderiv ℝ ψ w = _ := (hasFDerivAt_momentPhase hn η w u).fderiv
    rw [h1, smul_apply, smul_eq_mul]
    simp only [u, hu]
  have hnorm (w : V) (hw : w ∈ tsupport b) : ψ w = -(s * ‖ν - w‖) := by
    have h1 := mem_ball_zero_iff.mp (hbs hw)
    have h2 : 1 / 2 < ‖ν - w‖ := by
      have := norm_sub_norm_le ν w
      rw [hν] at this
      linarith
    simp only [ψ, Φ, momentPhase, u, hu, (hn1 _ h2).self_of_nhds]
  have hpoint (y : V) : ((⟪y, p⟫ : ℝ) : ℂ) * ∫ w, wave k (⟪y, w⟫ + -(s * ‖ν - w‖)) * b w =
      -planeSum Φ G₁ k y u + Complex.I / k * planeSum Φ G₂ k y u := by
    have h1 : ∫ w, wave k (⟪y, w⟫ + -(s * ‖ν - w‖)) * b w = ∫ w, wave k (⟪y, w⟫ + ψ w) * b w := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ tsupport b
      · simp only [hnorm w hw]
      · simp [image_eq_zero_of_notMem_tsupport hw]
    rw [h1, linear_mul_planeWave hψ hb hbc p y hk0]
    simp only [planeSum, G₁, G₂, slope, hq, hψd, u, hu, ψ, b', Complex.ofReal_one, mul_one]
  have hcs (G : V × U → ℂ) (hG : ContDiff ℝ ∞ G) (hGs : tsupport G ⊆ tsupport b ×ˢ tsupport q) :
      Integrable fun y => C y * planeSum Φ G k y u :=
    (hC.continuous.mul ((continuous_planeSum hΦ.continuous hG.continuous
      (hK.of_isClosed_subset (isClosed_tsupport _) hGs) k).comp
        (by fun_prop : Continuous fun y : V => (y, u)))).integrable_of_hasCompactSupport
          hCc.mul_right
  have hsum : ∫ y, C y * (((⟪y, p⟫ : ℝ) : ℂ) * ∫ w, wave k (⟪y, w⟫ + -(s * ‖ν - w‖)) * b w) =
      -(∫ y, C y * planeSum Φ G₁ k y u) + Complex.I / k * ∫ y, C y * planeSum Φ G₂ k y u := by
    have h1 : Integrable fun y => -(C y * planeSum Φ G₁ k y u) := (hcs G₁ hG₁ hs₁).neg
    rw [← integral_const_mul, ← integral_neg, ← integral_add h1
      ((hcs G₂ hG₂ hs₂).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hpoint]
    ring
  have hν2 : 1 / 2 < ‖ν‖ := by rw [hν]; norm_num
  have hΦ0 : Φ (0, u) = -s := by
    simp only [Φ, momentPhase, u, hu, sub_zero, (hn1 ν hν2).self_of_nhds, hν, mul_one]
  have hdn : fderiv ℝ n ν p = ⟪ν, p⟫ := by
    rw [((hasFDerivAt_norm_unit hν).congr_of_eventuallyEq (hn1 ν hν2)).fderiv]
    rfl
  have hG₁0 : G₁ (0, u) = ((s * ⟪ν, p⟫ : ℝ) : ℂ) := by
    have h1 : b 0 = 1 := hb1.self_of_nhds
    simp only [G₁, slope, u, hu, sub_zero, hdn, h1, mul_one]
    change _ * (q u : ℂ) = _
    rw [hq, Complex.ofReal_one, mul_one]
  have hG₂0 : G₂ (0, u) = 0 := by
    have h1 : fderiv ℝ b 0 = 0 := by
      rw [hb1.fderiv_eq]
      exact fderiv_const_apply (1 : ℂ)
    simp [G₂, b', h1]
  have e₁ := hD₁ u k hk
  have e₂ := hD₂ u k hk
  rw [hG₁0, hΦ0] at e₁
  rw [hG₂0, mul_zero, mul_zero, sub_zero] at e₂
  rw [hsum]
  have hik : ‖Complex.I / (k : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    exact div_le_one_of_le₀ hk hk0.le
  have hre : -(∫ y, C y * planeSum Φ G₁ k y u) +
      Complex.I / k * (∫ y, C y * planeSum Φ G₂ k y u) +
        ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * (((s * ⟪ν, p⟫ : ℝ) : ℂ) * wave k (-s)) =
      -((∫ y, C y * planeSum Φ G₁ k y u) - ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V *
        (wave k (-s) * ((s * ⟪ν, p⟫ : ℝ) : ℂ))) +
          Complex.I / k * ∫ y, C y * planeSum Φ G₂ k y u := by
    ring
  rw [hre, add_div]
  refine (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le e₁) ?_)
  rw [norm_mul]
  calc _ ≤ 1 * (|D₂| / k ^ N) := by
        refine mul_le_mul hik (e₂.trans ?_) (norm_nonneg _) zero_le_one
        gcongr
        exact le_abs_self _
    _ = _ := one_mul _

end HearingTetrahedra.Wave.RowEvaluation
