import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFront

/-!
# The limit integral of one directed two-mirror orbit

The constants of the common-edge frame of a row, and the integral over the closed directions
with the density of the front, the longitudinal component and the law of the total delay: it is
half of the circle integral of the row, up to rapid decay.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The integral over the closed directions of a directed two-mirror orbit** is half of the
circle integral of the row, up to rapid decay, for the chart data produced by the section, the
density of the front and every small cutoff. -/
theorem exists_mirror_limit {r : Row} (ho : r.owner = .c3) (hden : r.key.den r.key.c₀ ≠ 0)
    {φ : ℝ} (hφ : |φ| < Real.pi / 2) (hv : r.fixed.value = r.key.wedge (Real.tan φ)) {L : ℝ}
    (hL : 0 < L) {a b c d : ℝ} (hc : MirrorConstants a b c d) (hb : b = r.key.Q * r.key.skew)
    {η : ℝ} (hη : η = 1 ∨ η = -1) (h0 : a * c / b = η * r.key.c₀) (h1 : (1 - c ^ 2) / b = r.key.c₁) {o₀ : Point}
    {ν : Dir → Point} {bc : Dir → ℝ} (hbc : ContDiff ℝ ∞ bc) (hbc1 : bc =ᶠ[𝓝 ![a, 0, 0]] 1)
    {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ} {Ψ : Plane × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcl : ∀ u : ℝ, |u| < ε →
      χ (0, u) = mirrorClosed a b c d u ∧ Ψ (0, u) = L * Real.sqrt (1 - u ^ 2) ∧
      J (0, u) = (((d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 /
        (2 * b * (1 - u ^ 2)) : ℝ) : ℂ) ∧
      ⟪ν (mirrorClosed a b c d u), o₀⟫ = Real.sqrt (1 - u ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → tsupport β ⊆ Metric.ball 0 δ →
      β =ᶠ[𝓝 0] 1 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ρ =ᶠ[𝓝 L] 1 → ∀ γ : ℝ → ℂ,
        (∀ t, γ t = ((t * ρ t : ℝ) : ℂ)) → ∀ χc : ℝ → ℝ, CircleCutoff χc δ → RapidDecay fun k =>
          1 / (2 * Real.pi) * (∫ u : ℝ, wave k (Ψ (0, u)) * (γ (Ψ (0, u)) *
            (β u * (J (0, u) * twoDensity r.key.nu (φ + Real.arctan (η * r.key.c₀))
              (φ - Real.arctan (η * r.key.c₀)) bc (χ (0, u))) *
                ((⟪ν (χ (0, u)), o₀⟫ : ℝ) : ℂ)))) - rowCircle χc L r k / 2 := by
  obtain ⟨δ₁, hδ₁, hδ₁1, hread⟩ := exists_mirrorRunning_read ho hden hL
  have hdpos := hc.d_pos.ne'
  have hrpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by
    have h4 : Continuous fun u : ℝ => d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by fun_prop
    exact continuousAt_const.eventually_lt h4.continuousAt (by simpa using hc.d_pos)
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 / 2 := by
    have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp
    (hrpos.and (h1u.and (hc.closed_data.and (hc.frontDensity_row r.key hφ hη h0 h1))))
  refine ⟨min δ₁ (min δ₂ ε), lt_min hδ₁ (lt_min hδ₂ hε), fun β hβ hβs hβ1 ρ hρ hρ1 γ hγ χc
    hχc => ?_⟩
  obtain ⟨s, hs⟩ := exists_smoothCosine
  -- a smooth form of the closed directions
  let ch : ℝ → Dir := fun u => ![a * s (u ^ 2) + c * u, -(b * u) / d, b * u / d]
  have hroot : ContDiff ℝ ∞ fun u : ℝ => s (u ^ 2) := hs.1.comp (contDiff_id.pow 2)
  have hch : ContDiff ℝ ∞ ch := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_const.mul hroot).add (contDiff_const.mul contDiff_id)
    · exact (contDiff_const.mul contDiff_id).neg.div_const d
    · exact (contDiff_const.mul contDiff_id).div_const d
  have hs0 : s 0 = 1 := by
    rw [hs.2 0 (by norm_num)]
    simp
  have habs (u : ℝ) : |η * u| = |u| := by
    rcases hη with rfl | rfl <;> simp
  have hη2 : η * η = 1 := by
    rcases hη with rfl | rfl <;> norm_num
  have hflip : Tendsto (fun u : ℝ => η * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul η).tendsto 0
  let β' : ℝ → ℂ := fun u =>
    β (η * u) * ((bc (ch (η * u)) * ρ (L * s (u ^ 2)) : ℝ) : ℂ)
  have hηs : ContDiff ℝ ∞ fun u : ℝ => η * u := contDiff_const.mul contDiff_id
  have hls : ContDiff ℝ ∞ fun u : ℝ => L * s (u ^ 2) :=
    contDiff_const.mul (hs.1.comp (contDiff_id.pow 2))
  have hβ' : ContDiff ℝ ∞ β' := (hβ.comp hηs).mul
    (Complex.ofRealCLM.contDiff.comp ((hbc.comp (hch.comp hηs)).mul (hρ.comp hls)))
  have hβ'1 : β' =ᶠ[𝓝 0] 1 := by
    have h2 : Tendsto ch (𝓝 0) (𝓝 ![a, 0, 0]) := by
      have h3 := hch.continuous.tendsto 0
      have h4 : ch 0 = ![a, 0, 0] := by simp [ch, hs0]
      rwa [h4] at h3
    have h3 : Tendsto (fun u : ℝ => L * s (u ^ 2)) (𝓝 0) (𝓝 L) := by
      have h4 := hls.continuous.tendsto 0
      simpa [hs0] using h4
    filter_upwards [hflip.eventually hβ1, (h2.comp hflip).eventually hbc1,
      h3.eventually hρ1] with u e1 e2 e3
    simp only [Function.comp_apply] at e2
    simp only [β', e1, e2, e3, Pi.one_apply, mul_one, Complex.ofReal_one]
  have hβ's : tsupport β' ⊆ Metric.ball 0 δ₁ := by
    refine tsupport_mul_subset_left.trans fun u hu => ?_
    have h2 : tsupport (fun u : ℝ => β (η * u)) ⊆ (fun u : ℝ => η * u) ⁻¹' tsupport β :=
      closure_minimal (fun w hw => subset_tsupport β hw)
        ((isClosed_tsupport β).preimage (continuous_const_mul η))
    have h3 := hβs (h2 hu)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, habs] at h3
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact h3.trans_le (min_le_left _ _)
  have hχ1 : CircleCutoff χc δ₁ :=
    { smooth := hχc.smooth
      support := hχc.support.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
        (min_le_left _ _))
      near_one := hχc.near_one }
  refine (congrArg RapidDecay (funext fun k => ?_)).mp (hread χc hχ1 β' hβ' hβ's hβ'1)
  congr 1
  have hrefl (f : ℝ → ℂ) : (∫ u, f u) = ∫ u, f (η * u) := by
    rcases hη with rfl | rfl
    · simp
    · simp only [neg_one_mul]
      exact (integral_neg_eq_self f volume).symm
  conv_lhs => rw [hrefl]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hηu : η * (η * u) = u := by rw [← mul_assoc, hη2, one_mul]
  by_cases hu : β u = 0
  · simp only [β', hηu, hu, zero_mul, mul_zero]
  have huδ : |u| < min δ₁ (min δ₂ ε) := by
    simpa using hβs (subset_tsupport β hu)
  have hu2 : |u| < δ₂ := huδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have huε : |u| < ε := huδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hr0, hu1, ⟨r1, r2, -, -, -, -⟩, hfd⟩ := hball (y := u) (by simpa using hu2)
  obtain ⟨c1, c2, c3, c4⟩ := hcl u huε
  have hss : s (u ^ 2) = Real.sqrt (1 - u ^ 2) := by
    exact hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg u)])
  have hch' : ch u = mirrorClosed a b c d u := by
    simp only [ch, mirrorClosed, hss]
  have rad1 : radialCosine (mirrorClosed a b c d u 0) (mirrorClosed a b c d u 1) =
      d * Real.sqrt (1 - u ^ 2) - a * c * u / d := r1
  have rad2 : radialCosine (mirrorClosed a b c d u 0) (mirrorClosed a b c d u 2) =
      d * Real.sqrt (1 - u ^ 2) - a * c * u / d := r2
  have hw0 : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hηsq : (η * u) ^ 2 = u ^ 2 := by rw [mul_pow, sq η, hη2, one_mul]
  simp only [β', hηu, hηsq, hch', c1, c2, c3, c4, hγ, twoDensity, rad1, rad2, hfd, hss, hv]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hQ : (r.key.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.key.Qpos.ne'
  have hσ : (r.key.skew : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.key.skewPos.ne'
  have hrC : ((d * Real.sqrt (1 - u ^ 2) - a * c * u / d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hr0.ne'
  have hwC : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  generalize Real.sqrt (1 - u ^ 2) = w at hsq hrC hwC ⊢
  rw [← hsq, hb]
  generalize d * w - a * c * u / d = R at hrC ⊢
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.RowEvaluation
