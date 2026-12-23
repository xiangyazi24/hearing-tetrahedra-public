import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkSection
import HearingTetrahedra.Wave.RowEvaluation.AltitudeObliqueDirections
import HearingTetrahedra.Wave.RowEvaluation.AltitudeSection
import HearingTetrahedra.Wave.RowEvaluation.PlanarSectionMatching

/-!
# The integral over the closed directions at the apex

With the chart data of the section at the apex, the front density and the sign of the one mirror,
the integral over the closed directions is the circle integral of the apex row, up to rapid decay.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The limit at the apex.** The closed data are those of `exists_sectionData_apex`, the density
is the negative of the wedge density and the sign `-1` is that of the mirror. -/
theorem exists_apex_limit {r : Row} (ho : r.owner = .apex) {a φ : ℝ}
    (haQ : a ^ 2 + r.key.Q ^ 2 = 1) (hφ : |φ| < Real.pi / 2)
    (hv : r.fixed.value = r.key.wedge (Real.tan φ)) {L : ℝ} (hL : 0 < L) {o₀ : Point}
    {ν : Dir → Point} {bc : Dir → ℝ} (hbc : ContDiff ℝ ∞ bc) (hbc1 : bc =ᶠ[𝓝 ![a, 0, 0]] 1)
    {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ} {Ψ : Plane × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcl : ∀ u : ℝ, |u| < ε →
      χ (0, u) = mirrorClosed a r.key.Q 0 r.key.Q u ∧ Ψ (0, u) = L * Real.sqrt (1 - u ^ 2) ∧
      J (0, u) = (((r.key.Q * Real.sqrt (1 - u ^ 2) - a * 0 * u / r.key.Q) ^ 2 /
        (2 * r.key.Q * (1 - u ^ 2)) : ℝ) : ℂ) ∧
      ⟪ν (mirrorClosed a r.key.Q 0 r.key.Q u), o₀⟫ = Real.sqrt (1 - u ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → tsupport β ⊆ Metric.ball 0 δ →
      β =ᶠ[𝓝 0] 1 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ρ =ᶠ[𝓝 L] 1 → ∀ γ : ℝ → ℂ,
        (∀ t, γ t = ((t * ρ t : ℝ) : ℂ)) → ∀ χc : ℝ → ℝ, CircleCutoff χc δ → RapidDecay fun k =>
          -1 * (1 / (2 * Real.pi) * ∫ u : ℝ, wave k (Ψ (0, u)) * (γ (Ψ (0, u)) *
            (β u * (J (0, u) * -twoDensity r.key.nu φ φ bc (χ (0, u))) *
              ((⟪ν (χ (0, u)), o₀⟫ : ℝ) : ℂ)))) - rowCircle χc L r k := by
  have hQ := r.key.Qpos
  obtain ⟨δ₁, hδ₁, hδ₁1, hread⟩ :=
    exists_matchedAngular_read r.key r.key.Q (1 / r.key.Q) r.fixed.value 1 hL
  obtain ⟨s, hs⟩ := exists_smoothCosine
  -- a smooth form of the closed directions
  let ch : ℝ → Dir := fun u => ![a * s (u ^ 2), -u, u]
  have hroot : ContDiff ℝ ∞ fun u : ℝ => s (u ^ 2) := hs.1.comp (contDiff_id.pow 2)
  have hch : ContDiff ℝ ∞ ch := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const.mul hroot
    · exact contDiff_id.neg
    · exact contDiff_id
  have hs0 : s 0 = 1 := by
    rw [hs.2 0 (by norm_num)]
    simp
  have h1u : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 / 2 := by
    have h : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp h1u
  refine ⟨min δ₁ (min δ₂ ε), lt_min hδ₁ (lt_min hδ₂ hε), fun β hβ hβs hβ1 ρ hρ hρ1 γ hγ χc
    hχc => ?_⟩
  let β' : ℝ → ℂ := fun u => β u * ((bc (ch u) * ρ (L * s (u ^ 2)) : ℝ) : ℂ)
  have hls : ContDiff ℝ ∞ fun u : ℝ => L * s (u ^ 2) := contDiff_const.mul hroot
  have hβ' : ContDiff ℝ ∞ β' := hβ.mul
    (Complex.ofRealCLM.contDiff.comp ((hbc.comp hch).mul (hρ.comp hls)))
  have hβ'1 : β' =ᶠ[𝓝 0] 1 := by
    have h2 : Tendsto ch (𝓝 0) (𝓝 ![a, 0, 0]) := by
      have h3 := hch.continuous.tendsto 0
      have h4 : ch 0 = ![a, 0, 0] := by simp [ch, hs0]
      rwa [h4] at h3
    have h3 : Tendsto (fun u : ℝ => L * s (u ^ 2)) (𝓝 0) (𝓝 L) := by
      have h4 := hls.continuous.tendsto 0
      simpa [hs0] using h4
    filter_upwards [hβ1, h2.eventually hbc1, h3.eventually hρ1] with u e1 e2 e3
    simp only [β', e1, e2, e3, Pi.one_apply, mul_one, Complex.ofReal_one]
  have hβ's : tsupport β' ⊆ Metric.ball 0 δ₁ :=
    tsupport_mul_subset_left.trans (hβs.trans (Metric.ball_subset_ball (min_le_left _ _)))
  have hχ1 : CircleCutoff χc δ₁ :=
    { smooth := hχc.smooth
      support := hχc.support.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
        (min_le_left _ _))
      near_one := hχc.near_one }
  refine (congrArg RapidDecay (funext fun k => ?_)).mp (hread χc hχ1 β' hβ' hβ's hβ'1)
  have hrow : matchedAngularSection r.key r.key.Q (1 / r.key.Q) r.fixed.value 1 L χc k =
      rowCircle χc L r k := by
    rw [← productAltitudeSection_eq_rowCircle ho, productAltitudeSection]
    norm_num
  rw [hrow]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : β u = 0
  · simp only [β', hu, zero_mul, mul_zero]
  have huδ : |u| < min δ₁ (min δ₂ ε) := by
    simpa using hβs (subset_tsupport β hu)
  have hu2 : |u| < δ₂ := huδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have huε : |u| < ε := huδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu12 : u ^ 2 < 1 / 2 := hball (y := u) (by simpa using hu2)
  have hu1 : |u| < 1 := (sq_lt_one_iff_abs_lt_one u).mp (by linarith)
  obtain ⟨c1, c2, c3, c4⟩ := hcl u huε
  have hss : s (u ^ 2) = Real.sqrt (1 - u ^ 2) := by
    exact hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg u)])
  have hmc : mirrorClosed a r.key.Q 0 r.key.Q u = ![a * Real.sqrt (1 - u ^ 2), -u, u] := by
    have h1 : r.key.Q * u / r.key.Q = u := by field_simp
    simp only [mirrorClosed, zero_mul, add_zero, neg_div, h1]
  have hch' : ch u = ![a * Real.sqrt (1 - u ^ 2), -u, u] := by
    simp only [ch, hss]
  have hfd := oblique_frontDensity_circle r.key hQ haQ hu1 hφ
  have rad2 := oblique_radialCosine_circle hQ haQ hu1
  have rad1 : radialCosine (a * Real.sqrt (1 - u ^ 2)) (-u) =
      r.key.Q * Real.sqrt (1 - u ^ 2) := by rw [radialCosine_neg, rad2]
  have hw0 : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  rw [hmc] at c1 c4
  simp only [β', hch', hss, c1, c2, c3, c4, hγ, twoDensity, Matrix.cons_val, rad1, rad2, hfd, ← hv,
    centeredSineDensity]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hQC : (r.key.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hwC : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  generalize Real.sqrt (1 - u ^ 2) = w at hsq hwC ⊢
  rw [← hsq]
  simp only [mul_zero, zero_mul, zero_div, sub_zero]
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.RowEvaluation
