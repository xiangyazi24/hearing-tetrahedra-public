import HearingTetrahedra.Wave.RowEvaluation.ClosedPhase
import HearingTetrahedra.Wave.RowEvaluation.LawMoment

/-!
# The limit integral of a retraced perpendicular

The integral over the closed directions, with the density of the front, the longitudinal
component and the law of the total delay, is the circle integral of the row up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {φ σ c X L : ℝ} {o : OrthonormalBasis (Fin 3) ℝ Point}
  {p₀ : Point}

/-- The longitudinal component of the direction at the base point. -/
theorem inner_pullDir_first (h : RayFrame e φ σ c X o p₀) (hG : IsHalfTurn e φ σ c L G)
    (s : ℝ → ℝ) (d : Dir) :
    ⟪pullDir G (edgeDir e s φ) d, o 0⟫ = s (d 0 ^ 2 + d 1 ^ 2) := by
  have h1 (t : ℝ) : ⟪pullDir G (edgeDir e s φ) d, framePoint o p₀ (0, t)⟫ +
      pullShift G (edgeDir e s φ) (edgeShift e s φ) (p₀, d) =
        s (d 0 ^ 2 + d 1 ^ 2) * (L - (X - t)) + ⟪rayIn s φ d, e p₀⟫ := by
    have h2 := congrFun (dirPhase_pull G (edgeDir e s φ) (edgeShift e s φ)
      (framePoint o p₀ (0, t)) p₀) d
    obtain ⟨h3, h4, h5⟩ := h.coordinates 0 t
    obtain ⟨h6, h7, h8⟩ := hG (framePoint o p₀ (0, t))
    rw [dirPhase_edge, inner_rayOut, h6, h7, h8, h3, h4, h5] at h2
    rw [dirPhase] at h2
    rw [← h2]
    simp
  have h2 : framePoint o p₀ ((0 : Plane), 1) = framePoint o p₀ ((0 : Plane), 0) + o 0 := by
    simp [framePoint]
  have h3 := h1 1
  have h4 := h1 0
  rw [h2, inner_add_right] at h3
  linarith

/-- The density of the front at the closed directions is the density of the row. -/
theorem frontDensity_closed {r : Row} (hφ : |φ| < Real.pi / 2)
    (hv : r.fixed.value = r.key.wedge (Real.tan φ)) (hc : c ^ 2 + r.key.skew ^ 2 = 1) {u : ℝ}
    (hu : |u| < 1) : frontDensity r.key.nu φ φ (sectionChart r.key.skew c (0, u)) =
      circleDensity r u := by
  have h1 := retracedDensity_circle hφ hv hc 0 1 hu
  have h2 : 0 < 1 - u ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one u).mpr hu
    linarith
  have h3 := (Real.sqrt_pos.mpr h2).ne'
  rw [retracedDensity, pathLength_circle hc, sectionChart_zero] at h1
  simp only [Matrix.cons_val, radialCosine_circle hc, one_mul] at h1
  rw [mul_div_assoc, div_self h3, mul_one] at h1
  rw [sectionChart_zero]
  exact h1

/-- The amplitude of the integral over the closed directions. -/
def closedAmplitude (o₀ : Point) (ν : Dir → Point) (σ c : ℝ) (q : Dir → ℂ) (β : ℝ → ℂ)
    (u : ℝ) : ℂ :=
  β u * (((1 / (2 * σ) : ℝ) : ℂ) * q (sectionChart σ c (0, u))) *
    ((⟪ν (sectionChart σ c (0, u)), o₀⟫ : ℝ) : ℂ)

/-- The integral over the closed directions is the circle integral of the row, up to rapid
decay. -/
theorem exists_retraced_limit {r : Row} (hQ : r.key.Q = 1) (hφ : |φ| < Real.pi / 2)
    (hv : r.fixed.value = r.key.wedge (Real.tan φ)) (hc : c ^ 2 + r.key.skew ^ 2 = 1)
    (hL : 0 < L) : ∃ δ : ℝ, 0 < δ ∧ ∀ (e G : Point ≃ᵃⁱ[ℝ] Point) (X : ℝ)
      (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point), RayFrame e φ r.key.skew c X o p₀ →
      IsHalfTurn e φ r.key.skew c L G → ∀ s, SmoothCosine s → ∀ b : Dir → ℝ, ContDiff ℝ ∞ b →
        b =ᶠ[𝓝 0] 1 → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → tsupport β ⊆ Metric.ball 0 δ → β =ᶠ[𝓝 0] 1 →
          ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ρ =ᶠ[𝓝 L] 1 → ∀ γ : ℝ → ℂ,
            (∀ T, γ T = ((T * ρ T : ℝ) : ℂ)) → ∀ χ : ℝ → ℝ, CircleCutoff χ δ → RapidDecay fun k =>
              1 / (2 * Real.pi) * (∫ u : ℝ, wave k (closedLength s r.key.skew c X L (0, u)) *
                (γ (closedLength s r.key.skew c X L (0, u)) * closedAmplitude (o 0)
                  (pullDir G (edgeDir e s φ)) r.key.skew c (edgeDensity r.key.nu φ b) β u)) -
                    rowCircle χ L r k := by
  obtain ⟨δ₀, hδ₀, _, hread⟩ := exists_circle_read hQ hL
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun e G X o p₀ hframe hG s hs b hb hb1 β hβ
    hβs hβ1 ρ hρ hρ1 γ hγ χ hχ => ?_⟩
  let ch : ℝ → Dir := fun u => sectionChart r.key.skew c (0, u)
  have hch : ContDiff ℝ ∞ ch := ((contDiff_sectionChart r.key.skew c).of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id)
  have hch0 : ch 0 = 0 := by
    funext i
    fin_cases i <;> simp [ch, sectionChart]
  let β' : ℝ → ℂ := fun u => β u * ((b (ch u) * ρ (L * s (u ^ 2)) : ℝ) : ℂ)
  have hls : ContDiff ℝ ∞ fun u : ℝ => L * s (u ^ 2) :=
    contDiff_const.mul (hs.1.comp (contDiff_id.pow 2))
  have hβ' : ContDiff ℝ ∞ β' := hβ.mul
    (Complex.ofRealCLM.contDiff.comp ((hb.comp hch).mul (hρ.comp hls)))
  have hs0 : s 0 = 1 := by
    rw [hs.2 0 (by norm_num)]
    simp
  have hβ'1 : β' =ᶠ[𝓝 0] 1 := by
    have h1 : Tendsto ch (𝓝 0) (𝓝 0) := by
      have h2 := hch.continuous.tendsto 0
      rwa [hch0] at h2
    have h2 : Tendsto (fun u : ℝ => L * s (u ^ 2)) (𝓝 0) (𝓝 L) := by
      have h3 := hls.continuous.tendsto 0
      simpa [hs0] using h3
    filter_upwards [hβ1, h1.eventually hb1, h2.eventually hρ1] with u h3 h4 h5
    simp only [β']
    rw [h3, h4, h5]
    simp
  have hβ's : tsupport β' ⊆ Metric.ball 0 δ₀ := tsupport_mul_subset_left.trans
    (hβs.trans (Metric.ball_subset_ball (min_le_left _ _)))
  have h1 := hread χ (hχ.mono (min_le_left _ _)) β' hβ' hβ's hβ'1
  refine (congrArg RapidDecay (funext fun k => congrArg (fun z => z - rowCircle χ L r k) ?_)).mpr h1
  refine ((integral_const_mul _ _).symm.trans ?_).trans (integral_const_mul _ _)
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  beta_reduce
  by_cases hu : β u = 0
  · simp [closedAmplitude, β', hu]
  have hu1 : |u| < 1 / 2 := by
    have h2 := hβs (subset_tsupport β hu)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h2
    exact h2.trans_le (min_le_right _ _)
  have hu2 : u ^ 2 < 1 / 2 := by nlinarith [abs_nonneg u, sq_abs u]
  have hroot : s (u ^ 2) = Real.sqrt (1 - u ^ 2) := hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg u)])
  have hpos := (Real.sqrt_pos.mpr (by linarith : 0 < 1 - u ^ 2)).ne'
  have hlen : closedLength s r.key.skew c X L (0, u) = L * Real.sqrt (1 - u ^ 2) := by
    rw [closedLength_zero s hc, hroot]
  have hdir : ⟪pullDir G (edgeDir e s φ) (ch u), o 0⟫ = Real.sqrt (1 - u ^ 2) := by
    rw [inner_pullDir_first hframe hG, ← hroot]
    congr 1
    simp only [ch, sectionChart_zero, Matrix.cons_val, neg_sq]
    linear_combination u ^ 2 * hc
  have hrc : radialCosine (ch u 0) (ch u 1) = Real.sqrt (1 - u ^ 2) ∧
      radialCosine (ch u 0) (ch u 2) = Real.sqrt (1 - u ^ 2) := by
    simp only [ch, sectionChart_zero, Matrix.cons_val, radialCosine_neg, radialCosine_circle hc,
      and_self]
  have hfd : frontDensity r.key.nu φ φ (ch u) = circleDensity r u :=
    frontDensity_closed hφ hv hc (by linarith)
  change 1 / (2 * (Real.pi : ℂ)) * (wave k _ * (_ * (β u * (_ * edgeDensity r.key.nu φ b (ch u)) *
    ((⟪pullDir G (edgeDir e s φ) (ch u), o 0⟫ : ℝ) : ℂ)))) = _
  rw [hlen, hdir, edgeDensity, hrc.1, hrc.2, hfd, hγ]
  simp only [β', hroot]
  have hσ := r.key.skewPos.ne'
  have hσC : (r.key.skew : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrC : (Real.sqrt (1 - u ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.RowEvaluation
