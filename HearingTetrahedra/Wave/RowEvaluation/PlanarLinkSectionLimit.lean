import HearingTetrahedra.Wave.RowEvaluation.EdgeWave
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkChart
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkLimit

/-!
# The integral over the closed directions of a ray in a face

In the frame with vanishing third constant the chart is explicit: the closed direction is
`(a√(1 - u²), -u, u)` with `a² = 1 - Q²`, both radial cosines are `Q√(1 - u²)` and the chart
density is `Q/2`. With the front density of the odd modes, the integral over the closed
directions is the circle integral of the row, which is twice the read of one direction of the
ray.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The product of the chart density, the front density and the cosine on the closed directions. -/
theorem planar_closed_amplitude (K : Key) {a L u : ℝ} (ha2 : a ^ 2 = 1 - K.Q ^ 2)
    (hu : u ^ 2 < 1) {b : Dir → ℝ} (hb : b (mirrorClosed a K.Q 0 K.Q u) = 1) :
    ((L * Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) *
      ((((K.Q * Real.sqrt (1 - u ^ 2) - a * 0 * u / K.Q) ^ 2 /
          (2 * K.Q * (1 - u ^ 2)) : ℝ) : ℂ) *
        edgeDensity K.nu 0 b (mirrorClosed a K.Q 0 K.Q u)) *
      ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) =
    Complex.I * ((L / (2 * K.Q) : ℝ) : ℂ) *
      ((centeredSineDensity K (1 / K.Q) (K.wedge 0) u : ℝ) : ℂ) := by
  have hQ := K.Qpos
  have hdens := frontDensity_planarClosed K ha2 hu
  set s := Real.sqrt (1 - u ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 1 - u ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  have hd : mirrorClosed a K.Q 0 K.Q u = ![a * s, -u, u] := by
    unfold mirrorClosed
    rw [← hs]
    funext i
    fin_cases i <;> simp [neg_div, mul_div_cancel_left₀ _ hQ.ne']
  have hrad (g : ℝ) (hg : g ^ 2 = u ^ 2) : radialCosine (a * s) g = K.Q * s := by
    rw [radialCosine, show 1 - (a * s) ^ 2 - g ^ 2 = (K.Q * s) ^ 2 by
      rw [mul_pow, mul_pow, hg, ha2, hs2]
      ring, Real.sqrt_sq (mul_pos hQ hs0).le]
  have hJ : (K.Q * s - a * 0 * u / K.Q) ^ 2 / (2 * K.Q * (1 - u ^ 2)) = K.Q / 2 := by
    rw [← hs2, mul_zero, zero_mul, zero_div, sub_zero]
    field_simp
  rw [hd] at hb hdens ⊢
  rw [hJ, edgeDensity]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hb, one_mul, hdens, hrad (-u) (neg_sq u), hrad u rfl]
  have hQc : (K.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  push_cast
  field_simp

/-- **The limit of the section of the odd modes of a ray in a face** is the circle integral of
the row. -/
theorem exists_planar_section_limit {row : Row} (hp : PlanarRow row) {L : ℝ} (hL : 0 < L)
    {a : ℝ} (ha2 : a ^ 2 = 1 - row.key.Q ^ 2) {b : Dir → ℝ}
    (hb : ∀ᶠ d in 𝓝 (![a, 0, 0] : Dir), b d = 1)
    {χs : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ} {Ψ : Plane × ℝ → ℝ} {c : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hchart : ∀ u : ℝ, |u| < ε →
      χs (0, u) = mirrorClosed a row.key.Q 0 row.key.Q u ∧
      Ψ (0, u) = L * Real.sqrt (1 - u ^ 2) ∧
      J (0, u) = (((row.key.Q * Real.sqrt (1 - u ^ 2) -
        a * 0 * u / row.key.Q) ^ 2 /
          (2 * row.key.Q * (1 - u ^ 2)) : ℝ) : ℂ) ∧
      c u = Real.sqrt (1 - u ^ 2)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → tsupport β ⊆ Metric.ball 0 δ₀ →
      β =ᶠ[𝓝 0] 1 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ρ =ᶠ[𝓝 L] 1 → ∀ γ : ℝ → ℂ,
        (∀ T, γ T = ((T * ρ T : ℝ) : ℂ)) → ∀ χ : ℝ → ℝ, CircleCutoff χ δ₀ →
          RapidDecay fun k => 1 / (2 * (Real.pi : ℂ)) * (∫ u : ℝ, wave k (Ψ (0, u)) *
            (γ (Ψ (0, u)) * (β u * (J (0, u) * edgeDensity row.key.nu 0 b (χs (0, u))) *
              (c u : ℂ)))) - rowCircle χ L row k := by
  obtain ⟨δ, hδ, hδ1, hread⟩ := exists_planarRunning_read hp hL
  -- the cutoff of the directions is one near the centre
  have hcont : ContinuousAt (fun u : ℝ => mirrorClosed a row.key.Q 0 row.key.Q u) 0 := by
    unfold mirrorClosed
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have h0 : mirrorClosed a row.key.Q 0 row.key.Q 0 = ![a, 0, 0] := by
    unfold mirrorClosed
    funext i
    fin_cases i <;> simp
  have hbu : ∀ᶠ u in 𝓝 (0 : ℝ), b (mirrorClosed a row.key.Q 0 row.key.Q u) = 1 := by
    have h := hcont.tendsto
    rw [h0] at h
    exact h.eventually hb
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.mp hbu
  refine ⟨min δ (min ε δ₁), lt_min hδ (lt_min hε hδ₁),
    fun β hβ hβs hβ1 ρ hρ hρ1 γ hγ χ hχ => ?_⟩
  -- the law of the total delay is taken into the cutoff
  let g : ℝ → ℂ := fun u => ((ρ (L * Real.sqrt (1 - u ^ 2)) : ℝ) : ℂ)
  have hβδ : tsupport β ⊆ Metric.ball 0 (min δ (min ε δ₁)) := hβs
  have h1sub : tsupport β ⊆ Metric.ball (0 : ℝ) 1 :=
    hβδ.trans (Metric.ball_subset_ball ((min_le_left _ _).trans hδ1))
  have hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : ℝ) 1) := by
    intro u hu
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hu
    have h1 : 0 < 1 - u ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one u).mpr hu
      linarith
    have h2 : ContDiffAt ℝ ∞ (fun u : ℝ => Real.sqrt (1 - u ^ 2)) u :=
      ContDiffAt.sqrt (by fun_prop) h1.ne'
    have h3 : ContDiffAt ℝ ∞ (fun u : ℝ => ρ (L * Real.sqrt (1 - u ^ 2))) u :=
      hρ.contDiffAt.comp u (contDiffAt_const.mul h2)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u h3).contDiffWithinAt
  have hβ' : ContDiff ℝ ∞ fun u => β u * g u :=
    contDiff_mul_of_support Metric.isOpen_ball hβ h1sub hg
  have hβ's : tsupport (fun u => β u * g u) ⊆ Metric.ball 0 δ :=
    (tsupport_mul_subset_left (f := β) (g := g)).trans
      (hβδ.trans (Metric.ball_subset_ball (min_le_left _ _)))
  have hβ'1 : (fun u => β u * g u) =ᶠ[𝓝 0] 1 := by
    have h : Tendsto (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) (𝓝 0) (𝓝 L) := by
      have hc : Continuous fun u : ℝ => L * Real.sqrt (1 - u ^ 2) := by fun_prop
      simpa using hc.tendsto 0
    filter_upwards [hβ1, h.eventually hρ1] with u h1 h2
    simp only [g, Pi.one_apply] at h1 h2 ⊢
    rw [h1, h2]
    simp
  have hχ' : CircleCutoff χ δ :=
    ⟨hχ.smooth, hχ.support.trans
      (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)), hχ.near_one⟩
  have h := rapidDecay_const_mul 2 (hread χ hχ' _ hβ' hβ's hβ'1)
  refine (congrArg RapidDecay (funext fun k => ?_)).mp h
  have hint : (∫ u : ℝ, wave k (Ψ (0, u)) *
      (γ (Ψ (0, u)) * (β u * (J (0, u) * edgeDensity row.key.nu 0 b (χs (0, u))) *
        (c u : ℂ)))) =
      Complex.I * ((L / (2 * row.key.Q) : ℝ) : ℂ) *
        ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
          (β u * g u * ((centeredSineDensity row.key (1 / row.key.Q) (row.key.wedge 0) u : ℝ) :
            ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : β u = 0
    · simp only [hu, zero_mul, mul_zero]
    have hm := hβδ (subset_tsupport β hu)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hm
    have huε : |u| < ε := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hu1 : u ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one u).mpr
      (hm.trans_le ((min_le_left _ _).trans hδ1))
    have hbu1 : b (mirrorClosed a row.key.Q 0 row.key.Q u) = 1 := by
      refine hb1 ?_
      rw [Real.dist_eq, sub_zero]
      exact hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨h1, h2, h3, h4⟩ := hchart u huε
    have key := planar_closed_amplitude row.key (L := L) ha2 hu1 (b := b) hbu1
    beta_reduce
    rw [h1, h2, h3, h4, hγ]
    simp only [g]
    set w := wave k (L * Real.sqrt (1 - u ^ 2))
    set r := ρ (L * Real.sqrt (1 - u ^ 2))
    push_cast at key ⊢
    linear_combination (w * (r : ℂ) * β u) * key
  rw [hint]
  have hQ : (row.key.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr row.key.Qpos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end HearingTetrahedra.Wave.RowEvaluation
