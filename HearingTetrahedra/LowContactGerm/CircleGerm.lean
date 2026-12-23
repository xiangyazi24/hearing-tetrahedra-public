import HearingTetrahedra.LowContactGerm.CirclePole
import HearingTetrahedra.LowContactGerm.WallGerm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# From poles on tangent lines to the germ at the first wall

A function on the circles inside the first wall which is locally tame, and
which has simple poles along finitely many tangent lines of the first circle,
has a circle mean of the form required by the wall reader.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter MeasureTheory Metric Set
open scoped Topology Real

/-- The real circle mean of a complex function on circles. -/
def circleMean (F : ℝ → ℝ → ℂ) (w : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (F w θ).re

/-- The circle mean of a locally tame function is analytic. -/
private theorem circleMean_analytic {F : ℝ → ℝ → ℂ} {w₀ : ℝ}
    (h : ∀ θ₀, ∃ T, Tame T w₀ θ₀ ∧ ∀ᶠ p in 𝓝 w₀ ×ˢ 𝓝 θ₀, F p.1 p.2 = T p.1 p.2) :
    AnalyticAt ℝ (circleMean F) w₀ ∧ IntervalIntegrable (F w₀) volume 0 (2 * π) := by
  obtain ⟨A, hA, eA⟩ := good_of_tame (l := 𝓝 w₀) le_rfl Real.two_pi_pos.le fun θ₀ _ => h θ₀
  refine ⟨?_, eA.self_of_nhds.1⟩
  have h1 : AnalyticAt ℝ (fun w : ℝ => (2 * π)⁻¹ * (A w).re) w₀ :=
    analyticAt_const.mul hA.re_ofReal
  refine h1.congr ?_
  filter_upwards [eA] with w hw
  unfold circleMean
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hw.1
  simp only [Complex.reCLM_apply] at h2
  rw [h2, hw.2]

/-- **The germ at the first wall of a circle mean with poles on tangent lines.** -/
theorem hasWallGerm_of_poles {ι : Type*} [Fintype ι] {R : ℝ} {c : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    {F : ℝ → ℝ → ℂ} (hmean : MeanGerm R c (circleMean F))
    (hper : ∀ w θ, F w (θ + 2 * π) = F w θ) (hneg : ∀ w θ, F (-w) θ = F w (θ - π))
    (α : ι → ℝ) (e : ι → ℂ → ℂ) (he : ∀ i, AnalyticAt ℂ (e i) 0)
    (hsep : ∀ i j, i ≠ j → Real.cos (α i - α j) ≠ 1)
    (hpole : ∀ i θ₀, Real.cos (θ₀ - α i) = 1 → ∃ T, Tame T d θ₀ ∧
      ∀ᶠ p in 𝓝[<] d ×ˢ 𝓝 θ₀, F p.1 p.2 =
        e i (p.1 * Real.sin (p.2 - α i)) / (d - p.1 * Real.cos (p.2 - α i)) + T p.1 p.2)
    (hreg : ∀ θ₀, (∀ i, Real.cos (θ₀ - α i) ≠ 1) → ∃ T, Tame T d θ₀ ∧
      ∀ᶠ p in 𝓝[<] d ×ˢ 𝓝 θ₀, F p.1 p.2 = T p.1 p.2)
    (hin : ∀ w₀ ∈ Ioo (-d) d, ∀ θ₀, ∃ T, Tame T w₀ θ₀ ∧
      ∀ᶠ p in 𝓝 w₀ ×ˢ 𝓝 θ₀, F p.1 p.2 = T p.1 p.2)
    {E : ℝ → ℝ} (hE : ∀ᶠ t : ℝ in 𝓝 0, E t = ∑ i, ((e i t).re + (e i (-t)).re) / 2)
    (hE0 : E 0 ≠ 0) : HasWallGerm R c d (circleMean F 0) E := by
  obtain ⟨h, A, hh, hA, eA⟩ := circle_extraction hd α e he hsep hpole hreg
  have hsum : ∀ᶠ t : ℝ in 𝓝 0, ∑ i, (h i ((t ^ 2 : ℝ) : ℂ)).re = E t := by
    have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, h i ((t : ℂ) ^ 2) = (e i t + e i (-t)) / 2 :=
      hcast.eventually (eventually_all.mpr fun i => (hh i).2)
    filter_upwards [h1, hE] with t h2 h3
    rw [h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow, h2 i, Complex.div_ofNat_re, Complex.add_re]
  refine ⟨hd, circleMean F, fun x => ∑ i, (h i (x : ℂ)).re, fun w => (2 * π)⁻¹ * (A w).re, rfl,
    hmean, fun w => ?_, fun w hw => (circleMean_analytic (hin w hw)).1, ?_, ?_, hsum,
    analyticAt_const.mul hA.re_ofReal, ?_⟩
  · unfold circleMean
    simp only [hneg]
    rw [integral_rotate (f := fun θ => (F w θ).re) fun θ => by simp only [hper]]
  · refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact AnalyticAt.re_ofReal (by simpa using (hh i).1)
  · have := hsum.self_of_nhds
    rw [zero_pow two_ne_zero] at this
    change ∑ i, (h i ((0 : ℝ) : ℂ)).re ≠ 0
    rw [this]
    exact hE0
  · filter_upwards [eA, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds (by linarith : -d < d))] with w h1 h2 h3
    have hi := (circleMean_analytic (hin w ⟨h3, h2⟩)).2
    have h4 := Complex.reCLM.intervalIntegral_comp_comm hi
    simp only [Complex.reCLM_apply] at h4
    unfold circleMean
    rw [h4, h1, Complex.add_re, Complex.re_sum, mul_add, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_mul_ofReal]
    push_cast
    field_simp

end HearingTetrahedra.LowContactGerm
