import HearingTetrahedra.LowContactFormula.SeparateAnalytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Division by a simple zero along a real line

An analytic function of two variables is known on a real line.  Divided by one minus the exponential
of the distance from the line it has a simple pole, whose numerator is the value on the line at the
foot of the perpendicular, and an analytic remainder.
-/

noncomputable section

open Filter Metric
open scoped Topology

namespace HearingTetrahedra.LowContactFormula

/-- An analytic function of two variables, divided in the first variable. -/
theorem exists_first_quotient {f : ℂ × ℂ → ℂ} {c : ℂ × ℂ} (hf : AnalyticAt ℂ f c) :
    ∃ q : ℂ × ℂ → ℂ, AnalyticAt ℂ q c ∧ ∀ᶠ z in 𝓝 c, f z = f (c.1, z.2) + (z.1 - c.1) * q z := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have hsub {z₁ z₂ : ℂ} (h₁ : z₁ ∈ closedBall c.1 (r / 2)) (h₂ : z₂ ∈ closedBall c.2 (r / 2)) :
      AnalyticAt ℂ f (z₁, z₂) := by
    refine h _ ?_
    rw [mem_ball, Prod.dist_eq]
    rw [mem_closedBall] at h₁ h₂
    exact max_lt (by linarith) (by linarith)
  obtain ⟨-, q, hq, he⟩ := analyticAt_of_separate (half_pos hr)
    (fun z hz => (hsub hz.1 hz.2).continuousAt.continuousWithinAt)
    (fun z₂ h₂ z₁ h₁ => ((hsub (ball_subset_closedBall h₁) h₂).differentiableAt.comp z₁
      (differentiableAt_id.prodMk (differentiableAt_const z₂))).differentiableWithinAt)
    (fun z₁ h₁ z₂ h₂ => ((hsub h₁ (ball_subset_closedBall h₂)).differentiableAt.comp z₂
      ((differentiableAt_const z₁).prodMk differentiableAt_id)).differentiableWithinAt)
  refine ⟨q, hq, ?_⟩
  filter_upwards [ball_mem_nhds c (half_pos hr)] with z hz
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz
  exact he z.1 hz.1 z.2 hz.2

/-- The quotient of one minus an exponential by its argument is analytic. -/
theorem exists_exp_quotient (c : ℝ) : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = c ∧
    ∀ x : ℂ, x * ψ x = 1 - Complex.exp (-(c * x)) := by
  let f : ℂ → ℂ := fun x => 1 - Complex.exp (-(c * x))
  have h1 (x : ℂ) : HasDerivAt f (c * Complex.exp (-(c * x))) x := by
    have h2 := (((hasDerivAt_id x).const_mul (c : ℂ)).neg.cexp).const_sub 1
    refine h2.congr_deriv ?_
    change -(Complex.exp (-(c * x)) * -(c * 1)) = _
    ring
  refine ⟨dslope f 0, ?_, ?_, fun x => ?_⟩
  · have h2 : DifferentiableOn ℂ (dslope f 0) Set.univ :=
      (Complex.differentiableOn_dslope univ_mem).mpr fun x _ =>
        (h1 x).differentiableAt.differentiableWithinAt
    exact h2.analyticAt univ_mem
  · rw [dslope_same, (h1 0).deriv, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  · have h2 := sub_smul_dslope f 0 x
    have h3 : f 0 = 0 := by simp [f]
    rwa [sub_zero, h3, sub_zero, smul_eq_mul] at h2

/-- **The pole along a real line.** -/
theorem exists_pole_part {G : ℂ × ℂ → ℂ} {z₀ : ℝ × ℝ} (hG : AnalyticAt ℂ G (z₀.1, z₀.2))
    {c d α : ℝ} (hc : 0 < c) (hd : z₀.1 * Real.cos α + z₀.2 * Real.sin α = d) {N : ℝ → ℝ}
    (hN : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, z.1 * Real.cos α + z.2 * Real.sin α = d →
      G (z.1, z.2) = (N (z.2 * Real.cos α - z.1 * Real.sin α) : ℂ)) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (z₀.1, z₀.2) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 z₀,
      z.1 * Real.cos α + z.2 * Real.sin α < d → G (z.1, z.2) =
        (1 - Real.exp (-(c * (d - (z.1 * Real.cos α + z.2 * Real.sin α)))) : ℝ) *
          (((N (z.2 * Real.cos α - z.1 * Real.sin α) /
            (c * (d - (z.1 * Real.cos α + z.2 * Real.sin α))) : ℝ) : ℂ) + g (z.1, z.2)) := by
  obtain ⟨ψ, hψ, ψ0, hψx⟩ := exists_exp_quotient c
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcs := Real.cos_sq_add_sin_sq α
  set C := Real.cos α
  set S := Real.sin α
  -- distance from the line and place along the line
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => ((d - p.1) * C - p.2 * S, (d - p.1) * S + p.2 * C)
  let Ψ : ℂ × ℂ → ℂ × ℂ := fun z => (d - (z.1 * C + z.2 * S), z.2 * C - z.1 * S)
  have hΦa (p : ℂ × ℂ) : AnalyticAt ℂ Φ p :=
    (((analyticAt_const.sub analyticAt_fst).mul analyticAt_const).sub
      (analyticAt_snd.mul analyticAt_const)).prod
        (((analyticAt_const.sub analyticAt_fst).mul analyticAt_const).add
          (analyticAt_snd.mul analyticAt_const))
  have hΨa (p : ℂ × ℂ) : AnalyticAt ℂ Ψ p :=
    (analyticAt_const.sub ((analyticAt_fst.mul analyticAt_const).add
      (analyticAt_snd.mul analyticAt_const))).prod
        ((analyticAt_snd.mul analyticAt_const).sub (analyticAt_fst.mul analyticAt_const))
  have hcsC : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hΦΨ (z : ℂ × ℂ) : Φ (Ψ z) = z := by
    refine Prod.ext ?_ ?_
    · simp only [Φ, Ψ]
      linear_combination z.1 * hcsC
    · simp only [Φ, Ψ]
      linear_combination z.2 * hcsC
  set t₀ := z₀.2 * C - z₀.1 * S with ht₀
  have hΨ0 : Ψ (z₀.1, z₀.2) = (0, (t₀ : ℂ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Ψ]
      rw [← hd]
      push_cast
      ring
    · simp only [Ψ, ht₀]
      push_cast
      ring
  let F : ℂ × ℂ → ℂ := fun p => G (Φ p) / ψ p.1
  have hF : AnalyticAt ℂ F (0, t₀) := by
    refine AnalyticAt.div ?_ ?_ ?_
    · refine AnalyticAt.fun_comp (g := G) ?_ (hΦa _)
      rw [← hΨ0, hΦΨ]
      exact hG
    · exact AnalyticAt.fun_comp (g := ψ) hψ analyticAt_fst
    · change ψ 0 ≠ 0
      rwa [ψ0]
  obtain ⟨q, hq, he⟩ := exists_first_quotient hF
  refine ⟨fun z => q (Ψ z), AnalyticAt.fun_comp (g := q) (by rwa [hΨ0]) (hΨa _), ?_⟩
  -- the points on the line and in the new coordinates
  have hreal : Continuous fun z : ℝ × ℝ => ((z.1 : ℂ), (z.2 : ℂ)) := by fun_prop
  have hT1 : Tendsto (fun z : ℝ × ℝ => Ψ ((z.1 : ℂ), (z.2 : ℂ))) (𝓝 z₀) (𝓝 (0, (t₀ : ℂ))) := by
    rw [← hΨ0]
    exact ((hΨa _).continuousAt.comp (f := fun z : ℝ × ℝ => ((z.1 : ℂ), (z.2 : ℂ)))
      hreal.continuousAt).tendsto
  let foot : ℝ × ℝ → ℝ × ℝ := fun z => (d * C - (z.2 * C - z.1 * S) * S,
    d * S + (z.2 * C - z.1 * S) * C)
  have hfoot : Tendsto foot (𝓝 z₀) (𝓝 z₀) := by
    have h1 : Continuous foot := by fun_prop
    have h2 : foot z₀ = z₀ := by
      refine Prod.ext ?_ ?_
      · simp only [foot]
        rw [← hd]
        linear_combination z₀.1 * hcs
      · simp only [foot]
        rw [← hd]
        linear_combination z₀.2 * hcs
    have h3 := h1.tendsto z₀
    rwa [h2] at h3
  filter_upwards [hT1.eventually he, hfoot.eventually hN] with z h1 h2 hlt
  set δ := d - (z.1 * C + z.2 * S) with hδ
  set t := z.2 * C - z.1 * S with ht
  have hδ0 : 0 < δ := sub_pos.mpr hlt
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
  have hΨz : Ψ ((z.1 : ℂ), (z.2 : ℂ)) = ((δ : ℂ), (t : ℂ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Ψ, hδ]
      push_cast
      ring
    · simp only [Ψ, ht]
      push_cast
      ring
  have h3 : G ((foot z).1, (foot z).2) = (N t : ℂ) := by
    have h4 := h2 (by
      simp only [foot]
      linear_combination d * hcs)
    have h5 : (foot z).2 * C - (foot z).1 * S = t := by
      simp only [foot, ht]
      linear_combination (z.2 * C - z.1 * S) * hcs
    rwa [h5] at h4
  have h4 : F (0, (t : ℂ)) = (N t : ℂ) / c := by
    have h5 : Φ (0, (t : ℂ)) = (((foot z).1 : ℂ), ((foot z).2 : ℂ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Φ, foot, ht]
        push_cast
        ring
      · simp only [Φ, foot, ht]
        push_cast
        ring
    simp only [F]
    rw [h5, h3, ψ0]
  have h5 : G (z.1, z.2) = ψ δ * F ((δ : ℂ), (t : ℂ)) := by
    have h6 : ψ δ ≠ 0 := by
      intro h7
      have h8 := hψx δ
      rw [h7, mul_zero] at h8
      have h9 : (Real.exp (-(c * δ)) : ℂ) = 1 := by
        push_cast
        exact (sub_eq_zero.mp h8.symm).symm
      have h10 : Real.exp (-(c * δ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
        (mul_pos hc hδ0))
      exact h10.ne (by exact_mod_cast h9)
    simp only [F]
    rw [← hΨz, hΦΨ]
    field_simp
  rw [hΨz] at h1
  have h6 : F ((δ : ℂ), (t : ℂ)) = F (0, (t : ℂ)) + ((δ : ℂ) - 0) * q ((δ : ℂ), (t : ℂ)) := h1
  have h7 : ((1 - Real.exp (-(c * δ)) : ℝ) : ℂ) = δ * ψ δ := by
    rw [hψx]
    push_cast
    rfl
  change G (z.1, z.2) = _ * (_ + q (Ψ ((z.1 : ℂ), (z.2 : ℂ))))
  rw [hΨz, h5, h6, h4, h7, sub_zero]
  push_cast
  field_simp

end HearingTetrahedra.LowContactFormula
