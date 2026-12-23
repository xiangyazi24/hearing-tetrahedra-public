import HearingTetrahedra.HeatPairs.GermDataKernel
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The one-sided kernel and the profile of an insertion

The angular density at positive drift contains the kernel at one side of its pole only.  Multiplied
by the drift it is analytic, and it is the sum of an even function and the drift times the even
profile of the insertion.
-/

noncomputable section

open Filter Real
open scoped Topology

namespace HearingTetrahedra.InsertionGerm

open HeatPairs

/-- The divided difference of an analytic function is analytic. -/
theorem analyticAt_dslope {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dslope f x) x := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

/-- **The kernel times the distance from its pole is analytic.** -/
theorem exists_kernel_regular {t : InsertionTerm} (ht : t.Centered) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ∀ᶠ w in 𝓝[≠] (0 : ℝ),
      φ w = w * wedgeKernel t.opening (t.offset - t.slope * w) := by
  let d : ℝ → ℝ := fun w => wedgeDenominator t.opening (t.offset - t.slope * w)
  have hd : AnalyticAt ℝ d 0 := by
    have h1 : AnalyticAt ℝ (fun w : ℝ => t.offset - t.slope * w) 0 := by fun_prop
    exact (wedgeDenominator_analyticAt t.opening _).comp h1
  have hd0 : d 0 = 0 := by
    simp only [d, mul_zero, sub_zero]
    rw [ht.offset_eq]
    exact wedgeDenominator_offset ht.opening_gt
  have hs := (sin_opening_neg ht.opening_gt ht.opening_lt).ne
  have hν : 0 < t.opening := by linarith [ht.opening_gt]
  have hderiv : dslope d 0 0 ≠ 0 := by
    have h1 : HasDerivAt (fun w : ℝ => t.offset - t.slope * w) (-(t.slope * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul t.slope).const_sub t.offset
    have h2 := (wedgeDenominator_hasDerivAt t.opening (t.offset - t.slope * 0)).comp 0 h1
    rw [dslope_same]
    change deriv (wedgeDenominator t.opening ∘ fun w : ℝ => t.offset - t.slope * w) 0 ≠ 0
    rw [h2.deriv, mul_zero, sub_zero, ht.offset_eq, offset_argument ht.opening_gt,
      sin_two_pi_sub, neg_neg, mul_one]
    have h3 := ht.slope_pos.ne'
    have h4 : 1 + (-cot (π / t.opening)) ^ 2 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero hs (mul_ne_zero (mul_ne_zero two_ne_zero hν.ne')
      (one_div_ne_zero h4))) (neg_ne_zero.mpr h3)
  have hmul (w : ℝ) : d w = w * dslope d 0 w := by
    have h1 := sub_smul_dslope d 0 w
    rw [hd0, sub_zero, sub_zero, smul_eq_mul] at h1
    exact h1.symm
  refine ⟨fun w => t.opening * sin (π * t.opening) / dslope d 0 w,
    analyticAt_const.div (analyticAt_dslope hd) hderiv, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((analyticAt_dslope hd).continuousAt.eventually_ne hderiv),
    self_mem_nhdsWithin] with w hw h0
  change _ = w * (t.opening * sin (π * t.opening) / d w)
  rw [hmul]
  have h1 : w ≠ 0 := h0
  field_simp

/-- **The one-sided density as an even function plus the drift times the profile.** -/
theorem exists_profile_split {t : InsertionTerm} (ht : t.Centered) {R : ℝ} (hR : 0 < R) :
    ∃ E h : ℝ → ℝ, AnalyticAt ℝ E 0 ∧ (∀ l, E (-l) = E l) ∧ AnalyticAt ℝ h 0 ∧
      h =ᶠ[𝓝[≠] 0] t.profile ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℝ, 0 < l → l ≤ ε →
        l * (t.scale * (t.value - wedgeKernel t.opening (t.offset - t.slope * (l / R)))) =
          E l + l * h (l / R) := by
  obtain ⟨φ, hφ, h1⟩ := exists_kernel_regular ht
  have hneg : AnalyticAt ℝ (fun w => φ (-w)) 0 := by
    have h2 : AnalyticAt ℝ (fun w : ℝ => -w) 0 := by fun_prop
    refine AnalyticAt.comp (g := φ) (f := fun w : ℝ => -w) ?_ h2
    rwa [neg_zero]
  let ψ : ℝ → ℝ := fun w => φ w - φ (-w)
  have hψ : AnalyticAt ℝ ψ 0 := hφ.sub hneg
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψw (w : ℝ) : w * dslope ψ 0 w = ψ w := by
    have h2 := sub_smul_dslope ψ 0 w
    rwa [hψ0, sub_zero, sub_zero, smul_eq_mul] at h2
  have h1' : ∀ᶠ w in 𝓝[≠] (0 : ℝ),
      φ (-w) = -w * wedgeKernel t.opening (t.offset - t.slope * -w) := by
    have h2 : Tendsto (fun w : ℝ => -w) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h3 : ContinuousAt (fun w : ℝ => -w) 0 := by fun_prop
        simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact neg_ne_zero.mpr hw
    exact h2.eventually h1
  let h : ℝ → ℝ := fun w => t.scale * (t.value - dslope ψ 0 w / 2)
  let E : ℝ → ℝ := fun l => -(t.scale * R / 2) * (φ (l / R) + φ (-(l / R)))
  have hdiv : AnalyticAt ℝ (fun l : ℝ => l / R) 0 := by fun_prop
  refine ⟨E, h, ?_, fun l => ?_, ?_, ?_, ?_⟩
  · refine analyticAt_const.mul (AnalyticAt.add ?_ ?_)
    · refine AnalyticAt.comp (g := φ) (f := fun l : ℝ => l / R) ?_ hdiv
      rwa [zero_div]
    · refine AnalyticAt.comp (g := fun w => φ (-w)) (f := fun l : ℝ => l / R) ?_ hdiv
      rwa [zero_div]
  · simp only [E, neg_div, neg_neg]
    rw [add_comm]
  · exact analyticAt_const.mul (analyticAt_const.sub ((analyticAt_dslope hψ).div_const))
  · filter_upwards [h1, h1', self_mem_nhdsWithin] with w hw hw' h0
    have h0' : w ≠ 0 := h0
    have h2 : dslope ψ 0 w = wedgeKernel t.opening (t.offset - t.slope * w) +
        wedgeKernel t.opening (t.offset + t.slope * w) := by
      apply mul_left_cancel₀ h0'
      rw [hψw]
      simp only [ψ, hw, hw', mul_neg, sub_neg_eq_add]
      ring
    simp only [h, InsertionTerm.profile, h2]
    ring
  · obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h1)
    refine ⟨δ * R / 2, by positivity, fun l hl hle => ?_⟩
    have hw : 0 < l / R := by positivity
    have h3 := h2 (y := l / R) (by
      rw [Real.dist_0_eq_abs, abs_of_pos hw, div_lt_iff₀ hR]
      linarith [mul_pos hδ hR]) hw.ne'
    have h4 := hψw (l / R)
    have h5 : l = R * (l / R) := by field_simp
    set w := l / R
    have h6 : ψ w = φ w - φ (-w) := rfl
    rw [h6] at h4
    change l * (t.scale * (t.value - wedgeKernel t.opening (t.offset - t.slope * w))) =
      -(t.scale * R / 2) * (φ w + φ (-w)) + l * (t.scale * (t.value - dslope ψ 0 w / 2))
    linear_combination (t.scale * (dslope ψ 0 w / 2 -
      wedgeKernel t.opening (t.offset - t.slope * w))) * h5 + (t.scale * R) * h3 +
        (t.scale * R / 2) * h4

end HearingTetrahedra.InsertionGerm
