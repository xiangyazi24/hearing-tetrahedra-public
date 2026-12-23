import HearingTetrahedra.Wave.WedgeFrontPole.PoleSum

/-!
# Boundedness of the reflected integrand at a pole

The angular kernel has a simple pole at an isolated optical azimuth, and its mean with the
reflected kernel is bounded. The mean of a product of the kernel with a Lipschitz amplitude and
of its reflection is therefore bounded.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The size of the angular kernel near an isolated optical azimuth. -/
theorem IsolatedOptical.exists_bound {ν s₀ ℓ : ℝ} (hν : 0 < ν) (h : IsolatedOptical ν s₀ ℓ)
    (hsin : Real.sin (Real.pi * ν) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, |q| ≤ ℓ → |angularKernel ν (s₀ + q)| * |q| ≤ C ∧
      |angularKernel ν (s₀ + q) + angularKernel ν (s₀ + -q)| ≤ C := by
  have hπ := Real.pi_pos
  have key {s₀ : ℝ} (h : IsolatedOptical ν s₀ ℓ) {n : ℤ}
      (hn : ν * (s₀ - Real.pi) = n * (2 * Real.pi)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q, |q| ≤ ℓ → |angularKernel ν (s₀ + q)| * |q| ≤ C ∧
        |angularKernel ν (s₀ + q) + angularKernel ν (s₀ + -q)| ≤ C := by
    obtain ⟨c, hc, hgap⟩ := h.exists_gap hsin hn
    have hν2 : 0 < ν / (2 * Real.pi) := by positivity
    have hℓ := h.nonneg
    have e (q : ℝ) (hq0 : q ≠ 0) (hq : |q| ≤ ℓ) : angularKernel ν (s₀ + q) =
        ν / (2 * Real.pi) * (sinSum 1 (ν * q) - sinSum 1 (ν * (s₀ + q + Real.pi))) := by
      have e1 : ν * (s₀ + q - Real.pi) = ν * q + n * (2 * Real.pi) := by linear_combination hn
      have e2 := (sums_congr (a := 1) (x := ν * (s₀ + q - Real.pi)) (y := ν * q)
        (by rw [e1, Real.cos_add_int_mul_two_pi]) (by rw [e1, Real.sin_add_int_mul_two_pi])).2
      rw [← angularKernel_eq_sinSum (h.regular q hq0 hq), e2]
    have far (q : ℝ) (hq : |q| ≤ ℓ) : |sinSum 1 (ν * (s₀ + q + Real.pi))| ≤ 2 / c := by
      simpa using abs_sinSum_le zero_le_one hc (hgap q hq)
    have near (q : ℝ) (hq0 : q ≠ 0) (hq : |q| ≤ ℓ) : |sinSum 1 (ν * q)| * |q| ≤ 5 / ν := by
      have h1 : |ν * q| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos hν]
        exact (mul_le_mul_of_nonneg_left hq hν.le).trans h.lt.le
      have h2 : 0 < 1 - Real.cos (ν * q) := by
        have h3 := Real.cos_le_one_sub_mul_cos_sq h1
        have h4 : 0 < 2 / Real.pi ^ 2 * (ν * q) ^ 2 := by
          have : ν * q ≠ 0 := mul_ne_zero hν.ne' hq0
          positivity
        linarith
      have h3 := (continuousAt_sinSum zero_le_one h2).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      have h4 : |sinSum 1 (ν * q)| * |ν * q| ≤ 5 := by
        refine le_of_tendsto (h3.abs.mul_const |ν * q|) ?_
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), self_mem_nhdsWithin] with a ha ha1
        exact abs_sinSum_mul_le (le_of_lt ha) ha1 h1
      rw [abs_mul, abs_of_pos hν] at h4
      rw [le_div_iff₀ hν]
      linarith
    refine ⟨ν / (2 * Real.pi) * (5 / ν + 2 / c * ℓ + 4 / c) + 2 * |angularKernel ν s₀|,
      by positivity, fun q hq => ?_⟩
    by_cases hq0 : q = 0
    · rw [hq0, neg_zero, add_zero, abs_zero, mul_zero]
      refine ⟨by positivity, ?_⟩
      have h1 := abs_add_le (angularKernel ν s₀) (angularKernel ν s₀)
      have h2 : 0 ≤ ν / (2 * Real.pi) * (5 / ν + 2 / c * ℓ + 4 / c) := by positivity
      linarith
    · have hq' : |(-q)| ≤ ℓ := by rwa [abs_neg]
      have f1 := far q hq
      have f2 := far (-q) hq'
      have f3 := near q hq0 hq
      constructor
      · rw [e q hq0 hq, abs_mul, abs_of_pos hν2]
        have h1 := abs_sub (sinSum 1 (ν * q)) (sinSum 1 (ν * (s₀ + q + Real.pi)))
        have h2 : |sinSum 1 (ν * (s₀ + q + Real.pi))| * |q| ≤ 2 / c * ℓ :=
          mul_le_mul f1 hq (abs_nonneg _) (by positivity)
        have h3 : |sinSum 1 (ν * q) - sinSum 1 (ν * (s₀ + q + Real.pi))| * |q| ≤
            5 / ν + 2 / c * ℓ + 4 / c := by
          have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg q)
          have h5 : 0 ≤ 4 / c := by positivity
          linarith
        have h6 := mul_le_mul_of_nonneg_left h3 hν2.le
        have h7 := abs_nonneg (angularKernel ν s₀)
        linarith
      · have e1 : ν * -q = -(ν * q) := by ring
        rw [e q hq0 hq, e (-q) (neg_ne_zero.mpr hq0) hq', e1, (sums_neg 1 (ν * q)).2, ← mul_add,
          abs_mul, abs_of_pos hν2]
        have h1 : |sinSum 1 (ν * q) - sinSum 1 (ν * (s₀ + q + Real.pi)) +
            (-sinSum 1 (ν * q) - sinSum 1 (ν * (s₀ + -q + Real.pi)))| ≤ 4 / c := by
          have e2 : sinSum 1 (ν * q) - sinSum 1 (ν * (s₀ + q + Real.pi)) +
              (-sinSum 1 (ν * q) - sinSum 1 (ν * (s₀ + -q + Real.pi))) =
                -(sinSum 1 (ν * (s₀ + q + Real.pi)) + sinSum 1 (ν * (s₀ + -q + Real.pi))) := by
            ring
          rw [e2, abs_neg]
          refine (abs_add_le _ _).trans ?_
          have e3 : 4 / c = 2 / c + 2 / c := by ring
          linarith
        have h2 : 4 / c ≤ 5 / ν + 2 / c * ℓ + 4 / c := by
          have : 0 ≤ 5 / ν + 2 / c * ℓ := by positivity
          linarith
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hν2.le
        have h7 := abs_nonneg (angularKernel ν s₀)
        linarith
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h.optical
  · exact key h (n := -k) (by push_cast; linear_combination -hk)
  · obtain ⟨C, hC, h1⟩ := key h.neg (n := -k) (by push_cast; linear_combination -hk)
    refine ⟨C, hC, fun q hq => ?_⟩
    obtain ⟨h2, h3⟩ := h1 (-q) (by rwa [abs_neg])
    have e (q : ℝ) : -s₀ + -q = -(s₀ + q) := by ring
    rw [e, e, angularKernel_neg, angularKernel_neg] at h3
    rw [e, angularKernel_neg, abs_neg] at h2
    exact ⟨h2, h3⟩

/-- The mean of a product with a Lipschitz amplitude and of its reflection is bounded. -/
theorem norm_reflected_le {k k' q C M B : ℝ} {A A' : ℂ} (h1 : |k| * |q| ≤ C)
    (h2 : |k + k'| ≤ C) (hC : 0 ≤ C) (hM : 0 ≤ M) (hA : ‖A - A'‖ ≤ M * |q|) (hB : ‖A'‖ ≤ B) :
    ‖((k : ℂ) * A + (k' : ℂ) * A') / 2‖ ≤ C * (M + B) := by
  have e : ((k : ℂ) * A + (k' : ℂ) * A') / 2 =
      1 / 2 * ((k : ℂ) * (A - A') + ((k + k' : ℝ) : ℂ) * A') := by
    push_cast
    ring
  have n0 (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have b1 : ‖(k : ℂ) * (A - A')‖ ≤ C * M := by
    rw [norm_mul, n0]
    calc |k| * ‖A - A'‖ ≤ |k| * (M * |q|) := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = |k| * |q| * M := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_right h1 hM
  have b2 : ‖((k + k' : ℝ) : ℂ) * A'‖ ≤ C * B := by
    rw [norm_mul, n0]
    exact mul_le_mul h2 hB (norm_nonneg _) hC
  have b3 := norm_add_le ((k : ℂ) * (A - A')) (((k + k' : ℝ) : ℂ) * A')
  have b4 := norm_nonneg ((k : ℂ) * (A - A') + ((k + k' : ℝ) : ℂ) * A')
  rw [e, norm_mul, n2]
  linarith

/-- A bounded measurable function that vanishes off a compact set is integrable. -/
theorem integrable_of_bounded {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) {S : Set X} (hS : IsCompact S) (h0 : ∀ x, x ∉ S → f x = 0) :
    Integrable f μ := by
  have h1 : support f ⊆ S := fun x hx => by
    by_contra h
    exact hx (h0 x h)
  refine (integrableOn_iff_integrable_of_support_subset h1).mp ?_
  exact Measure.integrableOn_of_bounded hS.measure_ne_top hf.aestronglyMeasurable
    (ae_of_all _ hC)

/-- The angular kernel is measurable. -/
theorem measurable_angularKernel (ν : ℝ) : Measurable (angularKernel ν) := by
  unfold angularKernel
  fun_prop

end HearingTetrahedra.Wave.WedgeFrontPole
