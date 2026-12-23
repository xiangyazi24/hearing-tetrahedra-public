import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sums over a half-line

For a function with exponentially decaying derivatives, the sum over a shifted half-line of points
with a small mesh has an expansion in the mesh.  The coefficients are Bernoulli polynomials in the
shift times derivatives at the origin.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology Nat

namespace HearingTetrahedra.InsertionGerm

/-- A function with mean zero on the unit interval is bounded by its derivative. -/
theorem abs_le_of_mean_zero {D D' : ℝ → ℝ} {C : ℝ} (hD : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt D (D' s) s) (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, |D' s| ≤ C)
    (h0 : ∫ s in (0 : ℝ)..1, D s = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |D s| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s hs)
  have h1 (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : |D s - D r| ≤ C := by
    have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hD x hx).hasDerivWithinAt) (fun x hx => hC x hx) hr hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
    refine h2.trans (mul_le_of_le_one_right hC0 (abs_le.mpr ⟨?_, ?_⟩))
    · linarith [hr.2, hs.1]
    · linarith [hr.1, hs.2]
  have hcont : ContinuousOn D (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have h3 : D s = ∫ r in (0 : ℝ)..1, (D s - D r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable, h0]
    simp
  rw [h3]
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun r => D s - D r) (C := C) fun r hr => by
      rw [Set.uIoc_of_le zero_le_one] at hr
      exact h1 r ⟨hr.1.le, hr.2⟩
  simpa using h4

/-- A sequence of functions, each the derivative of the previous one, with exponential decay on the
half-line. -/
structure DecayingTower (ψ : ℕ → ℝ → ℝ) : Prop where
  /-- Each function is the derivative of the previous one. -/
  hasDerivAt : ∀ j y, HasDerivAt (ψ j) (ψ (j + 1) y) y
  /-- Exponential decay. -/
  decay : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 ≤ y → |ψ j y| ≤ C * Real.exp (-y)

/-- The sum over the shifted half-line with a given mesh. -/
def halfSum (f : ℝ → ℝ) (t s : ℝ) : ℝ := ∑' g : ℕ, t * f (t * (g + s))

variable {ψ : ℕ → ℝ → ℝ}

/-- The exponential of a multiple of the index. -/
theorem exp_neg_mul_natCast (t : ℝ) (g : ℕ) : Real.exp (-(t * g)) = Real.exp (-t) ^ g := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Domination of the terms of the sum. -/
theorem abs_term_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, 0 ≤ y → |f y| ≤ C * Real.exp (-y)) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (g : ℕ) :
    |t * f (t * (g + s))| ≤ t * C * Real.exp (-t) ^ g := by
  rw [abs_mul, abs_of_pos ht, mul_assoc, ← exp_neg_mul_natCast]
  refine mul_le_mul_of_nonneg_left ((h _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)) ht.le
  nlinarith [mul_nonneg ht.le hs]

/-- The dominating geometric series. -/
theorem summable_bound {t : ℝ} (ht : 0 < t) (C : ℝ) :
    Summable fun g : ℕ => t * C * Real.exp (-t) ^ g :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _

/-- The sums converge. -/
theorem summable_term {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, 0 ≤ y → |f y| ≤ C * Real.exp (-y)) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    Summable fun g : ℕ => t * f (t * (g + s)) :=
  Summable.of_norm_bounded (summable_bound ht C) fun g => abs_term_le hC h ht hs g

/-- The sums are bounded uniformly in the mesh and the shift. -/
theorem abs_halfSum_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, 0 ≤ y → |f y| ≤ C * Real.exp (-y)) {t s : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hs : 0 ≤ s) : |halfSum f t s| ≤ 2 * C := by
  have h1 : ‖halfSum f t s‖ ≤ _ := tsum_of_norm_bounded (summable_bound ht.1 C).hasSum
    fun g => (Real.norm_eq_abs _).trans_le (abs_term_le hC h ht.1 hs g)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq]
  have h2 : t / 2 ≤ 1 - Real.exp (-t) := by
    have h3 := Real.add_one_le_exp t
    have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [ht.1, ht.2, Real.exp_pos (-t)]
  have h5 : t * (1 - Real.exp (-t))⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  calc t * C * (1 - Real.exp (-t))⁻¹ = C * (t * (1 - Real.exp (-t))⁻¹) := by ring
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left h5 hC
    _ = _ := mul_comm _ _

/-- The derivative of the sum in the shift. -/
theorem DecayingTower.hasDerivAt_halfSum (h : DecayingTower ψ) (j : ℕ) {t : ℝ} (ht : 0 < t)
    {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (halfSum (ψ j) t) (t * halfSum (ψ (j + 1)) t s) s := by
  -- The terms with small index may have negative arguments near the origin, so they are split off.
  obtain ⟨C, hC, h1⟩ := h.decay (j + 1)
  obtain ⟨C₀, hC₀, h0⟩ := h.decay j
  have hterm (g : ℕ) (r : ℝ) : HasDerivAt (fun r => t * ψ j (t * (g + r)))
      (t * (t * ψ (j + 1) (t * (g + r)))) r := by
    have h2 : HasDerivAt (fun r : ℝ => t * (g + r)) t r := by
      simpa using ((hasDerivAt_id r).const_add (g : ℝ)).const_mul t
    have h3 := ((h.hasDerivAt j (t * (g + r))).comp r h2).const_mul t
    exact h3.congr_deriv (by ring)
  have hs' : s ∈ Set.Ioi (-1 : ℝ) := by
    have : (-1 : ℝ) < s := by linarith
    exact this
  have htail : HasDerivAt (fun r => ∑' g : ℕ, t * ψ j (t * ((g + 1 : ℕ) + r)))
      (∑' g : ℕ, t * (t * ψ (j + 1) (t * ((g + 1 : ℕ) + s)))) s := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (-1 : ℝ)) (y₀ := 0)
      ((summable_bound ht C).mul_left t) isOpen_Ioi isPreconnected_Ioi
      (fun g r _ => hterm (g + 1) r) (fun g r hr => ?_) (by simp) ?_ hs'
    · have h2 := abs_term_le hC h1 ht (s := 1 + r) (by have : -1 < r := hr; linarith) g
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      refine le_trans (le_of_eq ?_) h2
      push_cast
      ring_nf
    · exact (summable_nat_add_iff 1).mpr (summable_term hC₀ h0 ht le_rfl)
  have hall := (hterm 0 s).add htail
  have hsum : t * halfSum (ψ (j + 1)) t s = t * (t * ψ (j + 1) (t * ((0 : ℕ) + s))) +
      ∑' g : ℕ, t * (t * ψ (j + 1) (t * ((g + 1 : ℕ) + s))) := by
    rw [halfSum, (summable_term hC h1 ht hs).tsum_eq_zero_add, mul_add]
    exact congrArg (_ + ·) tsum_mul_left.symm
  rw [hsum]
  refine hall.congr_of_eventuallyEq ?_
  have hnhds : Set.Ioi (-1 : ℝ) ∈ 𝓝 s := isOpen_Ioi.mem_nhds hs'
  filter_upwards [hnhds] with r hr
  have hsr : Summable fun g : ℕ => t * ψ j (t * (g + r)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine (summable_term hC₀ h0 ht (s := 1 + r) (by have : -1 < r := hr; linarith)).congr
      fun g => ?_
    push_cast
    ring_nf
  exact hsr.tsum_eq_zero_add

/-- Moving the shift by one removes the first term. -/
theorem halfSum_sub_shift {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, 0 ≤ y → |f y| ≤ C * Real.exp (-y)) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    halfSum f t (s + 1) - halfSum f t s = -(t * f (t * s)) := by
  have h1 := (summable_term hC h ht hs).tsum_eq_zero_add
  rw [halfSum, halfSum, h1]
  have h2 : (fun g : ℕ => t * f (t * (g + (s + 1)))) =
      fun g : ℕ => t * f (t * ((g + 1 : ℕ) + s)) := by
    funext g
    push_cast
    ring_nf
  rw [h2]
  simp

/-- The polynomial that approximates the sum. -/
def halfPoly (ψ : ℕ → ℝ → ℝ) (j m : ℕ) (t s : ℝ) : ℝ :=
  ∑ i ∈ range m, -ψ (j + i) 0 * t ^ i * (bernoulliFun i s / i !)

/-- The derivative of the approximating polynomial. -/
theorem hasDerivAt_halfPoly (ψ : ℕ → ℝ → ℝ) (j m : ℕ) (t s : ℝ) :
    HasDerivAt (halfPoly ψ j (m + 1) t) (t * halfPoly ψ (j + 1) m t s) s := by
  have h1 : HasDerivAt (halfPoly ψ j (m + 1) t) (∑ i ∈ range (m + 1),
      -ψ (j + i) 0 * t ^ i * (i * bernoulliFun (i - 1) s / i !)) s :=
    HasDerivAt.fun_sum fun i _ => ((hasDerivAt_bernoulliFun i s).div_const _).const_mul _
  refine h1.congr_deriv ?_
  rw [Finset.sum_range_succ', halfPoly, Finset.mul_sum]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, show j + (i + 1) = j + 1 + i by ring]
  have h2 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.succ_ne_zero
  have h3 : ((i ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  push_cast at h2 ⊢
  field_simp
  ring

/-- The mean of the approximating polynomial over the shifts. -/
theorem integral_halfPoly (ψ : ℕ → ℝ → ℝ) (j m : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..1, halfPoly ψ j (m + 1) t s = -ψ j 0 := by
  have hint (i : ℕ) : IntervalIntegrable (fun s => -ψ (j + i) 0 * t ^ i * (bernoulliFun i s / i !))
      volume 0 1 := ((intervalIntegrable_bernoulliFun i 0 1).div_const _).const_mul _
  simp only [halfPoly]
  rw [intervalIntegral.integral_finsetSum fun i _ => hint i, Finset.sum_range_succ']
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    integral_bernoulliFun]
  simp

/-- **Expansion of the half-line sum.** -/
theorem DecayingTower.exists_expansion (h : DecayingTower ψ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |halfSum (ψ (j + 1)) t s - halfPoly ψ j m t s| ≤ C * t ^ m := by
  induction m generalizing j with
  | zero =>
    obtain ⟨C, hC, h1⟩ := h.decay (j + 1)
    exact ⟨2 * C, by positivity, fun t ht s hs => by
      simpa [halfPoly] using abs_halfSum_le hC h1 ht hs.1⟩
  | succ m ih =>
    obtain ⟨C, hC, h1⟩ := ih (j + 1)
    refine ⟨C, hC, fun t ht s hs => ?_⟩
    have hderiv (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt (fun r => halfSum (ψ (j + 1)) t r - halfPoly ψ j (m + 1) t r)
          (t * halfSum (ψ (j + 1 + 1)) t r - t * halfPoly ψ (j + 1) m t r) r :=
      (h.hasDerivAt_halfSum (j + 1) ht.1 hr.1).sub (hasDerivAt_halfPoly ψ j m t r)
    refine abs_le_of_mean_zero hderiv (fun r hr => ?_) ?_ hs
    · rw [← mul_sub, abs_mul, abs_of_pos ht.1, pow_succ', ← mul_assoc, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 t ht r hr) ht.1.le
    · obtain ⟨C₀, hC₀, h0⟩ := h.decay j
      have hc1 : ContinuousOn (halfSum (ψ (j + 1)) t) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact fun x hx => (h.hasDerivAt_halfSum (j + 1) ht.1 hx.1).continuousAt.continuousWithinAt
      have hc2 : Continuous (halfPoly ψ j (m + 1) t) :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_halfPoly ψ j m t x).continuousAt
      rw [intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.intervalIntegrable 0 1),
        integral_halfPoly]
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := halfSum (ψ j) t) (f' := fun r => t * halfSum (ψ (j + 1)) t r)
        (fun r hr => by
          rw [Set.uIcc_of_le zero_le_one] at hr
          exact h.hasDerivAt_halfSum j ht.1 hr.1)
        (hc1.intervalIntegrable.const_mul t)
      have h3 := halfSum_sub_shift hC₀ h0 ht.1 le_rfl
      rw [zero_add, mul_zero] at h3
      rw [h3, intervalIntegral.integral_const_mul] at h2
      have h4 := mul_left_cancel₀ ht.1.ne' (h2.trans (mul_neg t _).symm)
      rw [h4, sub_self]

end HearingTetrahedra.InsertionGerm
