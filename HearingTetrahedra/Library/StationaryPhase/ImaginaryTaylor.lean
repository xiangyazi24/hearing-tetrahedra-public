import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Taylor's estimate on the imaginary axis

The bound holds at every imaginary argument, with no smallness hypothesis, so it can be
integrated against a Schwartz amplitude.
-/

noncomputable section

namespace HearingTetrahedra.StationaryPhase

open Complex

/-- The truncated exponential polynomial. -/
private def tpoly (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, z ^ j / (j.factorial : ℂ)

/-- Taylor's estimate for the complex exponential on the whole imaginary axis. -/
theorem imaginary_taylor_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = 0 →
      ‖z.exp - tpoly n z‖ ≤ C * ‖z‖ ^ n := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, zero_le_one, fun z hz => by simp [tpoly, Complex.norm_exp, hz]⟩
  let A : ℝ := (n.succ : ℝ) * ((n.factorial : ℝ) * n)⁻¹
  refine ⟨max A (1 + n), le_trans (by positivity : 0 ≤ (1 + n : ℝ)) (le_max_right _ _), ?_⟩
  intro z hz
  by_cases hsmall : ‖z‖ ≤ 1
  · calc
      ‖z.exp - tpoly n z‖ ≤ ‖z‖ ^ n * A := Complex.exp_bound hsmall (Nat.pos_of_ne_zero hn)
      _ ≤ max A (1 + n) * ‖z‖ ^ n := by
        rw [mul_comm (‖z‖ ^ n) A]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h1 := le_of_lt (lt_of_not_ge hsmall)
    have he : ‖z.exp‖ = 1 := by simp [Complex.norm_exp, hz]
    have hsum : ‖tpoly n z‖ ≤ (n : ℝ) * ‖z‖ ^ n := by
      calc
        ‖tpoly n z‖ ≤ ∑ j ∈ Finset.range n, ‖z ^ j / (j.factorial : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, ‖z‖ ^ n := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_div, norm_pow, Complex.norm_natCast]
          have hjf : 1 ≤ j.factorial := Nat.factorial_pos j
          have hf : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast hjf
          exact (div_le_self (by positivity) hf).trans
            (pow_le_pow_right₀ h1 (Finset.mem_range.mp hj).le)
        _ = _ := by simp
    calc
      ‖z.exp - tpoly n z‖ ≤ ‖z.exp‖ + ‖tpoly n z‖ := norm_sub_le _ _
      _ ≤ (1 + (n : ℝ)) * ‖z‖ ^ n := by
        rw [he, add_mul, one_mul]
        exact add_le_add (one_le_pow₀ h1) hsum
      _ ≤ max A (1 + n) * ‖z‖ ^ n := by
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end HearingTetrahedra.StationaryPhase
