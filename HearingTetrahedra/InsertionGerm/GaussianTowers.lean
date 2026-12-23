import HearingTetrahedra.InsertionGerm.HalfLineShift
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Half-line sums of the Gaussian and of the exponential

The expansions of the sums of the Gaussian and of the exponential over a shifted half-line have
coefficients of odd index that are multiples of the same Bernoulli polynomials.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology Nat

namespace HearingTetrahedra.InsertionGerm

/-- The tower of the exponential. -/
def expTower (j : ℕ) (y : ℝ) : ℝ := (-1) ^ (j + 1) * Real.exp (-y)

/-- The tower of the exponential is tempered. -/
theorem temperedTower_exp : TemperedTower expTower where
  hasDerivAt j y := by
    refine ((hasDerivAt_neg y).exp.const_mul _).congr_deriv ?_
    rw [expTower, pow_succ _ (j + 1)]
    ring
  decay j := ⟨1, zero_le_one, fun y _ => by simp [expTower, abs_mul]⟩
  growth j := ⟨1, zero_le_one, fun y => by
    simpa [expTower, abs_mul] using neg_le_abs y⟩

/-- The polynomial factors of the derivatives of the Gaussian. -/
def gaussFactor : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => -2 * y
  | j + 2, y => -2 * y * gaussFactor (j + 1) y - 2 * (j + 1) * gaussFactor j y

/-- The derivatives of the polynomial factors. -/
theorem hasDerivAt_gaussFactor_succ (j : ℕ) (y : ℝ) :
    HasDerivAt (gaussFactor (j + 1)) (-2 * (j + 1) * gaussFactor j y) y ∧
      HasDerivAt (gaussFactor (j + 2)) (-2 * (j + 2) * gaussFactor (j + 1) y) y := by
  induction j with
  | zero =>
    have h1 : HasDerivAt (gaussFactor 1) (-2) y := by
      simpa [gaussFactor] using (hasDerivAt_id y).const_mul (-2 : ℝ)
    refine ⟨h1.congr_deriv (by simp [gaussFactor]), ?_⟩
    have h2 := (((hasDerivAt_id y).const_mul (-2 : ℝ)).mul h1).sub_const (2 * (0 + 1) * 1)
    have h3 : HasDerivAt (gaussFactor 2) _ y := h2.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [gaussFactor])
    refine h3.congr_deriv ?_
    simp [gaussFactor]
    ring
  | succ j ih =>
    refine ⟨ih.2.congr_deriv (by push_cast; ring), ?_⟩
    have h2 := (((hasDerivAt_id y).const_mul (-2 : ℝ)).mul ih.2).sub
      (ih.1.const_mul (2 * (((j + 1 : ℕ) : ℝ) + 1)))
    have h3 : HasDerivAt (gaussFactor (j + 1 + 2)) _ y := h2.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [gaussFactor])
    refine h3.congr_deriv ?_
    simp only [gaussFactor, id]
    push_cast
    ring

/-- The polynomial factors are continuous. -/
theorem hasDerivAt_gaussFactor (j : ℕ) (y : ℝ) :
    HasDerivAt (gaussFactor j) (gaussFactor (j + 1) y + 2 * y * gaussFactor j y) y := by
  rcases j with _ | j
  · refine (hasDerivAt_const y (1 : ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [gaussFactor])
    simp [gaussFactor]
  · refine (hasDerivAt_gaussFactor_succ j y).1.congr_deriv ?_
    simp only [gaussFactor]
    ring

/-- The polynomial factors grow at most like powers. -/
theorem exists_gaussFactor_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |gaussFactor j y| ≤ C * (1 + |y|) ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact ⟨1, zero_le_one, fun y => by simp [gaussFactor]⟩
    | 1 => exact ⟨2, zero_le_two, fun y => by simp [gaussFactor, abs_mul]⟩
    | j + 2 =>
      obtain ⟨A, hA, h1⟩ := ih (j + 1) (by omega)
      obtain ⟨B, hB, h2⟩ := ih j (by omega)
      refine ⟨2 * A + 2 * (j + 1) * B, by positivity, fun y => ?_⟩
      have h0 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
      have h3 : (1 + |y|) ^ j ≤ (1 + |y|) ^ (j + 2) := pow_le_pow_right₀ h0 (by omega)
      have h4 : |y| * (1 + |y|) ^ (j + 1) ≤ (1 + |y|) ^ (j + 2) := by
        rw [pow_succ' _ (j + 1)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      simp only [gaussFactor]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_two,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ j + 1)]
      calc 2 * |y| * |gaussFactor (j + 1) y| + 2 * (j + 1) * |gaussFactor j y| ≤
            2 * |y| * (A * (1 + |y|) ^ (j + 1)) + 2 * (j + 1) * (B * (1 + |y|) ^ j) := by
            gcongr
            · exact h1 y
            · exact h2 y
        _ = 2 * A * (|y| * (1 + |y|) ^ (j + 1)) + 2 * (j + 1) * B * (1 + |y|) ^ j := by ring
        _ ≤ 2 * A * (1 + |y|) ^ (j + 2) + 2 * (j + 1) * B * (1 + |y|) ^ (j + 2) := by gcongr
        _ = _ := by ring

/-- The derivatives of the Gaussian decay exponentially. -/
theorem exists_gaussFactor_mul_exp_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |gaussFactor j y * Real.exp (-y ^ 2)| ≤ C * Real.exp (-|y|) := by
  obtain ⟨C, hC, h⟩ := exists_gaussFactor_le j
  refine ⟨C * (j ! * Real.exp 2), by positivity, fun y => ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : (1 + |y|) ^ j ≤ j ! * Real.exp (1 + |y|) := by
    have h2 := Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) j
    rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  calc |gaussFactor j y| * Real.exp (-y ^ 2) ≤
        C * (j ! * Real.exp (1 + |y|)) * Real.exp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right ((h y).trans (mul_le_mul_of_nonneg_left h1 hC))
          (Real.exp_pos _).le
    _ = C * j ! * Real.exp (1 + |y| + -y ^ 2) := by
        rw [Real.exp_add (1 + |y|)]
        ring
    _ ≤ C * j ! * Real.exp (2 + -|y|) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    _ = _ := by rw [Real.exp_add]; ring

/-- The antiderivative of the Gaussian that vanishes at infinity. -/
def gaussPrimitive (y : ℝ) : ℝ := (∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2)) - √Real.pi / 2

/-- The Gaussian is integrable. -/
theorem integrable_exp_neg_sq : Integrable fun u : ℝ => Real.exp (-u ^ 2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

/-- The antiderivative as an integral over the remaining half-line. -/
theorem gaussPrimitive_eq (y : ℝ) : gaussPrimitive y = -∫ u in Set.Ioi y, Real.exp (-u ^ 2) := by
  have h1 := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0 : ℝ)) (b := y)
    integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn
  have h2 := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h2
  rw [gaussPrimitive, ← h1, h2]
  ring

/-- The tower of the Gaussian. -/
def gaussTower : ℕ → ℝ → ℝ
  | 0, y => gaussPrimitive y
  | j + 1, y => gaussFactor j y * Real.exp (-y ^ 2)

/-- The tower of the Gaussian is tempered. -/
theorem temperedTower_gauss : TemperedTower gaussTower where
  hasDerivAt j y := by
    rcases j with _ | j
    · have h1 : Continuous fun u : ℝ => Real.exp (-u ^ 2) := by fun_prop
      have h2 := (h1.integral_hasStrictDerivAt 0 y).hasDerivAt.sub_const (√Real.pi / 2)
      exact h2.congr_deriv (by simp [gaussTower, gaussFactor])
    · have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (Real.exp (-y ^ 2) * -(2 * y)) y := by
        simpa using ((hasDerivAt_pow 2 y).neg).exp
      refine ((hasDerivAt_gaussFactor j y).mul h1).congr_deriv ?_
      simp only [gaussTower]
      ring
  decay j := by
    rcases j with _ | j
    · refine ⟨Real.exp 1, (Real.exp_pos _).le, fun y hy => ?_⟩
      have h1 : IntegrableOn (fun u => Real.exp 1 * Real.exp (-u)) (Set.Ioi y) :=
        (integrableOn_exp_neg_Ioi y).const_mul _
      rw [gaussTower, gaussPrimitive_eq, abs_neg,
        abs_of_nonneg (integral_nonneg fun u => (Real.exp_pos _).le)]
      calc ∫ u in Set.Ioi y, Real.exp (-u ^ 2) ≤ ∫ u in Set.Ioi y, Real.exp 1 * Real.exp (-u) := by
            refine integral_mono integrable_exp_neg_sq.integrableOn h1 fun u => ?_
            beta_reduce
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 1)])
        _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi]
    · obtain ⟨C, hC, h⟩ := exists_gaussFactor_mul_exp_le j
      exact ⟨C, hC, fun y hy => by simpa [gaussTower, abs_of_nonneg hy] using h y⟩
  growth j := by
    rcases j with _ | j
    · refine ⟨√Real.pi, Real.sqrt_nonneg _, fun y => ?_⟩
      have h1 : ∫ u in Set.Ioi y, Real.exp (-u ^ 2) ≤ √Real.pi := by
        have h2 := setIntegral_le_integral (s := Set.Ioi y) integrable_exp_neg_sq
          (Eventually.of_forall fun u => (Real.exp_pos _).le)
        have h3 := integral_gaussian 1
        simp only [neg_mul, one_mul, div_one] at h3
        rwa [h3] at h2
      rw [gaussTower, gaussPrimitive_eq, abs_neg,
        abs_of_nonneg (integral_nonneg fun u => (Real.exp_pos _).le)]
      exact h1.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp (abs_nonneg y)))
    · obtain ⟨C, hC, h⟩ := exists_gaussFactor_mul_exp_le j
      refine ⟨C, hC, fun y => (h y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)⟩
      linarith [abs_nonneg y]

/-- The values of the polynomial factors at the origin. -/
theorem gaussFactor_zero (n : ℕ) :
    gaussFactor (2 * n) 0 = (-1) ^ n * (2 * n)! / n ! ∧ gaussFactor (2 * n + 1) 0 = 0 := by
  induction n with
  | zero => simp [gaussFactor]
  | succ n ih =>
    have h1 : gaussFactor (2 * n + 2) 0 = (-1) ^ (n + 1) * (2 * (n + 1))! / (n + 1)! := by
      simp only [gaussFactor, ih.1]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * n),
        Nat.factorial_succ n]
      have h3 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    refine ⟨h1, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
    simp only [gaussFactor, ih.2]
    ring

/-- The regularized sum of even powers over a shifted half-line. -/
def zetaMoment (n : ℕ) (s : ℝ) : ℝ := -bernoulliFun (2 * n + 1) s / (2 * n + 1)

/-- A sum over indices up to an even bound, split by parity. -/
theorem sum_range_two_mul_add_one (f : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ range (2 * M + 1), f i =
      f 0 + ∑ n ∈ range M, (f (2 * n + 1) + f (2 * n + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (n := M)]
    ring_nf

/-- The approximating polynomial of the Gaussian. -/
theorem halfPoly_gauss (M : ℕ) (t s : ℝ) : halfPoly gaussTower 0 (2 * M + 1) t s =
    √Real.pi / 2 + ∑ n ∈ range M, (-1) ^ n / n ! * zetaMoment n s * t ^ (2 * n + 1) := by
  rw [halfPoly, sum_range_two_mul_add_one]
  congr 1
  · simp [gaussTower, gaussPrimitive]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [show 0 + (2 * n + 1) = 2 * n + 1 by ring, show 0 + (2 * n + 2) = 2 * n + 1 + 1 by ring]
    simp only [gaussTower, (gaussFactor_zero n).1, (gaussFactor_zero n).2]
    rw [zetaMoment, Nat.factorial_succ (2 * n)]
    have h3 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h4 : (((2 * n)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    have h5 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    simp
    field_simp

/-- The odd coefficients of the approximating polynomial of the exponential. -/
theorem expTower_coeff (n : ℕ) (s : ℝ) :
    -expTower (0 + (2 * n + 1)) 0 * (bernoulliFun (2 * n + 1) s / (2 * n + 1)!) =
      zetaMoment n s / (2 * n)! := by
  rw [zetaMoment, Nat.factorial_succ (2 * n), expTower]
  have h4 : (((2 * n)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
  have h5 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h6 : (-1 : ℝ) ^ (0 + (2 * n + 1) + 1) = 1 := by
    rw [show 0 + (2 * n + 1) + 1 = 2 * (n + 1) by ring, pow_mul]
    simp
  rw [h6]
  push_cast
  simp
  field_simp

end HearingTetrahedra.InsertionGerm
