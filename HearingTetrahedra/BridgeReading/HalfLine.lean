import HearingTetrahedra.BridgeLaw.Loops

/-!
# Gaussian walks killed above a level

The density of a Gaussian walk that stays below a level is compared with the free
density minus its mirror image.  The image at the level itself gives a lower bound
for every mesh.  The image at a slightly higher level gives an upper bound with an
error that is exponentially small in the inverse mesh.  Both bounds are proved by
induction on the number of steps, with no stopping time.
-/

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The product of two kernels, after completing the square in the middle point. -/
theorem gaussKernel_mul {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x y : V) :
    gaussKernel h (y - x) * gaussKernel s y =
      gaussKernel (h + s) x * gaussKernel (h * s / (h + s)) (y - (s / (h + s)) • x) := by
  have hne : h + s ≠ 0 := by positivity
  have hpow (p : ℝ) : (4 * Real.pi * h) ^ p * (4 * Real.pi * s) ^ p =
      (4 * Real.pi * (h + s)) ^ p * (4 * Real.pi * (h * s / (h + s))) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have hexp : -‖y - x‖ ^ 2 / (4 * h) + -‖y‖ ^ 2 / (4 * s) = -‖x‖ ^ 2 / (4 * (h + s)) +
      -‖y - (s / (h + s)) • x‖ ^ 2 / (4 * (h * s / (h + s))) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  unfold gaussKernel
  rw [mul_mul_mul_comm, hpow, ← Real.exp_add, hexp, Real.exp_add, mul_mul_mul_comm]

/-- The density decreases with the norm. -/
theorem gaussDensity_anti {s : ℝ} (hs : 0 < s) {x y : V} (h : ‖x‖ ≤ ‖y‖) :
    gaussDensity s y ≤ gaussDensity s x := by
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gaussKernel
  gcongr

/-- The density is even. -/
theorem gaussDensity_neg (s : ℝ) (x : V) : gaussDensity s (-x) = gaussDensity s x := by
  rw [gaussDensity, gaussDensity, gaussKernel, gaussKernel, norm_neg]

/-- The maximum of the density decreases with time. -/
theorem gaussDensity_le_zero {h s : ℝ} (hh : 0 < h) (hs : h ≤ s) (x : V) :
    gaussDensity s x ≤ gaussDensity h (0 : V) := by
  refine (gaussDensity_anti (hh.trans_le hs) (by simp : ‖(0 : V)‖ ≤ ‖x‖)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gaussKernel
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ V)])

/-- Away from the origin the density is exponentially smaller than its maximum. -/
theorem gaussDensity_le_exp {h e : ℝ} (hh : 0 < h) (he : 0 ≤ e) {x : V} (hx : e ≤ ‖x‖) :
    gaussDensity h x ≤
      gaussDensity h (0 : V) * ENNReal.ofReal (Real.exp (-(e ^ 2 / (4 * h)))) := by
  rw [gaussDensity, gaussDensity, ← ENNReal.ofReal_mul (gaussKernel_nonneg hh _)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gaussKernel
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  rw [← neg_div]
  gcongr

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The convolution semigroup of the free density. -/
theorem lintegral_density_mul {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x : V) :
    ∫⁻ y, gaussDensity h (y - x) * gaussDensity s y = gaussDensity (h + s) x := by
  have he (y : V) : gaussDensity h (y - x) * gaussDensity s y =
      gaussDensity (h + s) x * gaussDensity (h * s / (h + s)) (y - (s / (h + s)) • x) := by
    simp only [gaussDensity]
    rw [← ENNReal.ofReal_mul (gaussKernel_nonneg hh _), gaussKernel_mul hh hs,
      ENNReal.ofReal_mul (gaussKernel_nonneg (by positivity) _)]
  rw [lintegral_congr he, lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self (fun y : V => gaussDensity (h * s / (h + s)) y),
    lintegral_gaussDensity (by positivity), mul_one]

/-- The semigroup with the target reflected through a point. -/
theorem lintegral_density_mul_reflect {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (c x : V) :
    ∫⁻ y, gaussDensity h (y - x) * gaussDensity s (c - y) = gaussDensity (h + s) (c - x) := by
  rw [← lintegral_density_mul hh hs (c - x),
    ← lintegral_sub_left_eq_self (fun y => gaussDensity h (y - (c - x)) * gaussDensity s y) c]
  refine lintegral_congr fun y => ?_
  rw [← gaussDensity_neg h (y - x)]
  congr 2
  abel

end Kernel

/-- The density at zero of a walk from `x` after `k + 1` steps whose first `k` new
positions are at most `b`. -/
def halfLine (b h : ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0, x => gaussDensity h x
  | k + 1, x => ∫⁻ y in Iic b, gaussDensity h (y - x) * halfLine b h k y

/-- The killed density is measurable in its starting point. -/
theorem measurable_halfLine (b h : ℝ) (k : ℕ) : Measurable (halfLine b h k) := by
  induction k with
  | zero => exact measurable_gaussDensity h
  | succ k ih =>
      have hm : Measurable fun p : ℝ × ℝ => gaussDensity h (p.2 - p.1) * halfLine b h k p.2 :=
        ((measurable_gaussDensity h).comp (measurable_snd.sub measurable_fst)).mul
          (ih.comp measurable_snd)
      exact hm.lintegral_prod_right'

/-- The free density is at most the killed density plus the image at the level. -/
theorem density_le_halfLine_add {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) :
    ∀ (k : ℕ) (x : ℝ), gaussDensity ((k + 1 : ℕ) * h) x ≤
      halfLine b h k x + gaussDensity ((k + 1 : ℕ) * h) (2 * b - x) := by
  intro k
  induction k with
  | zero =>
      intro x
      rw [zero_add, Nat.cast_one, one_mul]
      exact le_self_add
  | succ k ih =>
      intro x
      have hs : 0 < ((k + 1 : ℕ) : ℝ) * h := by positivity
      have ht : ((k + 1 + 1 : ℕ) : ℝ) * h = h + ((k + 1 : ℕ) : ℝ) * h := by
        push_cast
        ring
      have hm := measurable_halfLine b h k
      rw [ht, ← lintegral_density_mul hh hs x, ← lintegral_density_mul_reflect hh hs (2 * b) x,
        halfLine, ← lintegral_indicator measurableSet_Iic, ← lintegral_add_right _ (by fun_prop)]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Iic b
      · rw [indicator_of_mem hy, ← mul_add]
        exact mul_le_mul_right (ih y) _
      · have hyb : b < y := lt_of_not_ge hy
        rw [indicator_of_notMem hy, zero_add]
        refine mul_le_mul_right (gaussDensity_anti hs ?_) _
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := y) (by linarith), abs_le]
        constructor <;> linarith

/-- The mass of one step beyond a distance `e`. -/
theorem lintegral_step_tail {h e : ℝ} (hh : 0 < h) (he : 0 ≤ e) {x c : ℝ} (hx : x + e ≤ c) :
    ∫⁻ y in Ioi c, gaussDensity h (y - x) ≤ ENNReal.ofReal (Real.exp (-(e ^ 2 / (4 * h)))) := by
  have hp (y : ℝ) (hy : y ∈ Ioi c) : gaussDensity h (y - x) ≤
      gaussDensity h (y - (x + e)) * ENNReal.ofReal (Real.exp (-(e ^ 2 / (4 * h)))) := by
    have hy' : c < y := hy
    rw [gaussDensity, gaussDensity, ← ENNReal.ofReal_mul (gaussKernel_nonneg hh _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussKernel
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add, ← neg_div (4 * h), ← add_div]
    gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [mul_nonneg he (by linarith : 0 ≤ y - x - e)]
  refine (setLIntegral_mono (by fun_prop) hp).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_mul_const _ (by fun_prop),
    lintegral_sub_right_eq_self (fun y : ℝ => gaussDensity h y), lintegral_gaussDensity hh, one_mul]

/-- The killed density plus the image at the higher level `b + e` is at most the
free density plus a small error for each step. -/
theorem halfLine_add_le {b h e : ℝ} (hb : 0 ≤ b) (hh : 0 < h) (he : 0 ≤ e) :
    ∀ (k : ℕ) (x : ℝ), x ≤ b →
      halfLine b h k x + gaussDensity ((k + 1 : ℕ) * h) (2 * (b + e) - x) ≤
        gaussDensity ((k + 1 : ℕ) * h) x + (k + 1 : ℕ) *
          (gaussDensity h (0 : ℝ) * ENNReal.ofReal (Real.exp (-(e ^ 2 / (4 * h))))) := by
  set q : ℝ≥0∞ := gaussDensity h (0 : ℝ) * ENNReal.ofReal (Real.exp (-(e ^ 2 / (4 * h)))) with hq
  intro k
  induction k with
  | zero =>
      intro x hx
      rw [zero_add, Nat.cast_one, Nat.cast_one, one_mul, one_mul]
      refine add_le_add le_rfl (gaussDensity_le_exp hh he ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  | succ k ih =>
      intro x hx
      have hs : 0 < ((k + 1 : ℕ) : ℝ) * h := by positivity
      have ht : ((k + 1 + 1 : ℕ) : ℝ) * h = h + ((k + 1 : ℕ) : ℝ) * h := by
        push_cast
        ring
      have hhs : h ≤ ((k + 1 : ℕ) : ℝ) * h := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
      have hm := measurable_halfLine b h k
      have hpoint (y : ℝ) :
          (Iic b).indicator (fun y => gaussDensity h (y - x) * halfLine b h k y) y +
              gaussDensity h (y - x) * gaussDensity ((k + 1 : ℕ) * h) (2 * (b + e) - y) ≤
            gaussDensity h (y - x) * gaussDensity ((k + 1 : ℕ) * h) y +
              gaussDensity h (y - x) * ((k + 1 : ℕ) * q) +
              (Ioi (b + e)).indicator
                (fun y => gaussDensity h (y - x) * gaussDensity h (0 : ℝ)) y := by
        by_cases hy : y ∈ Iic b
        · rw [indicator_of_mem hy, ← mul_add, ← mul_add]
          exact (mul_le_mul_right (ih y hy) _).trans le_self_add
        · have hyb : b < y := lt_of_not_ge hy
          rw [indicator_of_notMem hy, zero_add]
          by_cases hy' : y ∈ Ioi (b + e)
          · rw [indicator_of_mem hy']
            exact (mul_le_mul_right (gaussDensity_le_zero hh hhs _) _).trans le_add_self
          · have hle : y ≤ b + e := le_of_not_gt hy'
            rw [indicator_of_notMem hy', add_zero]
            refine (mul_le_mul_right (gaussDensity_anti hs ?_) _).trans le_self_add
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
            linarith
      rw [ht, halfLine, ← lintegral_density_mul_reflect hh hs (2 * (b + e)) x,
        ← lintegral_indicator measurableSet_Iic, ← lintegral_add_right _ (by fun_prop)]
      refine (lintegral_mono hpoint).trans ?_
      rw [lintegral_add_right _ (Measurable.indicator (by fun_prop) measurableSet_Ioi),
        lintegral_add_right _ (by fun_prop), lintegral_density_mul hh hs,
        lintegral_mul_const _ (by fun_prop),
        lintegral_sub_right_eq_self (fun y : ℝ => gaussDensity h y), lintegral_gaussDensity hh,
        one_mul, lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop),
        add_assoc]
      refine add_le_add le_rfl ?_
      have htail := lintegral_step_tail hh he (x := x) (c := b + e) (by linarith)
      calc ((k + 1 : ℕ) : ℝ≥0∞) * q +
            (∫⁻ y in Ioi (b + e), gaussDensity h (y - x)) * gaussDensity h (0 : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ≥0∞) * q + q := by
            refine add_le_add le_rfl ?_
            rw [hq, mul_comm (gaussDensity h (0 : ℝ))]
            exact mul_le_mul_left htail _
        _ = ((k + 1 + 1 : ℕ) : ℝ≥0∞) * q := by
            push_cast
            ring

end HearingTetrahedra.BridgeLaw
