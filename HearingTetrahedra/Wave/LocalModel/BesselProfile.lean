import HearingTetrahedra.Wave.WedgeFront.BesselSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The entire factor of the Bessel function

For real order `μ ≥ 0` one has `J_μ (z) = (z / 2) ^ μ B_μ ((z / 2) ^ 2)` for `z ≥ 0`, where
`B_μ (t) = ∑ (-t) ^ k / (k! Γ (μ + k + 1))` is smooth on the line. It satisfies
`B_μ' = -B_{μ+1}` and `t B_μ'' + (μ + 1) B_μ' + B_μ = 0`, and it is bounded on the half line
because `t B_μ'² + B_μ²` decreases.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.LocalModel

/-- One term of the entire factor of the Bessel function. -/
def profileTerm (μ t : ℝ) (k : ℕ) : ℝ :=
  (-t) ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))

/-- The entire factor of the Bessel function. -/
def besselProfile (μ t : ℝ) : ℝ := ∑' k, profileTerm μ t k

private theorem denominator_pos {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    0 < (k.factorial : ℝ) * Real.Gamma (μ + k + 1) :=
  mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos (by positivity))

private theorem modified_eq {μ t : ℝ} (ht : 0 < t) (k : ℕ) :
    modifiedBesselTerm μ (2 * Real.sqrt t) k =
      Real.sqrt t ^ μ * (t ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))) := by
  have h1 : 2 * Real.sqrt t / 2 = Real.sqrt t := by ring
  have h2 : Real.sqrt t ^ (μ + 2 * (k : ℝ)) = Real.sqrt t ^ μ * t ^ k := by
    rw [Real.rpow_add (Real.sqrt_pos.mpr ht), Real.rpow_mul (Real.sqrt_nonneg t),
      Real.rpow_natCast, Real.rpow_two, Real.sq_sqrt ht.le]
  rw [modifiedBesselTerm, h1, h2, mul_div_assoc]

private theorem summable_abs {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) :
    Summable fun k : ℕ => t ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1)) := by
  have h1 := summable_modifiedBesselTerm hμ (z := 2 * Real.sqrt t) (by positivity)
  simp only [funext (modified_eq (μ := μ) ht)] at h1
  exact (summable_mul_left_iff (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ht) μ).ne').mp h1

private theorem norm_profileTerm {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) (k : ℕ) :
    ‖profileTerm μ t k‖ = |t| ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1)) := by
  rw [profileTerm, norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (denominator_pos hμ k)]

private theorem summable_profile {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) : Summable (profileTerm μ t) := by
  refine Summable.of_norm_bounded (summable_abs hμ (t := |t| + 1) (by positivity)) fun k => ?_
  rw [norm_profileTerm hμ]
  have := (denominator_pos hμ k).le
  gcongr
  linarith

/-- The derivative of the entire factor is the negative of the factor of the next order. -/
theorem hasDerivAt_besselProfile {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    HasDerivAt (besselProfile μ) (-besselProfile (μ + 1) t) t := by
  let M : ℝ := |t| + 1
  have hM : 0 < M := by positivity
  let d (k : ℕ) (y : ℝ) : ℝ :=
    (k : ℝ) * (-y) ^ (k - 1) * (-1) / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1))
  have hstep (k : ℕ) (y : ℝ) : d (k + 1) y = -profileTerm (μ + 1) y k := by
    have h1 : μ + ((k + 1 : ℕ) : ℝ) + 1 = μ + 1 + k + 1 := by
      push_cast
      ring
    have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h3 := (denominator_pos (μ := μ + 1) (by linarith) k).ne'
    simp only [d, profileTerm, h1, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have h4 : (k.factorial : ℝ) ≠ 0 := left_ne_zero_of_mul h3
    have h5 : Real.Gamma (μ + 1 + k + 1) ≠ 0 := right_ne_zero_of_mul h3
    field_simp
  let b (k : ℕ) : ℝ := ‖d k M‖
  have hb : Summable b := by
    rw [← summable_nat_add_iff 1]
    simp only [b, hstep, norm_neg]
    simp only [norm_profileTerm (μ := μ + 1) (by linarith), abs_of_pos hM]
    exact summable_abs (by linarith) hM
  have hd (k : ℕ) (y : ℝ) : HasDerivAt (fun z => profileTerm μ z k) (d k y) y :=
    (((hasDerivAt_id y).neg.pow k).div_const _)
  have h1 := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-M) M) (y₀ := t) (y := t) hb isOpen_Ioo
    isPreconnected_Ioo (fun k y _ => hd k y) (fun k y hy => ?_)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ (summable_profile hμ t)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  · have h2 : ∑' k, d k t = -besselProfile (μ + 1) t := by
      have hs : Summable fun k => d k t := by
        rw [← summable_nat_add_iff 1]
        simp only [hstep]
        exact (summable_profile (by linarith) t).neg
      rw [hs.tsum_eq_zero_add]
      have h0 : d 0 t = 0 := by simp [d]
      rw [h0, zero_add]
      simp only [hstep]
      exact tsum_neg
    rw [← h2]
    exact h1
  · rcases k with _ | k
    · simp [d, b]
    · simp only [b, hstep, norm_neg, norm_profileTerm (μ := μ + 1) (by linarith)]
      have := (denominator_pos (μ := μ + 1) (by linarith) k).le
      have h3 : |y| ≤ |M| := by
        rw [abs_of_pos hM]
        exact abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      gcongr

/-- The entire factor is smooth. -/
theorem contDiff_besselProfile {μ : ℝ} (hμ : 0 ≤ μ) : ContDiff ℝ ∞ (besselProfile μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing μ with
  | zero =>
    exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_besselProfile hμ t).continuousAt)
  | succ n ih =>
    have h1 : deriv (besselProfile μ) = fun t => -besselProfile (μ + 1) t :=
      funext fun t => (hasDerivAt_besselProfile hμ t).deriv
    push_cast
    rw [contDiff_succ_iff_deriv, h1]
    exact ⟨fun t => (hasDerivAt_besselProfile hμ t).differentiableAt,
      fun h => absurd h (WithTop.coe_ne_top), (ih (by linarith)).neg⟩

/-- The recurrence between three consecutive orders: the Bessel equation. -/
theorem besselProfile_equation {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    t * besselProfile (μ + 2) t - (μ + 1) * besselProfile (μ + 1) t + besselProfile μ t = 0 := by
  have s0 := summable_profile hμ t
  have s1 := summable_profile (μ := μ + 1) (by linarith) t
  have s2 := summable_profile (μ := μ + 2) (by linarith) t
  have hG (k : ℕ) : Real.Gamma (μ + 1 + k + 1) = (μ + k + 1) * Real.Gamma (μ + k + 1) := by
    rw [← Real.Gamma_add_one (by positivity)]
    congr 1
    ring
  have hterm0 : profileTerm μ t 0 = (μ + 1) * profileTerm (μ + 1) t 0 := by
    have h1 := hG 0
    have h2 := (Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)).ne'
    simp only [profileTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
      add_zero] at h1 ⊢
    rw [h1]
    field_simp
  have hterm (k : ℕ) : profileTerm μ t (k + 1) =
      (μ + 1) * profileTerm (μ + 1) t (k + 1) - t * profileTerm (μ + 2) t k := by
    have h1 := hG (k + 1)
    have h2 : μ + 2 + (k : ℝ) + 1 = μ + 1 + ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have h3 := (Real.Gamma_pos_of_pos
      (by positivity : 0 < μ + ((k + 1 : ℕ) : ℝ) + 1)).ne'
    have h4 : μ + ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h5 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h6 : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [profileTerm, h2, h1, Nat.factorial_succ, pow_succ]
    push_cast at h3 h4 ⊢
    field_simp
    ring
  have e0 : besselProfile μ t = profileTerm μ t 0 + ∑' k, profileTerm μ t (k + 1) :=
    s0.tsum_eq_zero_add
  have e1 : besselProfile (μ + 1) t =
      profileTerm (μ + 1) t 0 + ∑' k, profileTerm (μ + 1) t (k + 1) := s1.tsum_eq_zero_add
  have s1' : Summable fun k => profileTerm (μ + 1) t (k + 1) := (summable_nat_add_iff 1).mpr s1
  have e2 : ∑' k, profileTerm μ t (k + 1) =
      (μ + 1) * ∑' k, profileTerm (μ + 1) t (k + 1) - t * besselProfile (μ + 2) t := by
    simp only [hterm]
    rw [(s1'.mul_left _).tsum_sub (s2.mul_left _), tsum_mul_left, tsum_mul_left]
    rfl
  rw [e0, e1, e2, hterm0]
  ring

/-- The entire factor is bounded on the half line. -/
theorem abs_besselProfile_le {μ : ℝ} (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    |besselProfile μ t| ≤ |besselProfile μ 0| := by
  let Ψ : ℝ → ℝ := fun s => s * besselProfile (μ + 1) s ^ 2 + besselProfile μ s ^ 2
  have hd (s : ℝ) : HasDerivAt Ψ (-(1 + 2 * μ) * besselProfile (μ + 1) s ^ 2) s := by
    have h1 := hasDerivAt_besselProfile (μ := μ + 1) (by linarith) s
    have h2 := ((hasDerivAt_id s).mul (h1.pow 2)).add ((hasDerivAt_besselProfile hμ s).pow 2)
    have h3 := besselProfile_equation hμ s
    have h4 : μ + 1 + 1 = μ + 2 := by ring
    rw [h4] at h2
    refine h2.congr_deriv ?_
    simp only [id, Pi.pow_apply, Nat.cast_ofNat]
    norm_num
    linear_combination (-2 * besselProfile (μ + 1) s) * h3
  have hanti : Antitone Ψ := antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    fun s => by
      rw [(hd s).deriv]
      nlinarith [sq_nonneg (besselProfile (μ + 1) s)]
  have h1 := hanti ht
  simp only [Ψ, zero_mul, zero_add] at h1
  apply sq_le_sq.mp
  nlinarith [mul_nonneg ht (sq_nonneg (besselProfile (μ + 1) t))]

/-- The Bessel function in terms of its entire factor. -/
theorem besselJ_eq_profile {μ z : ℝ} (hμ : 0 < μ) (hz : 0 ≤ z) :
    besselJ μ z = (z / 2) ^ μ * besselProfile μ ((z / 2) ^ 2) := by
  rw [besselJ, besselProfile, ← tsum_mul_left]
  congr 1
  funext k
  have hz2 : 0 ≤ z / 2 := by positivity
  have h1 : (z / 2) ^ (μ + 2 * (k : ℝ)) = (z / 2) ^ μ * ((z / 2) ^ 2) ^ k := by
    rcases hz2.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by positivity), Real.zero_rpow hμ.ne', zero_mul]
    · rw [Real.rpow_add h, Real.rpow_mul hz2, Real.rpow_natCast, Real.rpow_two]
  rw [besselTerm, modifiedBesselTerm, profileTerm, h1, neg_pow ((z / 2) ^ 2)]
  ring

end HearingTetrahedra.Wave.LocalModel
