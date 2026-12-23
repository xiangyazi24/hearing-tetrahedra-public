import HearingTetrahedra.EdgeHeat.Rectangle
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Negative powers on a rectangle

The terms of order at least two in a pole expansion have explicit
integer-power antiderivatives on every side of a rectangle. Their boundary
integrals therefore telescope to zero.
-/

noncomputable section

namespace HearingTetrahedra.EdgeHeat

open Complex MeasureTheory Real
open scoped Topology Interval

/-- The horizontal integral of a negative integer power away from its pole. -/
theorem integral_zpow_neg_horizontal (sigma0 sigma1 T : ℝ) (rho : ℂ) (n : ℤ)
    (hne : ∀ x : ℝ, (x : ℂ) + T * I - rho ≠ 0) (hn : 2 ≤ n) :
    ∫ x in sigma0..sigma1, ((x : ℂ) + T * I - rho) ^ (-n) =
      (((sigma1 : ℂ) + T * I - rho) ^ (1 - n) -
        ((sigma0 : ℂ) + T * I - rho) ^ (1 - n)) / (1 - n) := by
  let z : ℝ → ℂ := fun x => x + (T * I - rho)
  have hz : ∀ x, z x ≠ 0 := by
    intro x
    simpa only [z, sub_eq_add_neg, add_assoc] using hne x
  have hid (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hderiv (x : ℝ) : HasDerivAt (fun x => z x ^ (1 - n) / (1 - n)) (z x ^ (-n)) x := by
    have h := ((hasDerivAt_zpow (1 - n) (z x) (Or.inl (hz x))).comp x
      ((hid x).add_const (T * I - rho))).div_const (1 - n)
    have hq : ((1 - n : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 - n) ≠ 0 by omega)
    have he : ((1 - n : ℤ) : ℂ) * z x ^ (1 - n - 1) * 1 / (1 - n) = z x ^ (-n) := by
      rw [show 1 - n - 1 = -n by omega]
      push_cast at hq ⊢
      field_simp [hq]
    simpa only [Function.comp_apply] using h.congr_deriv he
  have hcont : Continuous (fun x => z x ^ (-n)) := by
    apply Continuous.zpow₀ (by fun_prop)
    intro x
    exact Or.inl (hz x)
  have h := intervalIntegral.integral_deriv_eq_sub' (a := sigma0) (b := sigma1)
    (fun x => z x ^ (1 - n) / (1 - n))
    (funext fun x => (hderiv x).deriv) (fun x _ => (hderiv x).differentiableAt) hcont.continuousOn
  rw [sub_div]
  simpa only [z, sub_eq_add_neg, add_assoc] using h

/-- The vertical integral of a negative integer power away from its pole. -/
theorem integral_zpow_neg_vertical (T0 T1 sigma : ℝ) (rho : ℂ) (n : ℤ)
    (hne : ∀ y : ℝ, (sigma : ℂ) + y * I - rho ≠ 0) (hn : 2 ≤ n) :
    ∫ y in T0..T1, ((sigma : ℂ) + y * I - rho) ^ (-n) =
      (((sigma : ℂ) + T1 * I - rho) ^ (1 - n) -
        ((sigma : ℂ) + T0 * I - rho) ^ (1 - n)) / ((1 - n) * I) := by
  let z : ℝ → ℂ := fun y => (sigma - rho) + y * I
  have hz : ∀ y, z y ≠ 0 := by
    intro y
    simpa only [z, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hne y
  have hid (y : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  have hderiv (y : ℝ) : HasDerivAt (fun y => z y ^ (1 - n) / ((1 - n) * I))
      (z y ^ (-n)) y := by
    have h := ((hasDerivAt_zpow (1 - n) (z y) (Or.inl (hz y))).comp y
      ((((hid y).mul_const I).const_add (sigma - rho)))).div_const ((1 - n) * I)
    have hq : ((1 - n : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 - n) ≠ 0 by omega)
    have he : ((1 - n : ℤ) : ℂ) * z y ^ (1 - n - 1) * (1 * I) / ((1 - n) * I) = z y ^ (-n) := by
      rw [show 1 - n - 1 = -n by omega]
      push_cast at hq ⊢
      field_simp [hq, Complex.I_ne_zero]
    simpa only [Function.comp_apply] using h.congr_deriv he
  have hcont : Continuous (fun y => z y ^ (-n)) := by
    apply Continuous.zpow₀ (by fun_prop)
    intro y
    exact Or.inl (hz y)
  have h := intervalIntegral.integral_deriv_eq_sub' (a := T0) (b := T1)
    (fun y => z y ^ (1 - n) / ((1 - n) * I))
    (funext fun y => (hderiv y).deriv) (fun y _ => (hderiv y).differentiableAt) hcont.continuousOn
  rw [sub_div]
  simpa only [z, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

/-- Every integer power is integrable on the sides of a rectangle around its pole. -/
theorem rectangleBoundaryIntegrable_zpow (sigma0 sigma1 T0 T1 : ℝ) (rho : ℂ) (n : ℤ)
    (hre0 : sigma0 < rho.re) (hre1 : rho.re < sigma1)
    (him0 : T0 < rho.im) (him1 : rho.im < T1) :
    RectangleBoundaryIntegrable sigma0 sigma1 T0 T1 (fun z => (z - rho) ^ n) := by
  have hne_h : ∀ (c : ℝ), c ≠ rho.im → ∀ x : ℝ, (x : ℂ) + c * I - rho ≠ 0 := by
    intro c hc x h
    apply hc
    have hi := congrArg Complex.im h
    simpa [sub_eq_zero] using hi
  have hne_v : ∀ (c : ℝ), c ≠ rho.re → ∀ y : ℝ, (c : ℂ) + y * I - rho ≠ 0 := by
    intro c hc y h
    apply hc
    have hr := congrArg Complex.re h
    simpa [sub_eq_zero] using hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Continuous.intervalIntegrable (μ := volume) (Continuous.zpow₀ (by fun_prop) n
      (fun x => Or.inl (hne_h T0 (ne_of_lt him0) x))) sigma0 sigma1
  · exact Continuous.intervalIntegrable (μ := volume) (Continuous.zpow₀ (by fun_prop) n
      (fun x => Or.inl (hne_h T1 (ne_of_gt him1) x))) sigma0 sigma1
  · exact Continuous.intervalIntegrable (μ := volume) (Continuous.zpow₀ (by fun_prop) n
      (fun y => Or.inl (hne_v sigma1 (ne_of_gt hre1) y))) T0 T1
  · exact Continuous.intervalIntegrable (μ := volume) (Continuous.zpow₀ (by fun_prop) n
      (fun y => Or.inl (hne_v sigma0 (ne_of_lt hre0) y))) T0 T1

/-- Negative integer powers have zero boundary integral around an interior pole. -/
theorem rectangleBoundary_zpow_neg (sigma0 sigma1 T0 T1 : ℝ) (rho : ℂ) (n : ℤ)
    (hre0 : sigma0 < rho.re) (hre1 : rho.re < sigma1)
    (him0 : T0 < rho.im) (him1 : rho.im < T1) (hn : 2 ≤ n) :
    rectangleBoundary sigma0 sigma1 T0 T1 (fun z => (z - rho) ^ (-n)) = 0 := by
  have hne_h : ∀ (c : ℝ), c ≠ rho.im → ∀ x : ℝ, (x : ℂ) + c * I - rho ≠ 0 := by
    intro c hc x h
    apply hc
    have hi := congrArg Complex.im h
    simpa [sub_eq_zero] using hi
  have hne_v : ∀ (c : ℝ), c ≠ rho.re → ∀ y : ℝ, (c : ℂ) + y * I - rho ≠ 0 := by
    intro c hc y h
    apply hc
    have hr := congrArg Complex.re h
    simpa [sub_eq_zero] using hr
  unfold rectangleBoundary
  rw [integral_zpow_neg_horizontal sigma0 sigma1 T0 rho n (hne_h T0 (ne_of_lt him0)) hn,
    integral_zpow_neg_horizontal sigma0 sigma1 T1 rho n (hne_h T1 (ne_of_gt him1)) hn,
    integral_zpow_neg_vertical T0 T1 sigma1 rho n (hne_v sigma1 (ne_of_gt hre1)) hn,
    integral_zpow_neg_vertical T0 T1 sigma0 rho n (hne_v sigma0 (ne_of_lt hre0)) hn]
  simp only [smul_eq_mul]
  have hq : (1 - (n : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 - n) ≠ 0 by omega)
  field_simp [hq, Complex.I_ne_zero]
  ring

end HearingTetrahedra.EdgeHeat
