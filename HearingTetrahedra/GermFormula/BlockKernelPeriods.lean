import HearingTetrahedra.GermFormula.BlockOpticalGuard
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Finite angular image periods and exact optical index sets -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory

/-- Any contributing direct image in a strict window is the unshifted one. -/
theorem difference_image_indices {th v : ℝ} (ht : 0 < th) (ht' : th < π)
    (hv : |v| < 2*th-π) (k : ℤ) :
    |v-2*(k:ℝ)*th| < π ↔ k=0 := by
  obtain ⟨vl,vu⟩ := abs_lt.mp hv
  constructor
  · intro H
    obtain ⟨hl,hu⟩ := abs_lt.mp H
    rcases lt_trichotomy k 0 with hk|hk|hk
    · have hki : k ≤ -1 := by omega
      have hkr : (k:ℝ) ≤ -1 := by exact_mod_cast hki
      nlinarith [mul_le_mul_of_nonneg_right hkr ht.le]
    · exact hk
    · have hki : 1 ≤ k := by omega
      have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hki
      nlinarith [mul_le_mul_of_nonneg_right hkr ht.le]
  · rintro rfl
    simpa using (show |v| < π by linarith)

/-- The reflected images in a strict window consist exactly of the two
single-wall images. The statement includes negative image indices. -/
theorem sum_image_indices {th v : ℝ} (ht : π < 2*th) (hv : 0 < v)
    (hv' : v < π) (hopp : 2*th-v < π) (k : ℤ) :
    |v-2*(k:ℝ)*th| < π ↔ k=0 ∨ k=1 := by
  have ht₀ : 0 < th := by linarith [pi_pos]
  constructor
  · intro H
    obtain ⟨hl,hu⟩ := abs_lt.mp H
    by_contra neg
    push Not at neg
    rcases lt_or_ge k 0 with hk|hk
    · have hk' : k ≤ -1 := by omega
      have hkr : (k:ℝ) ≤ -1 := by exact_mod_cast hk'
      nlinarith [mul_le_mul_of_nonneg_right hkr ht₀.le]
    · have hk' : 2 ≤ k := by omega
      have hkr : 2 ≤ (k:ℝ) := by exact_mod_cast hk'
      nlinarith [mul_le_mul_of_nonneg_right hkr ht₀.le]
  · rintro (rfl|rfl)
    · simpa [abs_of_pos hv] using hv'
    · rw [Int.cast_one,mul_one,abs_lt]
      exact ⟨by linarith,by linarith⟩

/-- A compactly supported function need only be periodized over these
three cells in the angular window of an obtuse wedge. -/
def threeCell (th : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x-2*th)+f x+f (x+2*th)

/-- Fold the three adjacent cells against a periodic test. This
is an ordinary change of variables, not a distributional Poisson formula.
The starting point p may be anywhere between the wedge walls. -/
theorem threeCell_integral (th p : ℝ) (ht : π < 2*th) (hp : 0 ≤ p) (hp' : p ≤ th)
    {f g : ℝ → ℝ} (hg : Function.Periodic g (2*th))
    (H : Integrable (fun x => f x*g x))
    (S : Function.support (fun x => f x*g x) ⊆ Ioc (-π) π) :
    (∫ x in p-th..p+th, threeCell th f x*g x) =
      ∫ x in -π..π, f x*g x := by
  let F := fun x : ℝ => f x*g x
  let l := p-th
  let r := p+th
  let d := 2*th
  have hr₀ : r-d=l := by dsimp [l,r,d]; ring
  have hl₁ : l+d=r := by dsimp [l,r,d]; ring
  have hm (x : ℝ) : g (x-d)=g x := by
    simpa [d] using (hg (x-d)).symm
  have eqn (x : ℝ) : threeCell th f x*g x = F (x-d)+F x+F (x+d) := by
    simp only [threeCell,F,hm,show g (x+d)=g x from hg x,d]; ring
  have hL : IntervalIntegrable (fun x => F (x-d)) volume l r := by
    simpa only [sub_add_cancel] using (H.intervalIntegrable (a:=l-d) (b:=r-d)).comp_sub_right d
  have hR : IntervalIntegrable (fun x => F (x+d)) volume l r := by
    simpa only [add_sub_cancel_right] using (H.intervalIntegrable (a:=l+d) (b:=r+d)).comp_add_right d
  have hC : IntervalIntegrable F volume l r := H.intervalIntegrable
  change (∫ x in l..r, threeCell th f x*g x) = ∫ x in -π..π,F x
  simp_rw [eqn]
  rw [intervalIntegral.integral_add (hL.add hC) hR, intervalIntegral.integral_add hL hC,
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,hr₀,hl₁,
    intervalIntegral.integral_add_adjacent_intervals H.intervalIntegrable H.intervalIntegrable,
    intervalIntegral.integral_add_adjacent_intervals H.intervalIntegrable H.intervalIntegrable,
    intervalIntegral.integral_eq_integral_of_support_subset S,
    intervalIntegral.integral_eq_integral_of_support_subset]
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := S hx
  dsimp [l,r,d]; constructor <;> linarith

/-- Positive angular sine modes are admissible periodic tests after
translating the center of the cell. -/
theorem translated_wedge_sine_periodic {th : ℝ} (hth : 0 < th) (p : ℝ) (k : ℕ) :
    Function.Periodic (fun x : ℝ => sin ((k*π/th)*(p-x))) (2*th) := by
  intro x
  beta_reduce
  rw [show (k*π/th)*(p-(x+2*th))=(k*π/th)*(p-x)-k*(2*π) by field_simp; ring,
      sin_sub_nat_mul_two_pi]

end HearingTetrahedra.GermFormula.BlockAmplitude
