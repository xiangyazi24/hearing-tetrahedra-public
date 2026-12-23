import HearingTetrahedra.GermFormula.PlanarShellKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The exact four-variable affine saddle transformation

These are the integration and normalization identities.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped Topology

/-- A positive affine substitution on the full real line, including its
Jacobian. It also holds for the totalized Bochner integral. -/
theorem integral_affine_weight (f : ℝ → ℝ) (a b : ℝ) (ha : 0<a) :
    (∫ x, a*f (a*x+b)) = ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => f (y+b)) a,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, integral_add_right_eq_self,
    ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Four iterated Lebesgue integrals in the radial and angular variables. -/
def nestedIntegral (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ r : ℝ, ∫ s : ℝ, ∫ p : ℝ, ∫ q : ℝ, f r s p q

/-- Shear the second radius by the first, then rescale the angular
coordinates by their own positive radial scales. -/
theorem nested_affine_rescale (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (a₁ a₂ : ℝ) (b₂ : ℝ → ℝ) (a₃ a₄ : ℝ → ℝ → ℝ) (b₃ b₄ : ℝ)
    (h₁ : 0<a₁) (h₂ : 0<a₂)
    (h₃ : ∀ r s, 0<a₃ r s) (h₄ : ∀ r s, 0<a₄ r s) :
    nestedIntegral f = ∫ l : ℝ, ∫ w : ℝ, ∫ x : ℝ, ∫ y : ℝ,
      let r := a₁*l
      let s := a₂*w+b₂ r
      (a₁*a₂*a₃ r s*a₄ r s)*f r s (a₃ r s*x+b₃) (a₄ r s*y+b₄) := by
  unfold nestedIntegral
  calc
    _ = ∫ l : ℝ, a₁ * ∫ s : ℝ, ∫ p : ℝ, ∫ q : ℝ, f (a₁*l) s p q := by
      simpa only [add_zero] using
        (integral_affine_weight (fun r => ∫ s : ℝ, ∫ p : ℝ, ∫ q : ℝ, f r s p q) a₁ 0 h₁).symm
    _ = ∫ l : ℝ, a₁ * ∫ w : ℝ, a₂ * ∫ p : ℝ, ∫ q : ℝ, f (a₁*l) (a₂*w+b₂ (a₁*l)) p q := by
      apply integral_congr_ae
      filter_upwards with l
      rw [integral_affine_weight (fun s => ∫ p : ℝ, ∫ q : ℝ, f (a₁*l) s p q) a₂ _ h₂]
    _ = ∫ l : ℝ, a₁ * ∫ w : ℝ, a₂ * ∫ x : ℝ,
        let r := a₁*l
        let s := a₂*w+b₂ r
        a₃ r s * ∫ q : ℝ, f r s (a₃ r s*x+b₃) q := by
      apply integral_congr_ae
      filter_upwards with l
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      dsimp only
      rw [integral_affine_weight (fun p => ∫ q : ℝ, f (a₁*l) (a₂*w+b₂ (a₁*l)) p q)
        _ b₃ (h₃ _ _)]
    _ = ∫ l : ℝ, a₁ * ∫ w : ℝ, a₂ * ∫ x : ℝ,
        let r := a₁*l
        let s := a₂*w+b₂ r
        a₃ r s * ∫ y : ℝ, a₄ r s * f r s (a₃ r s*x+b₃) (a₄ r s*y+b₄) := by
      apply integral_congr_ae
      filter_upwards with l
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      dsimp only
      rw [integral_affine_weight (fun q => f (a₁*l) (a₂*w+b₂ (a₁*l))
        (a₃ (a₁*l) (a₂*w+b₂ (a₁*l))*x+b₃) q) _ b₄ (h₄ _ _)]
    _ = _ := by
      simp only [← integral_const_mul, mul_assoc]

/-- A positive scale outside the radial cutoff is chosen arbitrarily; inside
the window this is exactly the square-root angular scale. -/
def safeAngularScale (c r : ℝ) : ℝ :=
  if 0<c*r then sqrt (c*r) else 1

/-- The arbitrary value outside the positive radial window keeps the
angular scale strictly positive. -/
theorem safeAngularScale_pos (c r : ℝ) : 0 < safeAngularScale c r := by
  unfold safeAngularScale
  split
  · positivity
  · norm_num

/-- On the positive radial window the safe scale is the physical
square-root scale. -/
theorem safeAngularScale_of_pos {c r : ℝ} (h : 0<c*r) :
    safeAngularScale c r = sqrt (c*r) := by simp [safeAngularScale,h]

/-- The exact simultaneous saddle prefactor: divide by duration after
multiplying by both polar Jacobians and all four affine Jacobians. -/
theorem simultaneous_saddle_factor {N r s c : ℝ}
    (hn : 0<N) (hr : 0<r) (hs : 0<s) (hc : 0<c) :
    (N*(2*sqrt N)*(2/sqrt (c*r))*(2/sqrt (c*s)))*(r*s)/N =
      (2/(c*(sqrt π)^3)) * ((4*π*N)*sqrt (π*r*s/N)) := by
  rw [sqrt_mul hc.le r,sqrt_mul hc.le s,
      sqrt_div (by positivity : 0≤π*r*s),sqrt_mul (mul_nonneg pi_pos.le hr.le) s,
      sqrt_mul pi_pos.le r]
  have alg (n₀ r₀ s₀ c₀ p₀ n r s c p : ℝ)
      (hn : n ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0)
      (en : n₀=n^2) (er : r₀=r^2) (es : s₀=s^2) (ec : c₀=c^2) (ep : p₀=p^2) :
      (n₀*(2*n)*(2/(c*r))*(2/(c*s)))*(r₀*s₀)/n₀ =
        (2/(c₀*p^3))*((4*p₀*n₀)*(p*r*s/n)) := by
    rw [en,er,es,ec,ep]
    field_simp [hn,hr,hs,hc,hp] ; ring
  exact alg _ _ _ _ _ _ _ _ _ _ (sqrt_pos.2 hn).ne' (sqrt_pos.2 hr).ne'
    (sqrt_pos.2 hs).ne' (sqrt_pos.2 hc).ne' (sqrt_pos.2 pi_pos).ne'
    (sq_sqrt hn.le).symm (sq_sqrt hr.le).symm (sq_sqrt hs.le).symm
    (sq_sqrt hc.le).symm (sq_sqrt pi_pos.le).symm

end HearingTetrahedra.GermFormula.BlockAmplitude
