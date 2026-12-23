import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The two-plane block away from optical boundaries

There are two distinct limits. The weighted two-wall crossing divided by
its window length tends to half the full-line record amplitude. The planar
kernel expression for the very same crossing tends to a wedge density
times the threshold Jacobian. Neither equality is valid for two
independent projections of Brownian motion.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Filter
open scoped Topology

/-- The angular factor left after subtracting the three direct images.
Both denominators must be nonzero in the strict optical window. -/
def wedgeDensity (nu phi psi : ℝ) : ℝ :=
  nu * sin (π*nu) * ((cos (nu*(phi+psi))-cos (π*nu))⁻¹ -
    (cos (nu*(phi-psi))-cos (π*nu))⁻¹)

/-- The Abel endpoint of the angular sine kernel. The nonvanishing
conditions are precisely what is used in taking this ordinary limit. -/
theorem angular_endpoint {a b : ℝ} (hp : 1-cos (a+b) ≠ 0)
    (hm : 1-cos (a-b) ≠ 0) (hd : cos b - cos a ≠ 0) :
    sin (a+b)/(1-cos (a+b)) + sin (a-b)/(1-cos (a-b)) =
      2*sin a/(cos b-cos a) := by
  have hn : sin (a+b)*(1-cos (a-b)) + sin (a-b)*(1-cos (a+b)) =
      2*sin a*(cos b-cos a) := by
    rw [sin_add, sin_sub, cos_add, cos_sub]
    linear_combination -2 * sin a * cos a * (sin_sq_add_cos_sq b)
  have hd' : (1-cos (a+b))*(1-cos (a-b)) = (cos b-cos a)^2 := by
    rw [cos_add, cos_sub]
    calc
      _ = 1-2*cos a*cos b+(cos a)^2*(cos b)^2-(sin a)^2*(sin b)^2 := by ring
      _ = _ := by
        have ha := sin_sq_add_cos_sq a
        have hb := sin_sq_add_cos_sq b
        rw [show sin a ^ 2 = 1-(cos a)^2 by linarith,
            show sin b ^ 2 = 1-(cos b)^2 by linarith]
        ring
  calc
    _ = (sin (a+b)*(1-cos (a-b)) + sin (a-b)*(1-cos (a+b))) /
        ((1-cos (a+b))*(1-cos (a-b))) := by field_simp [hp, hm]
    _ = _ := by rw [hn,hd']; field_simp [hd]

/-- The quadratic exponents in the kernel and in the endpoint change of
measure complete to one radial and two angular squares. -/
theorem saddle_exponent {N : ℝ} (hn : N ≠ 0) (r s c p q : ℝ) :
    (c*r*cos p+c*s*cos q)/2-c^2*N/4-(r+s)^2/(4*N) =
      -(r+s-c*N)^2/(4*N)-(c*r/2)*(1-cos p)-(c*s/2)*(1-cos q) := by
  field_simp
  ; ring

/-- The required local kernel input is uniform on a *closed* product of
strict optical windows. Its free images have already been removed. -/
def UniformCrossingAsymptotic (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (c nu : ℝ) (P Q : Set ℝ) : Prop :=
  ∀ e > (0:ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r ∈ Set.Icc (c*n/4) (3*c*n/4),
    ∀ s ∈ Set.Icc (c*n/4) (3*c*n/4), ∀ p ∈ P, ∀ q ∈ Q,
    |(4*π*n)*sqrt (π*r*s/n)*exp ((r+s)^2/(4*n))*K n r s p q -
      wedgeDensity nu p q| ≤ e

/-- The two evaluations of the same crossing determine the full-line
block. The hypotheses are statements about this crossing, not a value
assumed for the terminal block. -/
theorem two_plane_from_crossing {I : ℕ → ℝ} {H lam area nu phi psi : ℝ}
    (hpath : Tendsto (fun n : ℕ => I n/(n:ℝ)) atTop (𝓝 (H/2)))
    (hkern : Tendsto (fun n : ℕ => I n/(n:ℝ)) atTop
      (𝓝 (lam^2*area*wedgeDensity nu phi psi))) :
    H = 2*lam^2*area*wedgeDensity nu phi psi := by
  have := tendsto_nhds_unique hpath hkern
  linarith

end HearingTetrahedra.GermFormula.BlockAmplitude

