import HearingTetrahedra.Wave.LocalModel.HankelWeber
import HearingTetrahedra.Wave.LocalModel.HankelPoisson

/-!
# The Weber kernel on a compact positive annulus

Conjugating both radial test factors by the square root of the radius leaves
exactly a one-dimensional Gaussian and the normalized modified Bessel factor.
The latter approaches one uniformly when both radii are bounded below.
-/

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace HearingTetrahedra.Wave.LocalModel

open WedgeFront

/-- The Gaussian of mass one, with variance twice the time parameter. -/
def radialHeatGaussian (u x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * u)) / Real.sqrt (4 * Real.pi * u)

/-- After multiplication by the square root of the product of the radii,
Weber's kernel is the ordinary line Gaussian times the normalized amplitude. -/
theorem weber_annular_gaussian {v u r s : ℝ}
    (hv : 0 < v) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s) :
    Real.sqrt (r * s) *
        (∫ t in Ioi (0 : ℝ),
          Real.exp (-u * t ^ 2) * besselJ v (r * t) * besselJ v (s * t) * t) =
      radialHeatGaussian u (r - s) * besselIAmp v (r * s / (2 * u)) := by
  rw [weberIntegral hv hu hr hs]
  unfold radialHeatGaussian besselIAmp
  have hc : 0 < (4 * Real.pi * u) := by positivity
  have hd : 0 < (2 * Real.pi * (r * s / (2 * u))) := by positivity
  have hsqrt : Real.sqrt (r * s) * Real.sqrt (4 * Real.pi * u) =
      (2 * u) * Real.sqrt (2 * Real.pi * (r * s / (2 * u))) := by
    have hleft : 0 ≤ Real.sqrt (r * s) * Real.sqrt (4 * Real.pi * u) := by positivity
    have hright : 0 ≤ (2 * u) * Real.sqrt (2 * Real.pi * (r * s / (2 * u))) := by
      positivity
    have hsq : (Real.sqrt (r * s) * Real.sqrt (4 * Real.pi * u)) ^ 2 =
        ((2 * u) * Real.sqrt (2 * Real.pi * (r * s / (2 * u)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hr.le hs.le),
        Real.sq_sqrt hc.le, Real.sq_sqrt hd.le]
      field_simp [ne_of_gt hu]
      ring
    have heq : (Real.sqrt (r * s) * Real.sqrt (4 * Real.pi * u) -
        (2 * u) * Real.sqrt (2 * Real.pi * (r * s / (2 * u)))) *
        (Real.sqrt (r * s) * Real.sqrt (4 * Real.pi * u) +
        (2 * u) * Real.sqrt (2 * Real.pi * (r * s / (2 * u)))) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp heq with h | h
    · exact sub_eq_zero.mp h
    · linarith only [h, hleft, hright]
  have hexp : -(r - s) ^ 2 / (4 * u) + -(r * s / (2 * u)) =
      -(r ^ 2 + s ^ 2) / (4 * u) := by
    field_simp [ne_of_gt hu]
    ring
  calc
    _ = (Real.sqrt (r*s) / (2*u)) *
        (Real.exp (-(r^2+s^2)/(4*u)) * modifiedBesselI v (r*s/(2*u))) := by ring
    _ = (Real.sqrt (2*Real.pi*(r*s/(2*u))) / Real.sqrt (4*Real.pi*u)) *
        (Real.exp (-(r^2+s^2)/(4*u)) * modifiedBesselI v (r*s/(2*u))) := by
      rw [show Real.sqrt (r*s)/(2*u) =
        Real.sqrt (2*Real.pi*(r*s/(2*u)))/Real.sqrt (4*Real.pi*u) from
          (div_eq_div_iff (by positivity : (2*u) ≠ 0) (Real.sqrt_ne_zero'.2 hc)).2
            (by rw [mul_comm (Real.sqrt (2*Real.pi*(r*s/(2*u)))) (2*u)]; exact hsqrt)]
    _ = _ := by rw [← hexp, Real.exp_add]; ring

/-- The normalized Bessel factor tends uniformly to one away from radius zero.
No upper bound on the radii is needed for this factor alone. -/
theorem besselIAmp_uniform_of_radius_lower_bound {v a : ℝ}
    (hv : 0 < v) (ha : 0 < a) {eps : ℝ} (heps : 0 < eps) :
    ∃ delta > 0, ∀ u r s : ℝ, 0 < u → u < delta → a ≤ r → a ≤ s →
      |besselIAmp v (r * s / (2 * u)) - 1| < eps := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_besselIAmp hv) eps heps
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨a ^ 2 / (2 * B), by positivity, ?_⟩
  intro u r s hu hud hr hs
  have hprod : a ^ 2 ≤ r * s := by
    rw [pow_two]
    exact mul_le_mul hr hs ha.le (ha.le.trans hr)
  have hBd : B * (2 * u) ≤ r * s := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * B)).1 hud
    linarith only [h, hprod, show u * (2 * B) = B * (2 * u) by ring]
  have harg : M ≤ r * s / (2 * u) :=
    (le_max_left M 1).trans ((le_div_iff₀ (by positivity : 0 < 2*u)).2 hBd)
  simpa only [Real.dist_eq] using hM _ harg

end HearingTetrahedra.Wave.LocalModel
