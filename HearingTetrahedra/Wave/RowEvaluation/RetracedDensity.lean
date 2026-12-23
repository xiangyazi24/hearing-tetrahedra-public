import HearingTetrahedra.Wave.RowEvaluation.CircleRead
import HearingTetrahedra.Wave.RowEvaluation.FrontKernel
import HearingTetrahedra.Wave.RowEvaluation.SectionChart

/-!
# The front density of a retraced perpendicular

Rows with a half-turn closure. A section of the retraced ray is mapped by the half-turn to the
section at the opposite time. The phase of the wedge front at a point and its image is linear in
the position, with the frequency difference of the linear chart as coefficient. On the circle of
closed directions the phase is `L cos φ` and the density is the density of the row.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The length of the closed path in the two directions, cut at the distance `x₀` from the
edge. -/
def pathLength (x₀ L : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  radialCosine (d 0) (d 1) * x₀ + radialCosine (d 0) (d 2) * (L - x₀)

/-- The density of the retraced closure, with the longitudinal factors and the length. -/
def retracedDensity (ν φ₀ x₀ L : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  frontDensity ν φ₀ φ₀ d * pathLength x₀ L d / radialCosine (d 0) (d 2)

/-- The angular function is even. -/
theorem angularKernel_neg (ν s : ℝ) : angularKernel ν (-s) = angularKernel ν s := by
  simp only [angularKernel, mul_neg, Real.cos_neg]

/-- The angular function of a key in the tangent variable. -/
theorem angularKernel_arctan (K : Key) (t : ℝ) :
    angularKernel K.nu (2 * Real.arctan t) = K.wedge t := by
  rw [angularKernel, Key.wedge, Key.e, Key.den]
  congr 3
  ring

/-- On the circle of closed directions the radial components are `√(1 - u²)`. -/
theorem radialCosine_circle {σ c : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (u : ℝ) :
    radialCosine (c * u) (σ * u) = Real.sqrt (1 - u ^ 2) := by
  rw [radialCosine]
  congr 1
  linear_combination (-u ^ 2) * h

/-- The radial component is even in the angular component. -/
theorem radialCosine_neg (η g : ℝ) : radialCosine η (-g) = radialCosine η g := by
  simp [radialCosine]

/-- The chart on the circle of closed directions. -/
theorem sectionChart_zero (σ c u : ℝ) :
    sectionChart σ c (0, u) = ![c * u, -(σ * u), σ * u] := by
  funext i
  fin_cases i <;> simp [sectionChart]

/-- The length on the circle of closed directions. -/
theorem pathLength_circle {σ c : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (x₀ L u : ℝ) :
    pathLength x₀ L (sectionChart σ c (0, u)) = L * Real.sqrt (1 - u ^ 2) := by
  rw [sectionChart_zero, pathLength]
  simp only [Matrix.cons_val, radialCosine_neg, radialCosine_circle h]
  ring

/-- The density on the circle of closed directions is the density of the row. -/
theorem retracedDensity_circle {r : Row} {φ₀ : ℝ} (hφ : |φ₀| < Real.pi / 2)
    (hv : r.fixed.value = r.key.wedge (Real.tan φ₀)) {c : ℝ} (h : c ^ 2 + r.key.skew ^ 2 = 1)
    (x₀ L : ℝ) {u : ℝ} (hu : |u| < 1) :
    retracedDensity r.key.nu φ₀ x₀ L (sectionChart r.key.skew c (0, u)) =
      L * circleDensity r u := by
  have h1 : 0 < 1 - u ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one u).mpr hu
    linarith
  have h2 := (Real.sqrt_pos.mpr h1).ne'
  have hb := abs_lt.mp hφ
  have h3 : frontDensity r.key.nu φ₀ φ₀ (sectionChart r.key.skew c (0, u)) =
      circleDensity r u := by
    rw [sectionChart_zero, frontDensity]
    simp only [Matrix.cons_val, rayAzimuth, radialCosine_neg, radialCosine_circle h]
    have h4 : r.key.skew * u / Real.sqrt (1 - u ^ 2) = r.key.skew * circleTangent u := by
      rw [circleTangent, mul_div_assoc]
    rw [neg_div, Real.arctan_neg, h4, circleDensity, hv, ← angularKernel_arctan,
      ← angularKernel_arctan, Real.arctan_tan hb.1 hb.2]
    congr 1
    · rw [← angularKernel_neg]
      congr 1
      ring
    · congr 1
      ring
  rw [retracedDensity, h3, pathLength_circle h, sectionChart_zero]
  simp only [Matrix.cons_val, radialCosine_circle h]
  field_simp

/-- The chart is analytic. -/
theorem contDiff_sectionChart (σ c : ℝ) : ContDiff ℝ ω (sectionChart σ c) := by
  have h (j : Fin 2) : ContDiff ℝ ω fun z : Plane × ℝ => z.1 j :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp contDiff_fst
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact ((h 1).div_const _).add (contDiff_const.mul contDiff_snd)
  · exact ((h 0).neg.div_const _).sub (contDiff_const.mul contDiff_snd)
  · exact ((h 0).neg.div_const _).add (contDiff_const.mul contDiff_snd)

end HearingTetrahedra.Wave.RowEvaluation
