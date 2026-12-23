import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation of the azimuth during the passage of an edge

Let `φ` be the azimuth of a ray in a wedge of opening `π / ν` and let the unfolded ray turn by
the angle `σ` about the edge. The functions `cos (ν φ)` and `± sin (ν φ)` rotate with the angle
`ν σ`. Eliminating the second function gives an identity between the two values of `cos (ν φ)`
and the total turn.
-/

noncomputable section

open Set

namespace HearingTetrahedra.Wave.OrbitCover

/-- Functions that rotate into each other satisfy the law of cosines, and the scalar product of
the two end values is the cosine of the angle. -/
theorem rotation_identity {c s σ σ' : ℝ → ℝ} {ν a b : ℝ} (hab : a ≤ b)
    (hσ : ∀ u ∈ Icc a b, HasDerivAt σ (σ' u) u)
    (hc : ∀ u ∈ Icc a b, HasDerivAt c (ν * σ' u * s u) u)
    (hs : ∀ u ∈ Icc a b, HasDerivAt s (-(ν * σ' u * c u)) u)
    (h1 : c a ^ 2 + s a ^ 2 = 1) :
    c a ^ 2 + c b ^ 2 - 2 * c a * c b * Real.cos (ν * (σ b - σ a)) =
      Real.sin (ν * (σ b - σ a)) ^ 2 ∧
    c a * c b + s a * s b = Real.cos (ν * (σ b - σ a)) := by
  have hcos (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun t => Real.cos (ν * σ t)) (-Real.sin (ν * σ u) * (ν * σ' u)) u :=
    ((hσ u hu).const_mul ν).cos
  have hsin (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun t => Real.sin (ν * σ t)) (Real.cos (ν * σ u) * (ν * σ' u)) u :=
    ((hσ u hu).const_mul ν).sin
  have hP (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt
      (fun t => c t * Real.cos (ν * σ t) - s t * Real.sin (ν * σ t)) 0 u :=
    (((hc u hu).fun_mul (hcos u hu)).fun_sub ((hs u hu).fun_mul (hsin u hu))).congr_deriv (by ring)
  have hQ (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt
      (fun t => c t * Real.sin (ν * σ t) + s t * Real.cos (ν * σ t)) 0 u :=
    (((hc u hu).fun_mul (hsin u hu)).fun_add ((hs u hu).fun_mul (hcos u hu))).congr_deriv (by ring)
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have e1 := constant_of_has_deriv_right_zero
    (fun u hu => (hP u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hP u (Ico_subset_Icc_self hu)).hasDerivWithinAt) b hb
  have e2 := constant_of_has_deriv_right_zero
    (fun u hu => (hQ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hQ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) b hb
  have t1 := Real.sin_sq_add_cos_sq (ν * σ a)
  have t2 := Real.sin_sq_add_cos_sq (ν * σ b)
  have e3 : c b = c a * Real.cos (ν * (σ b - σ a)) + s a * Real.sin (ν * (σ b - σ a)) := by
    rw [mul_sub, Real.cos_sub, Real.sin_sub]
    linear_combination (-c b) * t2 + Real.cos (ν * σ b) * e1 + Real.sin (ν * σ b) * e2
  have e4 : s b = s a * Real.cos (ν * (σ b - σ a)) - c a * Real.sin (ν * (σ b - σ a)) := by
    rw [mul_sub, Real.cos_sub, Real.sin_sub]
    linear_combination (-s b) * t2 - Real.sin (ν * σ b) * e1 + Real.cos (ν * σ b) * e2
  have t3 := Real.sin_sq_add_cos_sq (ν * (σ b - σ a))
  rw [e4, e3]
  constructor
  · linear_combination (Real.sin (ν * (σ b - σ a)) ^ 2) * h1 - c a ^ 2 * t3
  · linear_combination (Real.cos (ν * (σ b - σ a))) * h1

end HearingTetrahedra.Wave.OrbitCover
