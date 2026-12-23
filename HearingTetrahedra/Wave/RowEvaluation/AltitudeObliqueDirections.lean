import HearingTetrahedra.Wave.RowEvaluation.RetracedDensity

/-!
# Oblique directions of a developed section

The planar one-wedge development and the product apex have the same
transverse mismatch in raw wave-front variables. Their axial momentum
is centred at the component of the central ray along the active edge,
not at zero as in a retraced half-turn.
-/

noncomputable section

open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.RowEvaluation

private theorem obliqueCosine_pos {u : ℝ} (hu : |u| < 1) :
    0 < Real.sqrt (1-u^2) := by
  apply Real.sqrt_pos.2
  linarith [(sq_lt_one_iff_abs_lt_one u).2 hu]

/-- The in-wedge radial component on the matched circle includes Q. -/
theorem oblique_radialCosine_circle {a Q u : ℝ} (hQ : 0 < Q)
    (haQ : a^2+Q^2=1) (hu : |u| < 1) :
    radialCosine (a*Real.sqrt (1-u^2)) u = Q*Real.sqrt (1-u^2) := by
  let c := Real.sqrt (1-u^2)
  have hc : 0 < c := obliqueCosine_pos hu
  have hc2 : c^2 = 1-u^2 := by
    exact Real.sq_sqrt (by linarith [(sq_lt_one_iff_abs_lt_one u).2 hu])
  show radialCosine (a*c) u = Q*c
  unfold radialCosine
  rw [show 1-(a*c)^2-u^2 = Q^2*c^2 by linear_combination -hc2 - (c^2)*haQ,
    ← mul_pow, Real.sqrt_sq (mul_nonneg hQ.le hc.le)]

/-- For a regular frozen direction, the front density on the oblique
matched circle gives the running slope `1/Q` and the frozen value at the
original azimuth. At a pole this theorem is not used in place of sewing. -/
theorem oblique_frontDensity_circle (K : Key) {a Q u φ₀ : ℝ}
    (hQ : 0 < Q) (haQ : a^2+Q^2=1) (hu : |u| < 1) (hφ : |φ₀| < Real.pi/2) :
    frontDensity K.nu φ₀ φ₀ ![a*Real.sqrt (1-u^2), -u, u] =
      K.wedge ((1/Q)*circleTangent u) - K.wedge (Real.tan φ₀) := by
  have hR := oblique_radialCosine_circle hQ haQ hu
  have hb := abs_lt.mp hφ
  unfold frontDensity rayAzimuth
  simp only [Matrix.cons_val,radialCosine_neg,hR,neg_div,Real.arctan_neg]
  have he : u/(Q*Real.sqrt (1-u^2)) = (1/Q)*circleTangent u := by
    unfold circleTangent
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he, ← angularKernel_arctan, ← angularKernel_arctan, Real.arctan_tan hb.1 hb.2]
  congr 1
  · rw [← angularKernel_neg]
    congr 1
    ring
  · congr 1
    ring

end HearingTetrahedra.Wave.RowEvaluation
