import HearingTetrahedra.Wave.RowEvaluation.RetracedDensity

/-! # The angular density of a matched two-mirror section
The two running values come from evenizing the signed angle, not from counting the two traversals. The raw aperture matching and any pole delta precede these equalities. -/
noncomputable section
open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
namespace HearingTetrahedra.Wave.RowEvaluation

/-- The projected tangent coordinate in the active-edge perpendicular plane. -/
def twoMirrorTangent (K : Key) (s φ : ℝ) : ℝ :=
  (Real.sqrt (1 - K.Q ^ 2) * Real.sqrt (1 - K.skew ^ 2) * Real.cos φ +
    s * K.skew * Real.sin φ) / (K.Q * Real.cos φ)

/-- Projection gives the running affine tangent chart. -/
theorem twoMirrorTangent_eq (K : Key) (s : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    twoMirrorTangent K s φ = K.c₀ + s * K.c₁ * Real.tan φ := by
  have hQ : 0 ≤ 1 - K.Q ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr K.Qle) (add_nonneg zero_le_one K.Qpos.le)]
  have hc := (Real.cos_pos_of_mem_Ioo hφ).ne'
  rw [twoMirrorTangent, Key.c₀, Key.c₁, Real.sqrt_mul hQ, Real.tan_eq_sin_div_cos]
  field_simp [K.Qpos.ne', hc]

/-- The signed evenized density after the angular pole has been resolved. -/
def twoMirrorAngularDensity (K : Key) (H φ : ℝ) : ℝ :=
  (angularKernel K.nu (2 * Real.arctan (twoMirrorTangent K 1 φ)) +
    angularKernel K.nu (2 * Real.arctan (twoMirrorTangent K (-1) φ))) / 2 - H

/-- The signed tangent may be used instead of its absolute value. -/
theorem waveVarying_twoMirror_sq (K : Key) (t : ℝ) :
    waveVaryingFn K (t ^ 2) =
      (K.wedge (K.c₀ + K.c₁ * t) + K.wedge (K.c₀ - K.c₁ * t)) / 2 := by
  simp only [waveVaryingFn, Real.sqrt_sq_eq_abs]
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    congr 1
    exact add_comm _ _

/-- The running arm minus the independent frozen value. -/
theorem twoMirrorAngularDensity_eq (K : Key) (H : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    twoMirrorAngularDensity K H φ = waveVaryingFn K (Real.tan φ ^ 2) - H := by
  rw [twoMirrorAngularDensity, angularKernel_arctan, angularKernel_arctan,
    twoMirrorTangent_eq K 1 hφ, twoMirrorTangent_eq K (-1) hφ, waveVarying_twoMirror_sq]
  simp only [one_mul, neg_mul, sub_eq_add_neg]

/-- Both exterior reflections occur on each directed traversal. -/
theorem twoMirrorCoeff {r : Row} (ho : r.owner = .c3) :
    r.coeff = 2 / (r.key.Q * r.key.skew) := by
  rw [Row.coeff, ho]
  norm_num [Slot.amplitude]

/-- The closing Jacobian and the orientation count give the physical coefficient. -/
theorem twoMirrorDensity_term {r : Row} (ho : r.owner = .c3) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    r.term waveVaryingFn waveOneFn (Real.tan φ ^ 2) =
      (2 / (r.key.Q * r.key.skew)) * twoMirrorAngularDensity r.key r.fixed.value φ := by
  rw [twoMirrorAngularDensity_eq r.key r.fixed.value hφ]
  simp only [Row.term, twoMirrorCoeff ho, Pi.smul_apply, Pi.sub_apply, waveOneFn, smul_eq_mul, mul_one]

end HearingTetrahedra.Wave.RowEvaluation
