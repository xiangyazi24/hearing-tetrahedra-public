import HearingTetrahedra.Wave.WedgeFrontKernel.FrontKernelTheorem

/-!
# Odd extension of a wedge across one of its faces

The odd-face factor, in the form used by the front kernel. The wedge of opening `β` is one half
of the wedge of opening `2β`, the face `arg = 0` of the first going to the middle plane
`arg = β` of the second. The Dirichlet kernel of the wedge of opening `β` is the difference of
the kernel of the double wedge at a point and at its mirror image in the middle plane. On the
face of the small wedge the reference azimuth is interior in the double wedge.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The rotation by `β` about the edge. -/
def foldTurn (β : ℝ) (x : Point) : Point :=
  !₂[x 0 * Real.cos β - x 1 * Real.sin β, x 0 * Real.sin β + x 1 * Real.cos β, x 2]

/-- The reflection in the face `arg = 0` followed by the rotation by `β`. -/
def foldMirror (β : ℝ) (x : Point) : Point := foldTurn β !₂[x 0, -x 1, x 2]

/-- The rotation is continuous. -/
theorem continuous_foldTurn (β : ℝ) : Continuous (foldTurn β) := by
  unfold foldTurn
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The mirrored rotation is continuous. -/
theorem continuous_foldMirror (β : ℝ) : Continuous (foldMirror β) := by
  refine (continuous_foldTurn β).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- A point of the face is fixed by the mirror. -/
theorem foldMirror_of_face (β : ℝ) {x : Point} (h : x 1 = 0) : foldMirror β x = foldTurn β x := by
  simp [foldMirror, foldTurn, h]

/-- The axial coordinate is unchanged by the rotation. -/
theorem foldTurn_axial (β : ℝ) (x : Point) : foldTurn β x 2 = x 2 := by
  simp [foldTurn]

/-- The axial coordinate is unchanged by the mirrored rotation. -/
theorem foldMirror_axial (β : ℝ) (x : Point) : foldMirror β x 2 = x 2 := by
  simp [foldMirror, foldTurn]

/-- The plane part turns by `β`. -/
theorem planePart_foldTurn (β : ℝ) (x : Point) :
    planePart (foldTurn β x) = Complex.exp ((β : ℂ) * Complex.I) * planePart x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [planePart, foldTurn] <;> ring

/-- The plane part of the mirrored point is the conjugate turned by `β`. -/
theorem planePart_foldMirror (β : ℝ) (x : Point) :
    planePart (foldMirror β x) = Complex.exp ((β : ℂ) * Complex.I) * conj (planePart x) := by
  rw [foldMirror, planePart_foldTurn]
  congr 1
  apply Complex.ext <;> simp [planePart]

/-- The polar form of a point of the wedge. -/
theorem polar_of_wedge {β : ℝ} {x : Point} (hx : x ∈ wedgeSet β) :
    0 < ‖planePart x‖ ∧ planePart x =
      (‖planePart x‖ : ℂ) * Complex.exp ((Complex.arg (planePart x) : ℂ) * Complex.I) := by
  refine ⟨norm_pos_iff.mpr fun h => ?_, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have h1 : Complex.arg (planePart x) ∈ Ioo 0 β := hx
  rw [h, Complex.arg_zero] at h1
  exact lt_irrefl _ h1.1

/-- The argument and modulus of a point given in polar form. -/
private theorem polar_read {r a : ℝ} (hr : 0 < r) (ha : a ∈ Ioc (-Real.pi) Real.pi) {z : ℂ}
    (hz : z = (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) : ‖z‖ = r ∧ z.arg = a := by
  constructor
  · rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  · rw [hz, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ha

/-- The turned point of a wedge has the same radius and azimuth raised by `β`. -/
theorem foldTurn_polar {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point} (hx : x ∈ wedgeSet β) :
    ‖planePart (foldTurn β x)‖ = ‖planePart x‖ ∧
      Complex.arg (planePart (foldTurn β x)) = Complex.arg (planePart x) + β := by
  obtain ⟨h0, h1⟩ := polar_of_wedge hx
  have h2 : Complex.arg (planePart x) ∈ Ioo 0 β := hx
  refine polar_read h0 ⟨?_, ?_⟩ ?_
  · linarith [h2.1, hβ.1, Real.pi_pos]
  · linarith [h2.2, hβ.2]
  · rw [planePart_foldTurn]
    conv_lhs => rw [h1]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring

/-- The mirrored point of a wedge has the same radius and azimuth `β - arg`. -/
theorem foldMirror_polar {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point}
    (hx : x ∈ wedgeSet β) :
    ‖planePart (foldMirror β x)‖ = ‖planePart x‖ ∧
      Complex.arg (planePart (foldMirror β x)) = β - Complex.arg (planePart x) := by
  obtain ⟨h0, h1⟩ := polar_of_wedge hx
  have h2 : Complex.arg (planePart x) ∈ Ioo 0 β := hx
  refine polar_read h0 ⟨?_, ?_⟩ ?_
  · linarith [h2.2, Real.pi_pos]
  · linarith [h2.1, hβ.2, Real.pi_pos]
  · have h3 : conj (planePart x) = (‖planePart x‖ : ℂ) *
        Complex.exp (-(Complex.arg (planePart x) : ℂ) * Complex.I) := by
      conv_lhs => rw [h1]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      ring_nf
    rw [planePart_foldMirror, h3, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add,
      neg_mul]
    ring

/-- The turned point lies in the double wedge. -/
theorem foldTurn_mem {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point} (hx : x ∈ wedgeSet β) :
    foldTurn β x ∈ wedgeSet (2 * β) := by
  have h2 : Complex.arg (planePart x) ∈ Ioo 0 β := hx
  change Complex.arg (planePart (foldTurn β x)) ∈ Ioo 0 (2 * β)
  rw [(foldTurn_polar hβ hx).2]
  exact ⟨by linarith [h2.1, hβ.1], by linarith [h2.2]⟩

/-- The mirrored point lies in the double wedge. -/
theorem foldMirror_mem {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point} (hx : x ∈ wedgeSet β) :
    foldMirror β x ∈ wedgeSet (2 * β) := by
  have h2 : Complex.arg (planePart x) ∈ Ioo 0 β := hx
  change Complex.arg (planePart (foldMirror β x)) ∈ Ioo 0 (2 * β)
  rw [(foldMirror_polar hβ hx).2]
  exact ⟨by linarith [h2.2], by linarith [h2.1, hβ.1]⟩

/-- The value of a wedge mode inside the wedge. -/
private theorem wedgeMode_of_mem {β : ℝ} {x : Point} (hx : x ∈ wedgeSet β) (a : ModeIndex) :
    wedgeMode β a x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (wedgeFactor β a x : ℂ) *
      Complex.exp (Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ)) := by
  rw [wedgeMode, indicator_of_mem hx]

/-- The normalization of the double wedge. -/
private theorem sqrt_double (β : ℝ) :
    Real.sqrt (2 / (2 * β)) = (Real.sqrt 2)⁻¹ * Real.sqrt (2 / β) := by
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  congr 1
  ring

/-- An angular mode of even index takes equal values at the turned and the mirrored point. -/
theorem wedgeMode_double_even {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point}
    (hx : x ∈ wedgeSet β) (ξ : Point) (n : ℕ) :
    wedgeMode (2 * β) (ξ, 2 * n) (foldTurn β x) =
      wedgeMode (2 * β) (ξ, 2 * n) (foldMirror β x) := by
  rw [wedgeMode_of_mem (foldTurn_mem hβ hx), wedgeMode_of_mem (foldMirror_mem hβ hx),
    foldTurn_axial, foldMirror_axial]
  have h : wedgeFactor (2 * β) (ξ, 2 * n) (foldTurn β x) =
      wedgeFactor (2 * β) (ξ, 2 * n) (foldMirror β x) := by
    have hb := hβ.1.ne'
    set t := Complex.arg (planePart x)
    set m : ℝ := ((2 * n : ℕ) : ℝ) + 1 with hm
    have hc : Real.cos (m * (Real.pi / (2 * β)) * β) = 0 := by
      refine Real.cos_eq_zero_iff.mpr ⟨n, ?_⟩
      rw [hm]
      push_cast
      field_simp
    unfold wedgeFactor
    rw [(foldTurn_polar hβ hx).1, (foldTurn_polar hβ hx).2, (foldMirror_polar hβ hx).1,
      (foldMirror_polar hβ hx).2]
    simp only [← hm]
    rw [mul_add (m * (Real.pi / (2 * β))), mul_sub (m * (Real.pi / (2 * β))), add_comm,
      Real.sin_add, Real.sin_sub, hc]
    ring
  rw [h]

/-- The order of an odd angular mode of the double wedge. -/
private theorem order_double {β : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    (((2 * n + 1 : ℕ) : ℝ) + 1) * (Real.pi / (2 * β)) = ((n : ℝ) + 1) * (Real.pi / β) := by
  push_cast
  field_simp
  ring

/-- The phase of an odd angular mode at the middle plane. -/
private theorem order_middle {β : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    ((n : ℝ) + 1) * (Real.pi / β) * β = ((n + 1 : ℕ) : ℝ) * Real.pi := by
  push_cast
  field_simp

/-- An angular mode of odd index at the turned point is a mode of the small wedge. -/
theorem wedgeMode_double_turn {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point}
    (hx : x ∈ wedgeSet β) (ξ : Point) (n : ℕ) :
    wedgeMode (2 * β) (ξ, 2 * n + 1) (foldTurn β x) =
      (((-1) ^ (n + 1) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * wedgeMode β (ξ, n) x := by
  have h : wedgeFactor (2 * β) (ξ, 2 * n + 1) (foldTurn β x) =
      ((-1) ^ (n + 1) * (Real.sqrt 2)⁻¹) * wedgeFactor β (ξ, n) x := by
    unfold wedgeFactor
    rw [(foldTurn_polar hβ hx).1, (foldTurn_polar hβ hx).2]
    simp only [order_double hβ.1.ne', sqrt_double]
    rw [mul_add (((n : ℝ) + 1) * (Real.pi / β)), order_middle hβ.1.ne',
      Real.sin_add_nat_mul_pi]
    ring
  rw [wedgeMode_of_mem (foldTurn_mem hβ hx), wedgeMode_of_mem hx, foldTurn_axial, h]
  push_cast
  ring

/-- An angular mode of odd index is odd under the mirror. -/
theorem wedgeMode_double_mirror {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {x : Point}
    (hx : x ∈ wedgeSet β) (ξ : Point) (n : ℕ) :
    wedgeMode (2 * β) (ξ, 2 * n + 1) (foldMirror β x) =
      -((((-1) ^ (n + 1) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * wedgeMode β (ξ, n) x) := by
  have h : wedgeFactor (2 * β) (ξ, 2 * n + 1) (foldMirror β x) =
      -(((-1) ^ (n + 1) * (Real.sqrt 2)⁻¹) * wedgeFactor β (ξ, n) x) := by
    unfold wedgeFactor
    rw [(foldMirror_polar hβ hx).1, (foldMirror_polar hβ hx).2]
    simp only [order_double hβ.1.ne', sqrt_double]
    rw [mul_sub (((n : ℝ) + 1) * (Real.pi / β)), order_middle hβ.1.ne', sub_eq_neg_add,
      Real.sin_add_nat_mul_pi, Real.sin_neg]
    ring
  rw [wedgeMode_of_mem (foldMirror_mem hβ hx), wedgeMode_of_mem hx, foldMirror_axial, h]
  push_cast
  ring

end HearingTetrahedra.Wave.RowEvaluation
