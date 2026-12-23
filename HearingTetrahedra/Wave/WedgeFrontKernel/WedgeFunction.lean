import HearingTetrahedra.Wave.RowEvaluation.FrontKernel
import HearingTetrahedra.Wave.WedgeFrontKernel.HyperbolicFront

/-!
# The regular wedge function on the real and the imaginary axis

The wedge function of a complex hyperbolic angle is even, and at an imaginary angle `i v` it is
the mean of the angular kernel at the two azimuths `s + v` and `s - v`. It is smooth away from
the optical azimuths.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The wedge function is even in the hyperbolic angle. -/
theorem hyperKernel_neg (ν s : ℝ) (w : ℂ) : hyperKernel ν s (-w) = hyperKernel ν s w := by
  unfold hyperKernel
  rw [mul_neg, Complex.cosh_neg]

/-- The cotangent form of a quotient of sines and cosines. -/
theorem sin_div_cos_sub {X Y : ℝ} (h1 : Real.sin (X + Y) ≠ 0) (h2 : Real.sin (X - Y) ≠ 0) :
    Real.sin (2 * X) / (Real.cos (2 * Y) - Real.cos (2 * X)) =
      1 / 2 * (Real.cos (X + Y) / Real.sin (X + Y) + Real.cos (X - Y) / Real.sin (X - Y)) := by
  have h3 : Real.cos (2 * Y) - Real.cos (2 * X) = 2 * (Real.sin (X + Y) * Real.sin (X - Y)) := by
    have e1 : 2 * Y = (X + Y) - (X - Y) := by ring
    have e2 : 2 * X = (X + Y) + (X - Y) := by ring
    rw [e1, e2, Real.cos_sub (X + Y), Real.cos_add (X + Y)]
    ring
  have h4 : Real.sin (2 * X) = Real.sin (X + Y) * Real.cos (X - Y) +
      Real.cos (X + Y) * Real.sin (X - Y) := by
    rw [← Real.sin_add]
    congr 1
    ring
  rw [h3, h4]
  field_simp
  ring

/-- The angular kernel as a sum of two cotangents. -/
theorem angularKernel_eq_cot {ν s : ℝ} (h1 : Real.sin (ν * (Real.pi + s) / 2) ≠ 0)
    (h2 : Real.sin (ν * (Real.pi - s) / 2) ≠ 0) :
    angularKernel ν s = -(ν / (4 * Real.pi)) *
      (Real.cos (ν * (Real.pi + s) / 2) / Real.sin (ν * (Real.pi + s) / 2) +
        Real.cos (ν * (Real.pi - s) / 2) / Real.sin (ν * (Real.pi - s) / 2)) := by
  have hπ := Real.pi_ne_zero
  have h3 : Real.cos (ν * s) - Real.cos (Real.pi * ν) =
      2 * (Real.sin (ν * (Real.pi + s) / 2) * Real.sin (ν * (Real.pi - s) / 2)) := by
    have e1 : ν * s = ν * (Real.pi + s) / 2 - ν * (Real.pi - s) / 2 := by ring
    have e2 : Real.pi * ν = ν * (Real.pi + s) / 2 + ν * (Real.pi - s) / 2 := by ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  have h4 : Real.sin (Real.pi * ν) =
      Real.sin (ν * (Real.pi + s) / 2) * Real.cos (ν * (Real.pi - s) / 2) +
        Real.cos (ν * (Real.pi + s) / 2) * Real.sin (ν * (Real.pi - s) / 2) := by
    rw [← Real.sin_add]
    congr 1
    ring
  rw [angularKernel, h3, h4]
  generalize Real.sin (ν * (Real.pi + s) / 2) = a at *
  generalize Real.sin (ν * (Real.pi - s) / 2) = b at *
  field_simp
  ring

/-- An azimuth is regular if it is not optical. -/
def RegularAzimuth (ν s : ℝ) : Prop := Real.cos (ν * s) ≠ Real.cos (Real.pi * ν)

/-- The half angles of a regular azimuth have nonzero sines. -/
theorem RegularAzimuth.sin_ne_zero {ν s : ℝ} (h : RegularAzimuth ν s) :
    Real.sin (ν * (Real.pi + s) / 2) ≠ 0 ∧ Real.sin (ν * (Real.pi - s) / 2) ≠ 0 := by
  have h3 : Real.cos (ν * s) - Real.cos (Real.pi * ν) =
      2 * (Real.sin (ν * (Real.pi + s) / 2) * Real.sin (ν * (Real.pi - s) / 2)) := by
    have e1 : ν * s = ν * (Real.pi + s) / 2 - ν * (Real.pi - s) / 2 := by ring
    have e2 : Real.pi * ν = ν * (Real.pi + s) / 2 + ν * (Real.pi - s) / 2 := by ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  constructor <;> intro h0 <;> rw [h0] at h3 <;> exact h (by linarith)

/-- At a regular azimuth the two angles of the wedge function are not multiples of a full
turn. -/
theorem RegularAzimuth.one_sub_cos_pos {ν s : ℝ} (h : RegularAzimuth ν s) :
    0 < 1 - Real.cos (ν * (Real.pi + s)) ∧ 0 < 1 - Real.cos (ν * (Real.pi - s)) := by
  obtain ⟨h1, h2⟩ := h.sin_ne_zero
  have h3 (y : ℝ) (hy : Real.sin (y / 2) ≠ 0) : 0 < 1 - Real.cos y := by
    have h4 : 1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
      have h5 : y = 2 * (y / 2) := by ring
      conv_lhs => rw [h5]
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (y / 2)]
      ring
    rw [h4]
    positivity
  exact ⟨h3 _ h1, h3 _ h2⟩

/-- The wedge function at an imaginary angle is a mean of angular kernels. -/
theorem hyperKernel_imaginary {ν s v : ℝ} (h1 : RegularAzimuth ν (s + v))
    (h2 : RegularAzimuth ν (s - v)) : hyperKernel ν s (v * Complex.I) =
      ((1 / 2 * (angularKernel ν (s + v) + angularKernel ν (s - v)) : ℝ) : ℂ) := by
  obtain ⟨a1, a2⟩ := h1.sin_ne_zero
  obtain ⟨b1, b2⟩ := h2.sin_ne_zero
  have e1 : ν * (Real.pi + (s + v)) / 2 = ν * (Real.pi + s) / 2 + ν * v / 2 := by ring
  have e2 : ν * (Real.pi - (s + v)) / 2 = ν * (Real.pi - s) / 2 - ν * v / 2 := by ring
  have e3 : ν * (Real.pi + (s - v)) / 2 = ν * (Real.pi + s) / 2 - ν * v / 2 := by ring
  have e4 : ν * (Real.pi - (s - v)) / 2 = ν * (Real.pi - s) / 2 + ν * v / 2 := by ring
  have k1 := sin_div_cos_sub (X := ν * (Real.pi + s) / 2) (Y := ν * v / 2) (e1 ▸ a1) (e3 ▸ b1)
  have k2 := sin_div_cos_sub (X := ν * (Real.pi - s) / 2) (Y := ν * v / 2) (e4 ▸ b2) (e2 ▸ a2)
  have hh (z : ℝ) : 2 * (z / 2) = z := by ring
  rw [hh, hh] at k1 k2
  rw [angularKernel_eq_cot a1 a2, angularKernel_eq_cot b1 b2, e1, e2, e3, e4]
  have hc : Complex.cosh (ν * (v * Complex.I)) = ((Real.cos (ν * v) : ℝ) : ℂ) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.cosh_mul_I, Complex.ofReal_cos]
  rw [hyperKernel, hc]
  have hr : -((ν : ℂ) / (4 * (Real.pi : ℂ))) * (((Real.sin (ν * (Real.pi + s)) : ℝ) : ℂ) /
      (((Real.cos (ν * v) : ℝ) : ℂ) - ((Real.cos (ν * (Real.pi + s)) : ℝ) : ℂ)) +
      ((Real.sin (ν * (Real.pi - s)) : ℝ) : ℂ) / (((Real.cos (ν * v) : ℝ) : ℂ) -
        ((Real.cos (ν * (Real.pi - s)) : ℝ) : ℂ))) =
      ((-(ν / (4 * Real.pi)) * (Real.sin (ν * (Real.pi + s)) /
        (Real.cos (ν * v) - Real.cos (ν * (Real.pi + s))) + Real.sin (ν * (Real.pi - s)) /
          (Real.cos (ν * v) - Real.cos (ν * (Real.pi - s)))) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_ofNat]
  rw [hr, k1, k2]
  congr 1
  ring

/-- The denominators of the wedge function. -/
def hyperDomain (ν : ℝ) : Set (ℝ × ℂ) :=
  {z | Complex.cosh (ν * z.2) - Real.cos (ν * (Real.pi + z.1)) ≠ 0 ∧
    Complex.cosh (ν * z.2) - Real.cos (ν * (Real.pi - z.1)) ≠ 0}

/-- The wedge function is regular on an open set. -/
theorem isOpen_hyperDomain (ν : ℝ) : IsOpen (hyperDomain ν) :=
  (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

/-- The wedge function is smooth where its denominators do not vanish. -/
theorem contDiffOn_hyperKernel (ν : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℂ => hyperKernel ν z.1 z.2) (hyperDomain ν) := by
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℂ => Complex.cosh (ν * z.2) := by
    simp only [Complex.cosh]
    exact ((contDiff_const.mul contDiff_snd).cexp.add
      (contDiff_const.mul contDiff_snd).neg.cexp).mul contDiff_const
  have hs1 : ContDiff ℝ ∞ fun z : ℝ × ℂ => ((Real.sin (ν * (Real.pi + z.1)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.add contDiff_fst)))
  have hs2 : ContDiff ℝ ∞ fun z : ℝ × ℂ => ((Real.sin (ν * (Real.pi - z.1)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst)))
  have hc1 : ContDiff ℝ ∞ fun z : ℝ × ℂ => ((Real.cos (ν * (Real.pi + z.1)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.add contDiff_fst)))
  have hc2 : ContDiff ℝ ∞ fun z : ℝ × ℂ => ((Real.cos (ν * (Real.pi - z.1)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst)))
  unfold hyperKernel
  simp only [div_eq_mul_inv _ (Complex.cosh _ - _)]
  exact contDiffOn_const.mul ((hs1.contDiffOn.mul
    ((hc.sub hc1).contDiffOn.inv fun z hz => hz.1)).add (hs2.contDiffOn.mul
      ((hc.sub hc2).contDiffOn.inv fun z hz => hz.2)))

/-- Real hyperbolic angles are regular at a regular azimuth. -/
theorem RegularAzimuth.mem_hyperDomain {ν s : ℝ} (h : RegularAzimuth ν s) (u : ℝ) :
    (s, (u : ℂ)) ∈ hyperDomain ν := by
  obtain ⟨h1, h2⟩ := h.one_sub_cos_pos
  have h3 := Real.one_le_cosh (ν * u)
  constructor <;>
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sub] <;>
    exact Complex.ofReal_ne_zero.mpr (by linarith)

/-- The regular azimuths are an open set. -/
theorem isOpen_regularAzimuth (ν : ℝ) : IsOpen {s | RegularAzimuth ν s} :=
  isOpen_ne_fun (by fun_prop) continuous_const

/-- The angular kernel is smooth at the regular azimuths. -/
theorem contDiffOn_angularKernel (ν : ℝ) :
    ContDiffOn ℝ ∞ (angularKernel ν) {s | RegularAzimuth ν s} := by
  unfold angularKernel
  exact contDiffOn_const.div ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
    contDiff_const).contDiffOn fun s hs => sub_ne_zero.mpr hs

end HearingTetrahedra.Wave.WedgeFrontKernel
