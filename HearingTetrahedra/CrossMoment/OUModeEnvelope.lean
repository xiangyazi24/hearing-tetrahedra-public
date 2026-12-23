import HearingTetrahedra.CrossMoment.OUWedgeGrowth
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUModeEnvelope
open OUStopped OUPolynomial OUWedgeGenerator OUWedgeGrowth

private theorem cc : Continuous coord := by unfold coord; fun_prop
private theorem rr : Continuous radiusVar := by unfold radiusVar; fun_prop

/-- The signed mode is measurable on the whole plane, including its branch cut. -/
theorem mode_measurable {m : ℝ} (hm : 0 ≤ m) (j : ℕ) : Measurable (mode m j) := by
  have h : mode m j = fun x => ‖coord x‖^m * Real.sin ((coord x).arg*m) *
      (eigenpoly m j).eval (radiusVar x) := funext (mode_polar m j)
  rw [h]
  exact (((Real.continuous_rpow_const hm).comp cc.norm).measurable.mul
    (Real.continuous_sin.measurable.comp ((Complex.measurable_arg.comp cc.measurable).mul_const m))).mul
      (((eigenpoly m j).continuous.comp rr).measurable)

/-- Crossing the slit changes the sign of the angle on the negative ray,
but not the absolute sine. The origin is excluded. -/
private theorem abs_sine {z : ℂ} (hz : z ≠ 0) (m : ℝ) :
    |Real.sin (z.arg*m)| = |Real.sin (Real.arccos (z.re/‖z‖)*m)| := by
  by_cases hi : 0 ≤ z.im
  · rw [Complex.arg_of_im_nonneg_of_ne_zero hi hz]
  · rw [Complex.arg_of_im_neg (lt_of_not_ge hi),neg_mul,Real.sin_neg,abs_neg]

/-- In contrast to the signed mode, the absolute exit envelope is globally
continuous, also along a path outside the wedge. -/
theorem continuous_abs_mode {m : ℝ} (hm : 0 < m) (j : ℕ) :
    Continuous (fun x => |mode m j x|) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hrad := (Real.continuous_rpow_const hm.le).comp cc.norm
  have hp := (eigenpoly m j).continuous.comp rr
  by_cases hx : coord x = 0
  · have h0 : ‖coord x‖^m * |(eigenpoly m j).eval (radiusVar x)| = 0 := by
      simp [hx,Real.zero_rpow hm.ne']
    have hlim := (hrad.mul hp.abs).continuousAt (x:=x)
    rw [ContinuousAt] at hlim ⊢
    rw [apex_zero hm j hx,abs_zero]
    apply squeeze_zero (fun y => abs_nonneg _) (g:=fun y => ‖coord y‖^m * |(eigenpoly m j).eval (radiusVar y)|)
    · intro y
      rw [mode_polar,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.rpow_nonneg (norm_nonneg _) m)
    · have h' : Tendsto (fun y => ‖coord y‖^m * |(eigenpoly m j).eval (radiusVar y)|) (𝓝 x)
          (𝓝 (‖coord x‖^m * |(eigenpoly m j).eval (radiusVar x)|)) := hlim
      rw [h0] at h'; exact h'
  · let a := fun y : Plane => Real.arccos ((coord y).re / ‖coord y‖)
    have ha : ContinuousAt a x := Real.continuous_arccos.continuousAt.comp
      ((Complex.continuous_re.comp cc).continuousAt.div cc.norm.continuousAt (norm_ne_zero_iff.mpr hx))
    have he : (fun y => |mode m j y|) =ᶠ[𝓝 x]
        (fun y => ‖coord y‖^m * |Real.sin (a y*m)| * |(eigenpoly m j).eval (radiusVar y)|) := by
      filter_upwards [cc.continuousAt.eventually_ne hx] with y hy
      rw [mode_polar,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),abs_sine hy]
    exact (hrad.continuousAt.mul (Real.continuous_sin.continuousAt.comp (ha.mul continuousAt_const)).abs
      |>.mul hp.abs.continuousAt).congr_of_eventuallyEq he

/-- A single integer moment dominates the modes on every cutoff. -/
theorem polynomial_majorant {m : ℝ} (hm : 0 ≤ m) (j : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Plane, |mode m j x| ≤ C*(1+‖coord x‖)^p := by
  obtain ⟨k,hk⟩ := exists_nat_gt m
  let C := mass (eigenpoly m j)
  have hC : 0 ≤ C := mass_nonneg _
  refine ⟨k+2*j,C,hC,?_⟩
  intro x
  let r := ‖coord x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hbase : 1 ≤ 1+r := by linarith
  by_cases hs : r ≤ 1
  · have h := inner_bound hm j x (eps:=1) hs le_rfl
    have hu : 1 ≤ (1+r)^(k+2*j) := one_le_pow₀ hbase
    exact (by simpa [C] using h : |mode m j x| ≤ C).trans (by simpa using mul_le_mul_of_nonneg_left hu hC)
  · have hu : 1 ≤ r := (lt_of_not_ge hs).le
    have ha : r^m ≤ r^k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu hk.le
    have hb := outer_bound m j x hu
    calc |mode m j x| ≤ C*r^m*r^(2*j) := hb
         _ ≤ C*r^k*r^(2*j) := mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_left ha hC) (pow_nonneg hr _)
         _ = C*r^(k+2*j) := by rw [pow_add]; ring
         _ ≤ C*(1+r)^(k+2*j) := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ hr (by linarith) _) hC

end HearingTetrahedra.CrossMoment.OUModeEnvelope
