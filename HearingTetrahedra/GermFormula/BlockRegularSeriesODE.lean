import HearingTetrahedra.GermFormula.BlockAngularNormalize
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The differential equation for the regular radial series

Factor off the fractional power before differentiating.  The remaining
entire series and its derivative have the same form, with adjacent
Gamma parameters.  The Gamma recurrence then gives the second equation
without termwise differentiation at the singular endpoint.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Filter Set
open scoped Topology

private def radTerm (m t : ℝ) (n : ℕ) : ℝ :=
  t^n / ((n.factorial : ℝ) * radialWeight m n)

private def radSum (m t : ℝ) : ℝ := ∑' n, radTerm m t n

private theorem weight_shift (m : ℝ) (n : ℕ) :
    radialWeight (m+1) n = radialWeight m (n+1) := by
  unfold radialWeight
  push_cast
  congr 1
  ring

private theorem weight_lower {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    radialWeight m 0 ≤ radialWeight m n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [radialWeight_step (by linarith : -1 < m)]
    exact ih.trans (le_mul_of_one_le_left (radialWeight_pos (by linarith) n).le
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

private theorem radTerm_bound {m t R : ℝ} (hm : 0 ≤ m) (ht : |t|≤R) (n : ℕ) :
    ‖radTerm m t n‖ ≤ (radialWeight m 0)⁻¹ * (R^n / (n.factorial : ℝ)) := by
  have h0 := radialWeight_pos (by linarith : -1 < m) 0
  have hn := radialWeight_pos (by linarith : -1 < m) n
  have hf : (0:ℝ) < n.factorial := by positivity
  unfold radTerm
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hn, abs_of_pos hf]
  calc
    _ ≤ R^n / ((n.factorial:ℝ) * radialWeight m n) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (mul_pos hf hn).le
    _ ≤ R^n / ((n.factorial:ℝ) * radialWeight m 0) :=
      div_le_div_of_nonneg_left (pow_nonneg ((abs_nonneg t).trans ht) _)
        (mul_pos hf h0) (mul_le_mul_of_nonneg_left (weight_lower hm n) hf.le)
    _ = _ := by field_simp [hf.ne',h0.ne']

private theorem expMajor_summable (m R : ℝ) :
    Summable (fun n : ℕ => (radialWeight m 0)⁻¹ * (R^n / (n.factorial : ℝ))) := by
  have h : HasSum (fun n : ℕ => R^n / (n.factorial : ℝ)) (exp R) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  exact h.summable.mul_left _

private theorem radTerm_summable {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    Summable (radTerm m t) :=
  Summable.of_norm_bounded (expMajor_summable m |t|) (radTerm_bound hm le_rfl)

private theorem term_succ_deriv {m : ℝ} (hm : 0 ≤ m) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun t => radTerm m t (n+1)) (radTerm (m+1) y n) y := by
  have h := (hasDerivAt_pow (n+1) y).div_const
    (((n+1).factorial : ℝ) * radialWeight m (n+1))
  refine HasDerivAt.congr_deriv (f := fun t => radTerm m t (n+1)) h ?_
  unfold radTerm
  rw [weight_shift, Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn, Nat.factorial_ne_zero, (radialWeight_pos (by linarith : -1 < m) (n+1)).ne']

private theorem radSum_deriv {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    HasDerivAt (radSum m) (radSum (m+1) x) x := by
  let R := |x|+1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have hs := radTerm_summable hm x
  have ht : ∀ n y, y∈Ioo (-R) R → ‖radTerm (m+1) y n‖ ≤
      (radialWeight (m+1) 0)⁻¹ * (R^n / (n.factorial : ℝ)) :=
    fun n y hy => radTerm_bound (by linarith) (abs_lt.mpr hy).le n
  have h := hasDerivAt_tsum_of_isPreconnected (expMajor_summable (m+1) R)
    isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n y _ => term_succ_deriv hm n y) ht hx
    ((summable_nat_add_iff 1).2 hs) hx
  have he : radSum m = fun t => radTerm m 0 0 + ∑' n, radTerm m t (n+1) := by
    funext t
    rw [radSum, (radTerm_summable hm t).tsum_eq_zero_add]
    simp [radTerm]
  rw [he]
  exact HasDerivAt.congr_deriv (f := fun t => radTerm m 0 0 + ∑' n, radTerm m t (n+1))
    ((hasDerivAt_const x (radTerm m 0 0)).add h) (by simp only [radSum, zero_add])

private theorem radSum_cont {m : ℝ} (hm : 0 ≤ m) : Continuous (radSum m) :=
  continuous_iff_continuousAt.mpr fun t => (radSum_deriv hm t).continuousAt

private theorem radSum_recur {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    radSum m t = (m+1)*radSum (m+1) t + t*radSum (m+1+1) t := by
  have h0 := radialWeight_pos (by linarith : -1 < m) 0
  have hzero : radTerm m t 0 = (m+1)*radTerm (m+1) t 0 := by
    unfold radTerm
    rw [weight_shift, radialWeight_step (by linarith : -1 < m)]
    simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul,Nat.cast_zero,zero_add]
    have hn : 0<1+m := by linarith
    field_simp [h0.ne',hn.ne']; ring
  have hterm (n : ℕ) :
      radTerm m t (n+1) = (m+1)*radTerm (m+1) t (n+1) + t*radTerm (m+1+1) t n := by
    have hW := radialWeight_pos (by linarith : -1 < m) (n+1)
    have hL : 0<(n:ℝ)+1+1+m := by positivity
    unfold radTerm
    rw [weight_shift (m+1) n,weight_shift m (n+1),
      radialWeight_step (by linarith : -1 < m) (n+1),Nat.factorial_succ,pow_succ]
    push_cast
    have hN : 0<(n:ℝ)+1 := by positivity
    field_simp [hN.ne',hW.ne',hL.ne',Nat.factorial_ne_zero]; ring
  have hs := radTerm_summable hm t
  have hs1 := radTerm_summable (m:=m+1) (by linarith) t
  have hs2 := radTerm_summable (m:=m+1+1) (by linarith) t
  unfold radSum
  rw [hs.tsum_eq_zero_add,hs1.tsum_eq_zero_add,hzero,mul_add,add_assoc]
  congr 1
  simp_rw [hterm]
  rw [(((summable_nat_add_iff 1).2 hs1).mul_left (m+1)).tsum_add (hs2.mul_left t),
    tsum_mul_left,tsum_mul_left]

private def weightedSum (b m x : ℝ) := (x/2)^b * radSum m ((x/2)^2)

private theorem weightedSum_deriv {m x : ℝ} (hm : 0 ≤ m) (hx : 0<x) (b : ℝ) :
    HasDerivAt (weightedSum b m)
      ((b/2)*weightedSum (b-1) m x + weightedSum (b+1) (m+1) x) x := by
  have hh : HasDerivAt (fun y:ℝ => y/2) (1/2) x := (hasDerivAt_id x).div_const _
  have hn : x/2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((Real.hasDerivAt_rpow_const (p:=b) (Or.inl hn)).comp x hh).mul
    ((radSum_deriv hm ((x/2)^2)).comp x ((hasDerivAt_pow 2 (x/2)).comp x hh))
  refine HasDerivAt.congr_deriv (f := weightedSum b m) h ?_
  simp only [weightedSum,Function.comp_def,Real.rpow_add_one hn]
  norm_num
  ring

private theorem weightedSum_cont {b m : ℝ} (hb : 0≤b) (hm : 0 ≤ m) :
    Continuous (weightedSum b m) := by
  have h0 : Continuous (fun x:ℝ => x/2) := by fun_prop
  exact ((Real.continuous_rpow_const hb).comp h0).mul ((radSum_cont hm).comp (h0.pow 2))

/-- Signed derivative of the positive Gamma-normalized radial series.
The expression is nonsingular at zero for orders greater than one. -/
def regularVelocity (m x : ℝ) : ℝ :=
  (m/2)*weightedSum (m-1) m x + weightedSum (m+1) (m+1) x

/-- The positive Gamma series, without an ODE input. -/
theorem regularCoefficient_modeEquation {m : ℝ} (hm : 0 ≤ m) :
    RadialModeEquation m (regularCoefficient m) (regularVelocity m) := by
  intro x hx
  have h1 := weightedSum_deriv hm hx m
  refine ⟨h1, ?_⟩
  have h := ((weightedSum_deriv hm hx (m-1)).const_mul (m/2)).add
    (weightedSum_deriv (m:=m+1) (by linarith) hx (m+1))
  have hn : x/2 ≠ 0 := ne_of_gt (by positivity)
  refine HasDerivAt.congr_deriv (f := regularVelocity m) h ?_
  symm
  change ((x^2+m^2)*weightedSum m m x - x*regularVelocity m x)/x^2 = _
  dsimp only [regularVelocity,weightedSum]
  simp only [sub_add_cancel,add_sub_cancel_right, Real.rpow_add_one hn,Real.rpow_sub_one hn]
  rw [radSum_recur hm ((x/2)^2)]
  field_simp [hx.ne',hn]; ring

/-- Strict positivity includes positivity of the zeroth term, not just
nonnegativity of all terms. -/
theorem regularCoefficient_pos {m x : ℝ} (hm : 0 ≤ m) (hx : 0<x) :
    0<regularCoefficient m x := by
  have t0 : 0 ≤ (x/2)^2 := sq_nonneg _
  have hW := radialWeight_pos (by linarith : -1 < m) 0
  have hterm (n:ℕ) : 0≤radTerm m ((x/2)^2) n := by
    have h := radialWeight_pos (by linarith : -1 < m) n
    unfold radTerm
    positivity
  change 0 < (x/2)^m * radSum m ((x/2)^2)
  apply mul_pos (rpow_pos_of_pos (by positivity) _)
  rw [radSum,(radTerm_summable hm ((x/2)^2)).tsum_eq_zero_add]
  exact add_pos_of_pos_of_nonneg (by simpa [radTerm] using (inv_pos.mpr hW))
    (tsum_nonneg fun n => hterm (n+1))

/-- Right-continuous zero endpoint values, including the velocity. -/
theorem regularCoefficient_endpoint {m : ℝ} (hm : 1 < m) :
    Tendsto (regularCoefficient m) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (regularVelocity m) (𝓝[>] 0) (𝓝 0) := by
  have hm0 : 0 ≤ m := by linarith
  have h : Continuous (regularCoefficient m) := weightedSum_cont hm0 hm0
  have hv : Continuous (regularVelocity m) :=
    (continuous_const.mul (weightedSum_cont (b:=m-1) (m:=m) (by linarith) hm0)).add
      (weightedSum_cont (b:=m+1) (m:=m+1) (by linarith) (by linarith))
  have hZ : regularCoefficient m 0 = 0 := by
    simp [regularCoefficient,Real.zero_rpow (by linarith : m ≠ 0)]
  have hV : regularVelocity m 0 = 0 := by
    simp [regularVelocity,weightedSum,Real.zero_rpow (by linarith : m-1 ≠ 0),
      Real.zero_rpow (by linarith : m+1 ≠ 0)]
  refine ⟨?_, ?_⟩
  · exact (h.tendsto' 0 0 hZ).mono_left nhdsWithin_le_nhds
  · exact (hv.tendsto' 0 0 hV).mono_left nhdsWithin_le_nhds

end HearingTetrahedra.GermFormula.BlockAmplitude
