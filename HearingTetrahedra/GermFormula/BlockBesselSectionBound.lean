import HearingTetrahedra.GermFormula.BlockAngularMajorant
import HearingTetrahedra.GermFormula.BlockEndpointSections
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The explicit off-diagonal Bessel section belongs to L² sectionwise

In x = r²/2 and y = s²/2 the relative Gaussian is
exp(-a²(x+y)/b), where a is the contraction and b=1-a². A moving
Gamma interval of radius z gives geometric decay in angular index. The
remaining exponential is absorbed by the negative quadratic in sqrt y. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Real Set Filter ProbabilityTheory
open CrossMoment
open OUProductDensity OUHalfStepTrace OUPolynomial
open scoped BigOperators ENNReal Topology

/-- The sine series with Bessel coefficients of the orders that are multiples of `nu`. -/
def regularSineSum (nu z p q : ℝ) :=
  ∑' k : ℕ, regularCoefficient (((k:ℝ)+1)*nu) z *
    sin (((k:ℝ)+1)*nu*p) * sin (((k:ℝ)+1)*nu*q)

/-- The signed angular sum, bounded uniformly over both phases. -/
theorem regularSineSum_bound {nu z : ℝ} (hν : 1≤nu) (hz : 0<z) (p q : ℝ) :
    ‖regularSineSum nu z p q‖ ≤ 2*exp (1+5*z/4) := by
  let C := exp (1+5*z/4)
  let f := fun k : ℕ => regularCoefficient (((k:ℝ)+1)*nu) z *
    sin (((k:ℝ)+1)*nu*p) * sin (((k:ℝ)+1)*nu*q)
  have hgeom : Summable (fun k : ℕ => ((1/2:ℝ)^k)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have leg (k : ℕ) : ‖f k‖ ≤ C*(1/2:ℝ)^k := by
    let m : ℝ := ((k:ℝ)+1)*nu
    have hk : (k:ℝ) ≤ m := by dsimp [m]; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    have hm := (Nat.cast_nonneg (α:=ℝ) k).trans hk
    obtain ⟨hs,h⟩ := regularCoefficient_bound hm hz hz
    have he : z+1+z^2/(4*z)=1+5*z/4 := by field_simp;ring
    have he' : z/(2*z) = 1/2 := by field_simp
    rw [he,he'] at h
    change ‖regularCoefficient m z * sin _ * sin _‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hs]
    calc
      _ ≤ regularCoefficient m z * |sin (m*p)| :=
        mul_le_of_le_one_right (mul_nonneg hs (abs_nonneg _)) (abs_sin_le_one _)
      _ ≤ regularCoefficient m z := mul_le_of_le_one_right hs (abs_sin_le_one _)
      _ ≤ C*(1/2:ℝ)^m := h
      _ ≤ C*(1/2:ℝ)^k := by
        have hv := rpow_le_rpow_of_exponent_ge (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) hk
        exact mul_le_mul_of_nonneg_left (by simpa using hv) (exp_pos _).le
  have habs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) leg (hgeom.mul_left C)
  calc
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' k : ℕ, C*(1/2:ℝ)^k := habs.tsum_le_tsum leg (hgeom.mul_left C)
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)]
      norm_num [C]
      ring

/-- The Bessel section relative to the unnormalized Gaussian wedge measure. -/
def regularOUSection (th a b : ℝ) (z : PolarPoint × PolarPoint) : ℝ :=
  let x := z.1.1
  let y := z.2.1
  (2/(th*b))*exp (-(a^2*(x+y))/b) *
    regularSineSum (π/th) (2*a*sqrt x*sqrt y/b) z.1.2 z.2.2

/-- The explicit Bessel section is jointly measurable. -/
theorem measurable_regularOUSection (th a b : ℝ) : Measurable (regularOUSection th a b) := by
  unfold regularOUSection regularSineSum regularCoefficient
  fun_prop (disch := norm_num)

/-- Completing the square makes the whole section bounded for each fixed
positive starting radius; a bound uniform as time tends to infinity is
neither asserted nor needed. -/
theorem regularOUSection_bound {th a b : ℝ} (hth : 0<th) (hπ : th<π)
    (ha : 0<a) (hb : 0<b) (p q : PolarPoint) (hp : 0<p.1) (hq : 0<q.1) :
    ‖regularOUSection th a b (p,q)‖ ≤ (4/(th*b))*exp (1+4*p.1/b) := by
  let z := 2*a*sqrt p.1*sqrt q.1/b
  let v := -(a^2*(p.1+q.1))/b
  have hz : 0<z := by dsimp [z]; positivity
  have hnu : 1≤π/th := (one_le_div hth).mpr hπ.le
  have hcross : (5/2:ℝ)*a*sqrt p.1*sqrt q.1 ≤ a^2*q.1+4*p.1 := by
    have h := sq_nonneg (a*sqrt q.1-2*sqrt p.1)
    have hp' := sq_sqrt hp.le
    have hq' := sq_sqrt hq.le
    nlinarith [mul_nonneg (mul_nonneg ha.le (sqrt_nonneg p.1)) (sqrt_nonneg q.1),
      congrArg (fun r:ℝ => a^2*r) hq']
  have hphase : v+(1+5*z/4) ≤ 1+4*p.1/b := by
    have e : v+(1+5*z/4)=1+((5/2:ℝ)*a*sqrt p.1*sqrt q.1-a^2*(p.1+q.1))/b := by
      dsimp only [v,z]
      ring
    have h : (5/2:ℝ)*a*sqrt p.1*sqrt q.1-a^2*(p.1+q.1) ≤ 4*p.1 := by
      nlinarith [mul_nonneg (sq_nonneg a) hp.le]
    rw [e]
    linarith [div_le_div_of_nonneg_right h hb.le]
  calc
    _ = (2/(th*b))*exp v*‖regularSineSum (π/th) z p.2 q.2‖ := by
      change ‖(2/(th*b))*exp v*regularSineSum (π/th) z p.2 q.2‖ = _
      rw [norm_mul,Real.norm_of_nonneg (by positivity)]
    _ ≤ (2/(th*b))*exp v*(2*exp (1+5*z/4)) := mul_le_mul_of_nonneg_left
      (regularSineSum_bound hnu hz _ _) (by positivity)
    _ = (4/(th*b))*exp (v+(1+5*z/4)) := by rw [exp_add v];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hphase) (by positivity)

/-- Almost every point of the wedge has positive radius. -/
theorem wedgeMeasure_radial_pos (th : ℝ) : ∀ᵐ p ∂wedgeMeasure th, 0<p.1 := by
  have hp : ∀ᵐ p ∂polarArea th, p∈OUPhysicalTransport.strip th := by
    have eqn : polarArea th = volume.restrict (OUPhysicalTransport.strip th) := by
      unfold polarArea angle OUPhysicalTransport.strip
      rw [Measure.prod_restrict]; rfl
    rw [eqn]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
  exact (show wedgeMeasure th ≪ polarArea th by
    rw [wedgeMeasure_eq_density]; exact withDensity_absolutelyContinuous _ _).ae_le
      (hp.mono fun _ h => h.1)

/-- The Bessel series is square integrable, as the uniqueness of sections requires. -/
theorem regularOUSection_memLp {th a b : ℝ} (hth : 0<th) (hπ : th<π)
    (ha : 0<a) (hb : 0<b) :
    ∀ᵐ p ∂wedgeMeasure th, MemLp (fun q => regularOUSection th a b (p,q)) 2 (wedgeMeasure th) := by
  have : IsFiniteMeasure (gammaWeight 0) := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).mp
    simpa using gammaWeight_exp (m:=0) (t:=0) (by norm_num) (by norm_num)
  have : IsFiniteMeasure (angle th) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  filter_upwards [wedgeMeasure_radial_pos th] with p hp
  apply MemLp.of_bound ((measurable_regularOUSection th a b).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable ((4/(th*b))*exp (1+4*p.1/b))
  exact (wedgeMeasure_radial_pos th).mono (fun q hq => regularOUSection_bound hth hπ ha hb p q hp hq)

end HearingTetrahedra.GermFormula.BlockAmplitude
