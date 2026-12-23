import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic

/-! # The signed single-face subtraction
`slopeIntegral A lam` is oriented, covering negative cotangents without a new branch.
`faceValue` is the scalar result of Cartesian Gaussian integration at one
face; the spectral trace and the two-dimensional Fubini step are separate. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace HearingTetrahedra.CrossMoment.FaceSubtraction

def slopeIntegral (A lam : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..A, 1 / (1 + lam * (1 + z^2))

def faceValue (A lam : ℝ) : ℝ :=
  1 / (16 * Real.sqrt (lam * (1+lam))) - slopeIntegral A lam / (8 * Real.pi)

theorem slope_error (A : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    |slopeIntegral A lam - A| ≤ (lam * (1+A^2)) * |A| := by
  have hf : Continuous (fun z : ℝ ↦ 1 / (1 + lam*(1+z^2))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro z
    positivity
  have hb (z : ℝ) (hz : z ∈ Set.uIoc (0:ℝ) A) :
      ‖1 / (1+lam*(1+z^2)) - 1‖ ≤ lam*(1+A^2) := by
    have hzsq : z^2 ≤ A^2 := by
      rcases le_total 0 A with hA | hA
      · rw [Set.uIoc_of_le hA] at hz
        exact pow_le_pow_left₀ hz.1.le hz.2 2
      · rw [Set.uIoc_of_ge hA] at hz
        have h := pow_le_pow_left₀ (neg_nonneg.mpr hz.2) (neg_le_neg hz.1.le) 2
        nlinarith only [h]
    have hu : 0 ≤ lam*(1+z^2) := by positivity
    have hd : 0 < 1+lam*(1+z^2) := by positivity
    have hr : 1/(1+lam*(1+z^2))-1 = -(lam*(1+z^2)/(1+lam*(1+z^2))) := by
      field_simp [hd.ne']; ring
    rw [Real.norm_eq_abs,hr,abs_neg,abs_of_nonneg (div_nonneg hu hd.le)]
    exact (div_le_self hu (by linarith only [hu])).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hzsq]) hlam)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 A) intervalIntegrable_const,
      intervalIntegral.integral_const] at h
  simpa [slopeIntegral,Real.norm_eq_abs] using h

theorem slope_tendsto (A : ℝ) : Tendsto (slopeIntegral A) (𝓝[>] 0) (𝓝 A) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t*(1+A^2)*|A|) 0 := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ t*(1+A^2)*|A|) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ t*(1+A^2)*|A|) (𝓝[>] 0) (𝓝 (0*(1+A^2)*|A|)) :=
      hc.continuousWithinAt
    simpa only [zero_mul] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with t ht hb
  change 0 < t at ht
  simpa only [Real.dist_eq] using (slope_error A ht.le).trans_lt hb

private def regularTerm (lam : ℝ) : ℝ :=
  -Real.sqrt lam / (16 * Real.sqrt (1+lam) * (1+Real.sqrt (1+lam)))

private lemma regular_at_zero : ContinuousAt regularTerm 0 := by
  unfold regularTerm
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  norm_num

private lemma regular_eq {lam : ℝ} (hlam : 0 < lam) :
    1/(16*Real.sqrt (lam*(1+lam))) - 1/(16*Real.sqrt lam) = regularTerm lam := by
  let u := Real.sqrt lam
  let v := Real.sqrt (1+lam)
  have hu : 0 < u := Real.sqrt_pos.2 hlam
  have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hu2 : u^2 = lam := Real.sq_sqrt hlam.le
  have hv2 : v^2 = 1+lam := Real.sq_sqrt (by linarith)
  have hv1 : 0 < 1+v := by linarith
  have hr : 1-v = -u^2/(1+v) := by
    apply (eq_div_iff hv1.ne').2
    nlinarith only [hu2,hv2]
  rw [Real.sqrt_mul hlam.le]
  change 1/(16*(u*v))-1/(16*u) = -u/(16*v*(1+v))
  calc
    _ = (1-v)/(16*u*v) := by field_simp [hu.ne',hv.ne']
    _ = _ := by rw [hr]; field_simp [hu.ne',hv.ne',hv1.ne']

theorem face_tendsto (A : ℝ) :
    Tendsto (fun lam ↦ faceValue A lam - 1/(16*Real.sqrt lam))
      (𝓝[>] 0) (𝓝 (-A/(8*Real.pi))) := by
  have h0 : regularTerm 0 = 0 := by norm_num [regularTerm]
  have hreg : Tendsto regularTerm (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto regularTerm (𝓝[>] 0) (𝓝 (regularTerm 0)) :=
      regular_at_zero.continuousWithinAt
    rwa [h0] at h
  have h := hreg.sub ((slope_tendsto A).div_const (8*Real.pi))
  simp only [zero_sub, ← neg_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  change 0 < lam at hlam
  rw [← regular_eq hlam]
  unfold faceValue
  ring

end HearingTetrahedra.CrossMoment.FaceSubtraction
