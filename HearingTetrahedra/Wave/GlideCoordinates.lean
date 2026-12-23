import HearingTetrahedra.Wave.GlideQuadratic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Physical glide coordinates

We differentiate the profile before removing its carrier and then
make an exact change of variables on a fixed interval. No derivative of an
asymptotic remainder is involved. The change of variables is far from the
singular endpoints of the square root.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.GlideCoordinates

/-- The height in the physical angular coordinate. -/
def height (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- The integrand before removal of the carrier. -/
def wave (L k x : ℝ) : ℂ :=
  Complex.exp (I * ((k * L * height x : ℝ) : ℂ)) * (Rigidity.glideWeight x : ℂ)

/-- The frequency derivative of the integrand, with the length factor exposed. -/
def slope (L k x : ℝ) : ℂ := (I * (L : ℂ)) * ((height x : ℂ) * wave L k x)

private lemma height_le (x : ℝ) : height x ≤ 1 := by
  unfold height
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one, by nlinarith [sq_nonneg x]⟩

private lemma wave_cont (L k : ℝ) : Continuous (wave L k) := by
  have hw := (Rigidity.glideWeight_smooth 1).continuous
  unfold wave height
  fun_prop

private lemma slope_cont (L k : ℝ) : Continuous (slope L k) := by
  have hw := wave_cont L k
  unfold slope height
  fun_prop

private lemma wave_norm (L k x : ℝ) : ‖wave L k x‖ = ‖Rigidity.glideWeight x‖ := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private lemma wave_deriv (L k x : ℝ) : HasDerivAt (fun t => wave L t x) (slope L k x) k := by
  have hd := (((hasDerivAt_id k).mul_const L).mul_const (height x)).ofReal_comp
  have he := ((hd.const_mul I).cexp).mul_const ((Rigidity.glideWeight x : ℝ) : ℂ)
  exact he.congr_deriv (by
    simp only [slope, wave, id]
    push_cast
    ring)

/-- Differentiation under the physical integral. The integrable dominating
function is independent of frequency, even when the length is zero. -/
theorem waveIntegral_hasDerivAt (L k : ℝ) :
    HasDerivAt (fun t => ∫ x : ℝ, wave L t x) (∫ x : ℝ, slope L k x) k := by
  have hw : Integrable (fun x : ℝ => ‖Rigidity.glideWeight x‖) :=
    ((Rigidity.glideWeight_smooth 1).continuous.integrable_of_hasCompactSupport
      Rigidity.glideWeight_compact).norm
  have hi : Integrable (wave L k) := hw.mono' (wave_cont L k).aestronglyMeasurable
    (.of_forall fun x => (wave_norm L k x).le)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wave L) (F' := slope L) (s := Set.univ) (bound := fun x => ‖L‖ * ‖Rigidity.glideWeight x‖)
    (μ := volume) (x₀ := k) Filter.univ_mem
    (.of_forall fun t => (wave_cont L t).aestronglyMeasurable) hi
    (slope_cont L k).aestronglyMeasurable _ (hw.const_mul _) _).2
  · exact .of_forall fun x t _ => by
      have hh : ‖height x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ height x from Real.sqrt_nonneg _)]
        exact height_le x
      simp only [slope, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, wave_norm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) hh) (norm_nonneg _)
  · exact .of_forall fun x t _ => wave_deriv L t x

/-- The integrand after exact demodulation. -/
def reduced (L k x : ℝ) : ℂ :=
  Complex.exp (I * ((k * L * (height x - 1) : ℝ) : ℂ)) * (Rigidity.glideWeight x : ℂ)

private lemma mod_wave (L k x : ℝ) :
    Complex.exp (-(I * ((k*L : ℝ) : ℂ))) * wave L k x = reduced L k x := by
  unfold wave reduced
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The two amplitudes have different prefactors. The second term
is present because the profile differentiates a product by frequency. -/
theorem demodulated_eq (L k : ℝ) :
    Rigidity.demodulatedGlide L k =
      (((k * L : ℝ) : ℂ) * (∫ x : ℝ, (height x : ℂ) * reduced L k x) -
        I * (∫ x : ℝ, reduced L k x)) / (2 * (Real.pi : ℂ)) := by
  let M : ℂ := Complex.exp (-(I * ((k*L : ℝ) : ℂ)))
  have ha : (∫ x : ℝ, reduced L k x) = M * (∫ x : ℝ, wave L k x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => (mod_wave L k x).symm)
  have hb : (∫ x : ℝ, (height x : ℂ) * reduced L k x) =
      M * (∫ x : ℝ, (height x : ℂ) * wave L k x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by
      beta_reduce
      rw [← mod_wave L k x]
      ring
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) k := by
    simpa using (hasDerivAt_id k).ofReal_comp
  have hd := hid.mul (waveIntegral_hasDerivAt L k)
  unfold Rigidity.demodulatedGlide Rigidity.glideProfile
  change M * (-(I / (2 * (Real.pi : ℂ))) * deriv
    (fun t : ℝ => (t : ℂ) * ∫ x : ℝ, wave L t x) k) = _
  rw [show deriv (fun t : ℝ => (t : ℂ) * ∫ x : ℝ, wave L t x) k = _ from hd.deriv, ha, hb]
  simp only [slope, integral_const_mul, Complex.ofReal_mul, one_mul]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : 2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hp
  have he : I / (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) = I := div_mul_cancel₀ _ h2
  rw [eq_div_iff h2]
  generalize (∫ x : ℝ, wave L k x) = W
  generalize (∫ x : ℝ, (height x : ℂ) * wave L k x) = H
  linear_combination (-(M * (W + (k : ℂ) * (I * (L : ℂ) * H)))) * he -
    (M * (k : ℂ) * (L : ℂ) * H) * Complex.I_mul_I

/-- The physical coordinate as a function of the quadratic normal coordinate. -/
def coord (u : ℝ) : ℝ := u * Real.sqrt (1 - u ^ 2 / 4)

/-- Its positive Jacobian on the interval used for substitution. -/
def jac (u : ℝ) : ℝ := (1 - u ^ 2 / 2) / Real.sqrt (1 - u ^ 2 / 4)

private lemma sq_le {u : ℝ} (hu : |u| ≤ 1) : u^2 ≤ 1 := by
  have h := abs_le.mp hu
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1 + u by linarith [h.1])]

/-- The square-root height becomes an exact quadratic, without a Taylor error. -/
theorem height_coord {u : ℝ} (hu : |u| ≤ 1) : height (coord u) = 1 - u ^ 2 / 2 := by
  have h := sq_le hu
  have hpos : 0 ≤ 1 - u^2/4 := by linarith
  unfold height coord
  calc
    _ = Real.sqrt ((1 - u^2/2)^2) := by
      congr 1
      rw [mul_pow, Real.sq_sqrt hpos]
      ring
    _ = _ := Real.sqrt_sq (by linarith)

/-- The exact derivative of the coordinate map, including at the endpoints. -/
theorem coord_hasDerivAt {u : ℝ} (hu : |u| ≤ 1) : HasDerivAt coord (jac u) u := by
  have hp : 0 < 1 - u^2/4 := by linarith [sq_le hu]
  have hd : HasDerivAt (fun y : ℝ => 1 - y^2/4) (-u/2) u := by
    exact ((hasDerivAt_const u (1 : ℝ)).sub (((hasDerivAt_id u).pow 2).div_const 4)).congr_deriv
      (by simp only [id]; norm_num; ring)
  refine ((hasDerivAt_id u).mul (hd.sqrt hp.ne')).congr_deriv ?_
  have hs := Real.sq_sqrt hp.le
  have h0 := (Real.sqrt_pos.2 hp).ne'
  simp only [id, jac]
  generalize Real.sqrt (1 - u ^ 2 / 4) = s at hs h0 ⊢
  field_simp
  nlinarith [hs]

private lemma endpoint : (1/2 : ℝ) < coord 1 := by
  unfold coord
  rw [one_mul]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma weight_zero {x : ℝ} (h : 1/2 ≤ |x|) : Rigidity.glideWeight x = 0 := by
  apply Rigidity.glideBump.zero_of_le_dist
  simpa [Rigidity.glideBump, Real.dist_eq] using h

/-- Substitution for any continuous physical amplitude supported on the active
half-radius. Its values outside the interval cannot contribute. -/
theorem chart_integral (g : ℝ → ℂ) (hg : Continuous g)
    (hs : ∀ x, 1/2 ≤ |x| → g x = 0) :
    (∫ x : ℝ, g x) = ∫ u in (-1 : ℝ)..1, (jac u : ℂ) * g (coord u) := by
  have hend : coord (-1) = -coord 1 := by norm_num [coord]
  have hsup : Function.support g ⊆ Set.Ioc (coord (-1)) (coord 1) := by
    intro x hx
    have hlt : |x| < 1/2 := lt_of_not_ge (fun h => hx (hs x h))
    rw [abs_lt] at hlt
    rw [hend]
    exact ⟨by linarith [endpoint, hlt.1], by linarith [endpoint, hlt.2]⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup]
  have hu {u : ℝ} (h : u ∈ Set.uIcc (-1 : ℝ) 1) : |u| ≤ 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
    exact abs_le.mpr h
  have hj : ContinuousOn jac (Set.uIcc (-1 : ℝ) 1) := by
    intro u hu'
    have hp : 0 < 1-u^2/4 := by linarith [sq_le (hu hu')]
    unfold jac
    exact ((continuous_const.sub ((continuous_id.pow 2).div_const 2)).continuousAt.div
      ((continuous_const.sub ((continuous_id.pow 2).div_const 4)).sqrt.continuousAt)
      (Real.sqrt_pos.2 hp).ne').continuousWithinAt
  simpa only [Function.comp_apply, Complex.real_smul] using
    (intervalIntegral.integral_deriv_smul_comp (fun _ h => coord_hasDerivAt (hu h)) hj hg).symm

/-- The zeroth and height-weighted profiles share the same quadratic phase. -/
theorem reduced_chart (L k : ℝ) (p : ℝ → ℂ) (hp : Continuous p) :
    (∫ x : ℝ, p x * reduced L k x) =
      ∫ u in (-1 : ℝ)..1, (jac u : ℂ) * p (coord u) *
        (Complex.exp (I * ((-(k*L)*u^2/2 : ℝ) : ℂ)) * (Rigidity.glideWeight (coord u) : ℂ)) := by
  have hc : Continuous (fun x : ℝ => p x * reduced L k x) := by
    have hw := (Rigidity.glideWeight_smooth 1).continuous
    unfold reduced height
    fun_prop
  rw [chart_integral _ hc (fun x hx => by simp [reduced, weight_zero hx])]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
  have h : k * L * (height (coord u) - 1) = -(k*L)*u^2/2 := by
    rw [height_coord (abs_le.mpr hu)]
    ring
  unfold reduced
  beta_reduce
  rw [h]
  ring

end HearingTetrahedra.Wave.GlideCoordinates
