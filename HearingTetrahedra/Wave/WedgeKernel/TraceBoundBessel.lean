import HearingTetrahedra.GermFormula.BlockAngularIdentity
import HearingTetrahedra.Wave.WedgeFront.BesselSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential-free modified Bessel bounds at large order

Two integrations by parts in the Schläfli formula give an inverse-square order
bound. A separate bound of the same formula by a uniform constant permits
interpolation to exponent `2 / 3`. This is the order decay used in the local
trace estimate for wedge modes.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open HearingTetrahedra.Wave.WedgeFront HearingTetrahedra.GermFormula.BlockAmplitude

namespace HearingTetrahedra.Wave.WedgeKernel

/-- The two normalizations of the modified Bessel series agree. -/
theorem modifiedBesselI_eq_regular {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    modifiedBesselI μ z = regularCoefficient μ z := by
  rw [modifiedBesselI, regularCoefficient, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [modifiedBesselTerm, bessel_radial_factor hμ hz,
    show z ^ 2 / 4 = (z / 2) ^ 2 by ring, radialWeight]
  ring

/-- The Schläfli integral of a modified Bessel function of order above one. -/
theorem schlaefli {μ z : ℝ} (hμ : 1 < μ) (hz : 0 < z) :
    Real.pi * modifiedBesselI μ z =
      (∫ v in (0 : ℝ)..Real.pi, Real.exp (z * Real.cos v) * Real.cos (μ * v)) -
        Real.sin (Real.pi * μ) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(z * Real.cosh u + μ * u)) := by
  rw [modifiedBesselI_eq_regular (by linarith) hz.le,
    ← blockAngularCoefficientIdentity μ z hμ hz]
  rfl

/-- The second derivative of the circular exponential. -/
def circularSecond (z v : ℝ) : ℝ :=
  (z ^ 2 * Real.sin v ^ 2 - z * Real.cos v) * Real.exp (z * Real.cos v)

/-- Two integrations by parts in the circular part. -/
theorem circular_parts {μ z : ℝ} (hμ : 0 < μ) :
    ∫ v in (0 : ℝ)..Real.pi, Real.exp (z * Real.cos v) * Real.cos (μ * v) =
      Real.exp (-z) * Real.sin (Real.pi * μ) / μ -
        (∫ v in (0 : ℝ)..Real.pi, circularSecond z v * Real.cos (μ * v)) / μ ^ 2 := by
  let P : ℝ → ℝ := fun v => Real.exp (z * Real.cos v) * Real.sin (μ * v) / μ -
    z * Real.sin v * Real.exp (z * Real.cos v) * Real.cos (μ * v) / μ ^ 2
  have hP (v : ℝ) : HasDerivAt P (Real.exp (z * Real.cos v) * Real.cos (μ * v) +
      circularSecond z v * Real.cos (μ * v) / μ ^ 2) v := by
    have h1 : HasDerivAt (fun v => Real.exp (z * Real.cos v))
        (Real.exp (z * Real.cos v) * (z * -Real.sin v)) v :=
      ((Real.hasDerivAt_cos v).const_mul z).exp
    have h0 : HasDerivAt (fun v : ℝ => μ * v) μ v := by
      simpa using (hasDerivAt_id v).const_mul μ
    have h2 := (h1.mul h0.sin).div_const μ
    have h3 := ((((Real.hasDerivAt_sin v).const_mul z).mul h1).mul h0.cos).div_const (μ ^ 2)
    refine (h2.sub h3).congr_deriv ?_
    simp only [circularSecond, Pi.mul_apply]
    field_simp
    ring
  have hc1 : Continuous fun v => Real.exp (z * Real.cos v) * Real.cos (μ * v) := by fun_prop
  have hc2 : Continuous fun v => circularSecond z v * Real.cos (μ * v) / μ ^ 2 := by
    unfold circularSecond
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun v _ => hP v) ((hc1.add hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_div] at h
  have hv : P Real.pi - P 0 = Real.exp (-z) * Real.sin (Real.pi * μ) / μ := by
    simp [P, mul_comm μ Real.pi]
  rw [hv] at h
  linarith

/-- One integration by parts in the hyperbolic part. -/
theorem hyperbolic_parts {μ z : ℝ} (hμ : 0 < μ) (hz : 0 < z) :
    ∃ e : ℝ, |e| ≤ 1 / μ ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-(z * Real.cosh u + μ * u)) =
        Real.exp (-z) / μ - e / μ := by
  let g : ℝ → ℝ := fun u => Real.exp (-(z * Real.cosh u + μ * u))
  let G : ℝ → ℝ := fun u => z * Real.sinh u * g u
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-μ * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0
  have hg : IntegrableOn g (Ioi 0) := angularHyperbolic_integrable hμ hz.le
  have hb : ∀ u ∈ Ioi (0 : ℝ), ‖G u‖ ≤ Real.exp (-μ * u) := by
    intro u hu
    have hs : 0 ≤ z * Real.sinh u := mul_nonneg hz.le (Real.sinh_nonneg_iff.mpr (le_of_lt hu))
    rw [Real.norm_of_nonneg (mul_nonneg hs (Real.exp_pos _).le)]
    have h1 : z * Real.sinh u ≤ Real.exp (z * Real.cosh u) := by
      have h2 := Real.add_one_le_exp (z * Real.cosh u)
      have h3 := mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh u).le hz.le
      linarith
    calc G u ≤ Real.exp (z * Real.cosh u) * g u :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-μ * u) := by
          simp only [g]
          rw [← Real.exp_add]
          congr 1
          ring
  have hG : IntegrableOn G (Ioi 0) := by
    refine hexp.mono' (by simp only [G, g]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hb u hu
  refine ⟨∫ u in Ioi (0 : ℝ), G u, ?_, ?_⟩
  · have h1 := norm_integral_le_of_norm_le hexp (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hb u hu)
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hμ)] at h1
    simpa using h1
  · have hd (u : ℝ) : HasDerivAt (fun u => -g u / μ) (g u + G u / μ) u := by
      have h0 : HasDerivAt (fun u : ℝ => μ * u) μ u := by
        simpa using (hasDerivAt_id u).const_mul μ
      have h1 : HasDerivAt (fun u => -(z * Real.cosh u + μ * u)) (-(z * Real.sinh u + μ)) u :=
        (((Real.hasDerivAt_cosh u).const_mul z).add h0).neg
      refine (h1.exp.neg.div_const μ).congr_deriv ?_
      simp only [G, g]
      field_simp
      ring
    have hlim : Tendsto (fun u => -g u / μ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun u : ℝ => Real.exp (-μ * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
      have h3 : Tendsto g atTop (𝓝 0) := by
        refine squeeze_zero (fun u => (Real.exp_pos _).le) (fun u => ?_) h2
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hz.le (Real.cosh_pos u).le]
      simpa using h3.neg.div_const μ
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => hd u)
      (hg.add (hG.div_const μ)) hlim
    rw [integral_add hg (hG.div_const μ), integral_div] at h
    simp only [g, Real.cosh_zero, mul_one, mul_zero, add_zero] at h ⊢
    linear_combination h

/-- The modified Bessel function is bounded by the inverse square of its order. -/
theorem modifiedBesselI_le {μ z : ℝ} (hμ : 1 < μ) (hz : 0 < z) :
    modifiedBesselI μ z ≤ (1 + z) ^ 2 * Real.exp z / μ ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have hπ := Real.pi_pos
  obtain ⟨e, he, h1⟩ := hyperbolic_parts hμ0 hz
  have h := schlaefli hμ hz
  rw [circular_parts hμ0, h1] at h
  let S := ∫ v in (0 : ℝ)..Real.pi, circularSecond z v * Real.cos (μ * v)
  have hS : |S| ≤ (z ^ 2 + z) * Real.exp z * Real.pi := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
      (f := fun v => circularSecond z v * Real.cos (μ * v)) (C := (z ^ 2 + z) * Real.exp z)
      (fun v _ => by
        rw [Real.norm_eq_abs, abs_mul, circularSecond, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h3 : |z ^ 2 * Real.sin v ^ 2 - z * Real.cos v| ≤ z ^ 2 + z := by
          have h4 := Real.sin_sq_le_one v
          have h5 := Real.neg_one_le_cos v
          have h6 := Real.cos_le_one v
          have h7 := sq_nonneg (Real.sin v)
          have h8 := sq_nonneg z
          rw [abs_le]
          constructor <;> nlinarith
        have h9 : Real.exp (z * Real.cos v) ≤ Real.exp z :=
          Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one v])
        calc _ ≤ |z ^ 2 * Real.sin v ^ 2 - z * Real.cos v| * Real.exp (z * Real.cos v) :=
              mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          _ ≤ _ := by gcongr)
    simpa [abs_of_pos hπ] using h2
  have hse : |Real.sin (Real.pi * μ) * e| ≤ 1 / μ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans he
  have h2 : Real.pi * modifiedBesselI μ z * μ ^ 2 =
      -S + Real.sin (Real.pi * μ) * e * μ := by
    rw [h]
    change (Real.exp (-z) * Real.sin (Real.pi * μ) / μ - S / μ ^ 2 - _) * μ ^ 2 = _
    field_simp
    ring
  have h3 : Real.sin (Real.pi * μ) * e * μ ≤ 1 := by
    have h4 := (le_abs_self _).trans hse
    rwa [le_div_iff₀ hμ0] at h4
  have h5 : -S ≤ (z ^ 2 + z) * Real.exp z * Real.pi := (neg_le_abs S).trans hS
  have h6 : 1 ≤ Real.exp z := Real.one_le_exp hz.le
  have h7 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [le_div_iff₀ (by positivity)]
  have h8 : Real.pi * (modifiedBesselI μ z * μ ^ 2) ≤
      Real.pi * ((1 + z) ^ 2 * Real.exp z) := by
    have h9 : 1 ≤ Real.pi * Real.exp z := one_le_mul_of_one_le_of_one_le h7 h6
    have h10 : 0 ≤ Real.pi * (z * Real.exp z) := by positivity
    nlinarith
  exact le_of_mul_le_mul_left h8 hπ

/-- The modified Bessel function with its exponential growth removed. -/
def modifiedBesselIAmp (μ z : ℝ) : ℝ := Real.exp (-z) * modifiedBesselI μ z

/-- The inverse-square order bound after removal of the exponential growth. -/
theorem modifiedBesselIAmp_le_quadratic {μ z : ℝ} (hμ : 1 < μ) (hz : 0 < z) :
    modifiedBesselIAmp μ z ≤ (1 + z) ^ 2 / μ ^ 2 := by
  unfold modifiedBesselIAmp
  calc
    _ ≤ Real.exp (-z) * ((1 + z) ^ 2 * Real.exp z / μ ^ 2) :=
      mul_le_mul_of_nonneg_left (modifiedBesselI_le hμ hz) (Real.exp_pos _).le
    _ = _ := by
      have hExp : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
      calc
        _ = (Real.exp (-z) * Real.exp z) * ((1 + z) ^ 2 / μ ^ 2) := by ring
        _ = _ := by rw [hExp, one_mul]

/-- Modified Bessel functions are nonnegative at nonnegative order and argument. -/
theorem modifiedBesselI_nonneg {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    0 ≤ modifiedBesselI μ z :=
  tsum_nonneg fun k => modifiedBesselTerm_nonneg (by linarith) hz k

/-- The exponential-free modified Bessel factor is nonnegative. -/
theorem modifiedBesselIAmp_nonneg {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 ≤ z) :
    0 ≤ modifiedBesselIAmp μ z :=
  mul_nonneg (Real.exp_pos _).le (modifiedBesselI_nonneg hμ hz)

/-- The Schläfli formula also gives a uniform bound by two. -/
theorem modifiedBesselIAmp_le_two {μ z : ℝ} (hμ : 1 < μ) (hz : 0 < z) :
    modifiedBesselIAmp μ z ≤ 2 := by
  have hμ0 : 0 < μ := by linarith
  have hπ := Real.pi_pos
  let A := ∫ v in (0 : ℝ)..Real.pi, Real.exp (z * Real.cos v) * Real.cos (μ * v)
  let B := ∫ u in Ioi (0 : ℝ), Real.exp (-(z * Real.cosh u + μ * u))
  have hA : |A| ≤ Real.pi * Real.exp z := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
      (f := fun v => Real.exp (z * Real.cos v) * Real.cos (μ * v)) (C := Real.exp z)
      (fun v _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp (z * Real.cos v) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
          _ ≤ Real.exp z := by
            rw [mul_one]
            exact Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one v]))
    simpa only [A, sub_zero, Real.norm_eq_abs, abs_of_pos hπ, abs_of_pos (Real.exp_pos _),
      mul_comm] using h
  have hB0 : 0 ≤ B := integral_nonneg fun _ => (Real.exp_pos _).le
  have hB : B ≤ 1 / μ := angularHyperbolic_bound hμ0 hz.le
  have htri : Real.pi * modifiedBesselI μ z ≤ Real.pi * Real.exp z + 1 / μ := by
    calc
      _ = A - Real.sin (Real.pi * μ) * B := schlaefli hμ hz
      _ ≤ |A - Real.sin (Real.pi * μ) * B| := le_abs_self _
      _ ≤ |A| + |Real.sin (Real.pi * μ) * B| := abs_sub _ _
      _ = |A| + |Real.sin (Real.pi * μ)| * B := by rw [abs_mul, abs_of_nonneg hB0]
      _ ≤ Real.pi * Real.exp z + 1 / μ := add_le_add hA
        ((mul_le_of_le_one_left hB0 (Real.abs_sin_le_one _)).trans hB)
  have hscaled := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-z)).le
  have hExp : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  have hπamp : Real.pi * modifiedBesselIAmp μ z ≤ Real.pi + 1 := by
    calc
      _ = Real.exp (-z) * (Real.pi * modifiedBesselI μ z) := by
        unfold modifiedBesselIAmp
        ring
      _ ≤ Real.exp (-z) * (Real.pi * Real.exp z + 1 / μ) := hscaled
      _ = Real.pi + Real.exp (-z) / μ := by
        calc
          _ = (Real.exp (-z) * Real.exp z) * Real.pi + Real.exp (-z) / μ := by
            field_simp [hμ0.ne']
          _ = _ := by rw [hExp, one_mul]
      _ ≤ Real.pi + 1 := by
        have h1 : Real.exp (-z) ≤ 1 := by
          rw [show (1 : ℝ) = Real.exp 0 by simp]
          exact Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-z) / μ ≤ 1 := by
          rw [div_le_one hμ0]
          exact h1.trans (by linarith)
        linarith
  apply le_of_mul_le_mul_left (a := Real.pi) ?_ hπ
  calc
    _ ≤ Real.pi + 1 := hπamp
    _ ≤ Real.pi * 2 := by linarith [Real.pi_gt_three]

/-- Interpolation gives summable inverse-order decay with exponent `4 / 3`. -/
theorem modifiedBesselIAmp_le_order {μ z : ℝ} (hμ : 1 < μ) (hz : 0 < z) :
    modifiedBesselIAmp μ z ≤ 2 * (1 + z) ^ (4 / 3 : ℝ) / μ ^ (4 / 3 : ℝ) := by
  have hμ0 : 0 < μ := by linarith
  have hg0 := modifiedBesselIAmp_nonneg (μ := μ) (z := z) (by linarith) hz.le
  have h2 := modifiedBesselIAmp_le_two hμ hz
  have hq := modifiedBesselIAmp_le_quadratic hμ hz
  have hfrac : modifiedBesselIAmp μ z ≤
      2 * (((1 + z) ^ 2 / μ ^ 2) ^ (2 / 3 : ℝ)) := by
    have hpow : modifiedBesselIAmp μ z =
        modifiedBesselIAmp μ z ^ (1 / 3 : ℝ) * modifiedBesselIAmp μ z ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg hg0 (by norm_num) (by norm_num)]
      norm_num
    calc
      _ = _ := hpow
      _ ≤ 2 ^ (1 / 3 : ℝ) * (((1 + z) ^ 2 / μ ^ 2) ^ (2 / 3 : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow hg0 h2 (by norm_num))
          (Real.rpow_le_rpow hg0 hq (by norm_num)) (by positivity) (by positivity)
      _ ≤ 2 * (((1 + z) ^ 2 / μ ^ 2) ^ (2 / 3 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (2 : ℝ) by norm_num)
          (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        simpa using h
  refine hfrac.trans_eq ?_
  rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + z), ← Real.rpow_natCast μ 2,
    ← Real.rpow_mul hμ0.le]
  norm_num
  ring

end HearingTetrahedra.Wave.WedgeKernel
