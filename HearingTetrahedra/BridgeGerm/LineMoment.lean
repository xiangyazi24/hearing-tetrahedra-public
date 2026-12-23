import HearingTetrahedra.BridgeReading.LineMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The exponential moments of one projected maximum

The maximum of a projected bridge has an explicit law.  Its exponential moments are therefore
explicit one-dimensional integrals, and their asymptotics follow from monotone convergence.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The tail of the maximum in an arbitrary direction. -/
theorem measure_lineMax_gt_of_ne_zero {x : V} (hx : x ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    bridgeProb V {ω | s < lineMax x ω} = ENNReal.ofReal (Real.exp (-(s / ‖x‖) ^ 2)) := by
  obtain ⟨u, hu, hxu⟩ := exists_unit_smul hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : {ω | s < lineMax x ω} = {ω | s / ‖x‖ < lineMax u ω} := by
    ext ω
    have h2 : lineMax x ω = ‖x‖ * lineMax u ω := by
      conv_lhs => rw [hxu, lineMax_smul (norm_nonneg x)]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2, div_lt_iff₀ hr, mul_comm]
  rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top (bridgeProb V) {ω | s / ‖x‖ < lineMax u ω})]
  exact congrArg ENNReal.ofReal (measure_lineMax_gt hu (div_nonneg hs hr.le))

/-- The exponential moment of the maximum as an integral of the tail. -/
theorem lintegral_exp_mul_lineMax {x : V} (hx : x ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * lineMax x ω)) ∂bridgeProb V =
      1 + ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * s - (s / ‖x‖) ^ 2)) := by
  have hint (y : ℝ) : ∫ s in (0 : ℝ)..y, θ * Real.exp (θ * s) = Real.exp (θ * y) - 1 := by
    have h1 (s : ℝ) : HasDerivAt (fun s => Real.exp (θ * s)) (θ * Real.exp (θ * s)) s := by
      have h2 := ((hasDerivAt_id s).const_mul θ).exp
      simpa [mul_comm] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      ((by fun_prop : Continuous fun s => θ * Real.exp (θ * s)).intervalIntegrable _ _)]
    simp
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (bridgeProb V)
    (Eventually.of_forall (lineMax_nonneg x)) (measurable_lineMax x).aemeasurable
    (g := fun s => θ * Real.exp (θ * s))
    (fun t _ => (by fun_prop : Continuous fun s => θ * Real.exp (θ * s)).intervalIntegrable _ _)
    (Eventually.of_forall fun s => by positivity)
  simp only [hint] at h
  have h1 (ω : BridgeSpace V) : ENNReal.ofReal (Real.exp (θ * lineMax x ω)) =
      1 + ENNReal.ofReal (Real.exp (θ * lineMax x ω) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ.le (lineMax_nonneg x ω))))]
    congr 1
    ring
  simp_rw [h1]
  rw [lintegral_add_left measurable_const, h]
  simp only [lintegral_const, measure_univ, mul_one]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  change bridgeProb V {ω | s < lineMax x ω} * _ = _
  rw [measure_lineMax_gt_of_ne_zero hx (le_of_lt hs), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_left_comm, ← Real.exp_add]
  congr 3
  ring

/-- The Gaussian integral over the line with values in the extended nonnegative numbers. -/
theorem lintegral_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-(b * s ^ 2))) = ENNReal.ofReal √(Real.pi / b) := by
  have h : (fun s : ℝ => Real.exp (-(b * s ^ 2))) = fun s => Real.exp (-b * s ^ 2) := by
    funext s
    rw [neg_mul]
  rw [← integral_gaussian b, ← h, ofReal_integral_eq_lintegral_ofReal
    (by rw [h]; exact integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun s => (Real.exp_pos _).le)]

/-- Asymptotics of the exponential moments of one projected maximum. -/
theorem tendsto_lintegral_exp_lineMax {x : V} (hx : x ≠ 0) :
    Tendsto (fun N : ℕ => (ENNReal.ofReal √N)⁻¹ *
      (ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 * N / 4))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (√N * lineMax x ω)) ∂bridgeProb V)) atTop
      (𝓝 (ENNReal.ofReal (‖x‖ * √Real.pi))) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set r := ‖x‖
  let b : ℝ := (r ^ 2)⁻¹
  have hb : 0 < b := by positivity
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(b * s ^ 2)))
  have hg : Measurable g := by fun_prop
  have hgint : ∫⁻ s, g s = ENNReal.ofReal (r * √Real.pi) := by
    rw [lintegral_exp_neg_mul_sq hb]
    congr 1
    simp only [b]
    rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hr.le, mul_comm]
  have hsq (N : ℕ) : √(N : ℝ) * √N = N := Real.mul_self_sqrt N.cast_nonneg
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hform : ∀ᶠ N : ℕ in atTop, (ENNReal.ofReal √N)⁻¹ *
      (ENNReal.ofReal (Real.exp (-(r ^ 2 * N / 4))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (√N * lineMax x ω)) ∂bridgeProb V) =
      (ENNReal.ofReal √N)⁻¹ * ENNReal.ofReal (Real.exp (-(r ^ 2 * N / 4))) +
        ∫⁻ s, (Set.Ioi (-(√N * r ^ 2 / 2))).indicator g s := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have h0 : ENNReal.ofReal √(N : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hN0).ne'
    rw [lintegral_exp_mul_lineMax hx hN0, mul_add, mul_one, mul_add]
    congr 1
    have h1 (s : ℝ) : ENNReal.ofReal (√N * Real.exp (√N * s - (s / r) ^ 2)) =
        ENNReal.ofReal √N * (ENNReal.ofReal (Real.exp (r ^ 2 * N / 4)) *
          g (-(√N * r ^ 2 / 2) + s)) := by
      simp only [g]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hN0.le, ← Real.exp_add]
      congr 3
      simp only [b]
      field_simp
      linear_combination (4 * r ^ 4) * hsq N
    rw [show ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (√N * Real.exp (√N * s - (s / ‖x‖) ^ 2)) = _
      from lintegral_congr h1]
    have hre (A B C D I : ℝ≥0∞) : A * (B * (C * (D * I))) = A * C * (B * D * I) := by ring
    have hg' : Measurable fun s => g (-(√N * r ^ 2 / 2) + s) := hg.comp (measurable_const_add _)
    rw [lintegral_const_mul _ (hg'.const_mul _), lintegral_const_mul _ hg', hre,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,
      one_mul, ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self
        ((Set.Ioi (-(√N * r ^ 2 / 2))).indicator g) (-(√N * r ^ 2 / 2))]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs), Set.indicator_of_mem]
      exact Set.mem_Ioi.mpr (by linarith)
    · rw [Set.indicator_of_notMem (by simpa using hs), Set.indicator_of_notMem]
      simpa using hs
  refine Tendsto.congr' (hform.mono fun N h => h.symm) ?_
  have h1 : Tendsto (fun N : ℕ => (ENNReal.ofReal √N)⁻¹ *
      ENNReal.ofReal (Real.exp (-(r ^ 2 * N / 4)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (ENNReal.ofReal √(N : ℝ))⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_iff.mpr (ENNReal.tendsto_ofReal_atTop.comp hsqrt)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun N => ?_
    refine mul_le_of_le_one_right zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h2 : Tendsto (fun N : ℕ => ∫⁻ s, (Set.Ioi (-(√(N : ℝ) * r ^ 2 / 2))).indicator g s) atTop
      (𝓝 (∫⁻ s, g s)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence g
      (Eventually.of_forall fun N => hg.indicator measurableSet_Ioi)
      (Eventually.of_forall fun N => Eventually.of_forall fun s => Set.indicator_le_self _ _ s)
      (by rw [hgint]; exact ENNReal.ofReal_ne_top) (Eventually.of_forall fun s => ?_)
    refine tendsto_const_nhds.congr' ?_
    have h3 : Tendsto (fun N : ℕ => √(N : ℝ) * (r ^ 2 / 2)) atTop atTop :=
      hsqrt.atTop_mul_const (by positivity)
    filter_upwards [h3.eventually_gt_atTop (-s)] with N hN
    rw [Set.indicator_of_mem]
    exact Set.mem_Ioi.mpr (by linarith)
  rw [← hgint]
  simpa using h1.add h2

end HearingTetrahedra.BridgeGerm
