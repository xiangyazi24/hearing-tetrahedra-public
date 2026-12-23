import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Determinacy and polynomial annihilators for the radial Gamma weight

Only the common holomorphic strip is needed to reach the imaginary axis.
-/

noncomputable section
namespace HearingTetrahedra.CrossMoment
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology ENNReal

private theorem transform_derivative_zero (μ : Measure ℝ)
    (hμ : (0:ℝ) ∈ interior (integrableExpSet id μ)) (n : ℕ) :
    iteratedDeriv n (complexMGF id μ) 0 = ((∫ x : ℝ, x^n ∂μ) : ℂ) := by
  rw [iteratedDeriv_complexMGF (show (0:ℂ).re ∈ interior (integrableExpSet id μ) by simpa using hμ)]
  simp only [id_eq,zero_mul,Complex.exp_zero,mul_one]

/-- Finite real measures with exponential moments in a neighborhood of zero
are determined by their ordinary moments of all orders. -/
theorem measure_eq_of_exp_moments (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : (0:ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0:ℝ) ∈ interior (integrableExpSet id ν))
    (hm : ∀ n : ℕ, (∫ x : ℝ, x^n ∂μ) = ∫ x : ℝ, x^n ∂ν) : μ = ν := by
  have hu : AnalyticAt ℂ (complexMGF id μ) 0 := analyticAt_complexMGF (by simpa using hμ)
  have hv : AnalyticAt ℂ (complexMGF id ν) 0 := analyticAt_complexMGF (by simpa using hν)
  have hd (n : ℕ) : iteratedDeriv n (complexMGF id μ) 0 =
      iteratedDeriv n (complexMGF id ν) 0 := by
    rw [transform_derivative_zero μ hμ,transform_derivative_zero ν hν]
    simp only [← Complex.ofReal_pow, integral_complex_ofReal, hm n]
  have he : (fun n : ℕ => iteratedDeriv n (complexMGF id μ) 0 / (n.factorial : ℂ)) =
      (fun n : ℕ => iteratedDeriv n (complexMGF id ν) 0 / (n.factorial : ℂ)) :=
    funext fun n => by rw [hd n]
  have pu := hu.hasFPowerSeriesAt
  rw [he] at pu
  have hg : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
    filter_upwards [pu.eventually_hasSum_sub,hv.hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hz'
    exact hz.unique hz'
  let S := interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν)
  have hs : Convex ℝ S :=
    (convex_integrableExpSet (X:=id) (μ:=μ)).interior.inter
      (convex_integrableExpSet (X:=id) (μ:=ν)).interior
  have hz : (0:ℝ) ∈ S := ⟨hμ,hν⟩
  have hA : AnalyticOnNhd ℂ (complexMGF id μ) {z : ℂ | z.re ∈ S} :=
    fun z h => analyticAt_complexMGF h.1
  have hB : AnalyticOnNhd ℂ (complexMGF id ν) {z : ℂ | z.re ∈ S} :=
    fun z h => analyticAt_complexMGF h.2
  have H := hA.eqOn_of_preconnected_of_eventuallyEq hB
    (hs.linear_preimage Complex.reLm).isPreconnected (show (0:ℂ).re ∈ S by simpa using hz) hg
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  apply H
  simpa using hz

/-- Unnormalized radial Gamma measure on the open positive axis. -/
def gammaWeight (m : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (x^m * Real.exp (-x)))

/-- The exponential tilt is integrable below rate one. -/
theorem gammaWeight_exp {m t : ℝ} (hm : -1 < m) (ht : t < 1) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (gammaWeight m) := by
  unfold gammaWeight
  apply (integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) hm zero_lt_one (sub_pos.mpr ht)
  apply (show Integrable _ (volume.restrict (Ioi (0:ℝ))) from h).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have hx' : 0 ≤ x := (show 0 < x from hx).le
  rw [Real.rpow_one,ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hx' _) (Real.exp_pos _).le)]
  calc
    x^m * Real.exp (-(1-t)*x) = x^m * (Real.exp (t*x)*Real.exp (-x)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = _ := by ring

/-- Half-rate exponential tilts belong to radial L². -/
theorem gammaWeight_exp_two {m t : ℝ} (hm : -1 < m) (ht : t < 1/2) :
    MemLp (fun x : ℝ => Real.exp (t*x)) 2 (gammaWeight m) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  apply (gammaWeight_exp (m:=m) (t:=2*t) hm (by linarith)).congr
  exact ae_of_all _ (fun x => by
    change Real.exp ((2*t)*x) = Real.exp (t*x)^2
    rw [pow_two,← Real.exp_add]
    congr 1
    ring)

private def positivePiece (g : ℝ → ℝ) (x : ℝ) : ℝ := max (g x) 0

private def pieceMeasure (μ : Measure ℝ) (g : ℝ → ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (positivePiece g x))

private theorem piece_meas {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => ENNReal.ofReal (positivePiece g x)) μ := by
  unfold positivePiece
  fun_prop

private theorem piece_mem {μ : Measure ℝ} {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
    MemLp (positivePiece g) 2 μ := by
  have hm := hg.aemeasurable
  apply hg.of_le
  · unfold positivePiece
    fun_prop
  · refine ae_of_all _ (fun x => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    change |max (g x) 0| ≤ |g x|
    rw [abs_of_nonneg (le_max_right (g x) 0)]
    exact max_le (le_abs_self _) (abs_nonneg _)

private theorem piece_integrable_iff {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ)
    (f : ℝ → ℝ) : Integrable f (pieceMeasure μ g) ↔
      Integrable (fun x => positivePiece g x * f x) μ := by
  unfold pieceMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' (piece_meas hg)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have e (x : ℝ) : (ENNReal.ofReal (positivePiece g x)).toReal = positivePiece g x :=
    ENNReal.toReal_ofReal (le_max_right _ _)
  simp only [e,smul_eq_mul]

private theorem piece_integral {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ)
    (f : ℝ → ℝ) : (∫ x, f x ∂(pieceMeasure μ g)) =
      ∫ x, positivePiece g x * f x ∂μ := by
  unfold pieceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (piece_meas hg)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have e (x : ℝ) : (ENNReal.ofReal (positivePiece g x)).toReal = positivePiece g x :=
    ENNReal.toReal_ofReal (le_max_right _ _)
  simp only [e,smul_eq_mul]

private theorem piece_interior {m : ℝ} (hm : -1 < m) {g : ℝ → ℝ}
    (hg : MemLp g 2 (gammaWeight m)) :
    (0:ℝ) ∈ interior (integrableExpSet id (pieceMeasure (gammaWeight m) g)) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  intro t ht
  apply (piece_integrable_iff hg.aemeasurable _).2
  exact (piece_mem hg).integrable_mul (gammaWeight_exp_two hm (show t < 1/2 from ht))

private theorem finite_of_interior {μ : Measure ℝ} (h : (0:ℝ) ∈ interior (integrableExpSet id μ)) :
    IsFiniteMeasure μ := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  simpa only [zero_mul,Real.exp_zero] using integrable_of_mem_integrableExpSet (interior_subset h)

private theorem piece_sub (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

/-- The real radial polynomial annihilator is trivial. Only monomials are tested. -/
theorem gamma_monomial_annihilator {m : ℝ} (hm : -1 < m) {g : ℝ → ℝ}
    (hg : MemLp g 2 (gammaWeight m))
    (ho : ∀ n : ℕ, (∫ x, g x * x^n ∂(gammaWeight m)) = 0) :
    g =ᵐ[gammaWeight m] 0 := by
  let μ := gammaWeight m
  let h : ℝ → ℝ := fun x => -g x
  let P := pieceMeasure μ g
  let Q := pieceMeasure μ h
  have hh : MemLp h 2 μ := hg.neg
  have hp : (0:ℝ) ∈ interior (integrableExpSet id P) := piece_interior hm hg
  have hq : (0:ℝ) ∈ interior (integrableExpSet id Q) := piece_interior hm hh
  let : IsFiniteMeasure P := finite_of_interior hp
  let : IsFiniteMeasure Q := finite_of_interior hq
  let : IsFiniteMeasure μ := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    simpa using gammaWeight_exp (t:=0) hm zero_lt_one
  have hmom (n : ℕ) : (∫ x:ℝ, x^n ∂P) = ∫ x:ℝ, x^n ∂Q := by
    have A := (piece_integrable_iff hg.aemeasurable (fun x => x^n)).mp
      (integrable_pow_of_mem_interior_integrableExpSet hp n)
    have B := (piece_integrable_iff hh.aemeasurable (fun x => x^n)).mp
      (integrable_pow_of_mem_interior_integrableExpSet hq n)
    change (∫ x:ℝ, x^n ∂(pieceMeasure μ g)) = ∫ x:ℝ, x^n ∂(pieceMeasure μ h)
    rw [piece_integral hg.aemeasurable,piece_integral hh.aemeasurable,← sub_eq_zero,← integral_sub A B]
    calc
      _ = ∫ x, g x * x^n ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change max (g x) 0 * x^n - max (-g x) 0 * x^n = _
          rw [← sub_mul,piece_sub])
      _ = 0 := ho n
  have pq := measure_eq_of_exp_moments P Q hp hq hmom
  have eq := (withDensity_eq_iff_of_sigmaFinite (piece_meas hg.aemeasurable)
    (piece_meas hh.aemeasurable)).mp pq
  filter_upwards [eq] with x hx
  have e : positivePiece g x = positivePiece h x :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hx
  have d := piece_sub (g x)
  change max (g x) 0 = max (-g x) 0 at e
  change g x = 0
  linarith only [d,e]

/-- Each radial monomial belongs to real Gamma L². -/
theorem gamma_monomial_mem {m : ℝ} (hm : -1 < m) (n : ℕ) :
    MemLp (fun x : ℝ => x ^ n) 2 (gammaWeight m) := by
  have hz : (0 : ℝ) ∈ interior (integrableExpSet id (gammaWeight m)) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      (fun t ht => gammaWeight_exp hm ht)
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  simpa only [id_eq, pow_mul] using
    (integrable_pow_of_mem_interior_integrableExpSet hz (n * 2))

/-- The radial monomial as a Gamma L² equivalence class. -/
def radialMonomial (m : ℝ) (hm : -1 < m) (n : ℕ) : Lp ℝ 2 (gammaWeight m) :=
  (gamma_monomial_mem hm n).toLp _

/-- Polynomials have dense real span in the Gamma-weighted radial Hilbert space. -/
theorem gamma_monomials_dense (m : ℝ) (hm : -1 < m) :
    (Submodule.span ℝ (Set.range (radialMonomial m hm))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply gamma_monomial_annihilator hm (Lp.memLp g)
  intro n
  have hmono : radialMonomial m hm n ∈ Submodule.span ℝ (Set.range (radialMonomial m hm)) :=
    Submodule.subset_span (Set.mem_range_self n)
  have orth : inner ℝ (radialMonomial m hm n) g = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmono hg
  calc
    _ = inner ℝ (radialMonomial m hm n) g := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(gamma_monomial_mem hm n).coeFn_toLp] with x hx
      change (radialMonomial m hm n) x = x ^ n at hx
      change g x * x ^ n = inner ℝ ((radialMonomial m hm n) x) (g x)
      simp [hx, RCLike.inner_apply, mul_comm]
    _ = 0 := orth

end HearingTetrahedra.CrossMoment
