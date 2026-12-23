import HearingTetrahedra.BridgeLaw.GridLaw
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Transport of a projected Gaussian motion to the normalized time scale

All assertions concern the path measures. The index set of observations
need not be a nested time grid: agreement on all finite subfamilies gives
agreement of the entire indexed family in the product sigma algebra. In
particular arbitrary rational observation times can be used here.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory ProbabilityTheory WithLp BridgeLaw
open scoped InnerProductSpace ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The scalar observations in an arbitrary spatial direction. -/
def projectedObs {ι : Type*} (a : E) (s : ι → ℝ) (ω : BridgeSpace E) (i : ι) : ℝ :=
  ⟪motion (s i) ω,a⟫_ℝ

@[fun_prop]
theorem measurable_projectedObs {ι : Type*} (a : E) (s : ι → ℝ) :
    Measurable (projectedObs a s) := by
  exact measurable_pi_iff.mpr fun i => by unfold projectedObs; fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
/-- The covariance representative used before the characteristic-function
evaluation; times are nonnegative, not restricted to the unit interval. -/
private theorem obsGram {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (a : E) :
    ⟪increment s 0 a,increment t 0 a⟫_ℝ = 2*(min s t)*‖a‖^2 := by
  rw [inner_increment hs le_rfl ht le_rfl]
  simp only [min_self,min_eq_right hs,min_eq_left ht,sub_zero,real_inner_self_eq_norm_sq]

private theorem projected_char {ι : Type*} [Fintype ι] (a : E) (s : ι → ℝ)
    (x : PiLp 2 fun _ : ι => ℝ) :
    charFun (((bridgeProb E).map (projectedObs a s)).map (toLp 2)) x =
      Complex.exp (-(‖∑ j, x j • increment (s j) 0 a‖ ^ 2 : ℝ) / 2) := by
  have hT : Measurable (toLp 2 : (ι → ℝ) → PiLp 2 fun _ : ι => ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
  rw [charFun_apply,integral_map hT.aemeasurable (by fun_prop),
    integral_map (measurable_projectedObs a s).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [← integral_exp_noise (timeBasis E) _]
  apply integral_congr_ae
  have hsm := noise_sum (timeBasis E) Finset.univ (fun i => x i)
    (fun i => increment (s i) 0 a)
  have hs : ∀ᵐ ω ∂bridgeProb E, ∀ i, projectedObs a s ω i =
      noise (timeBasis E) (increment (s i) 0 a) ω := by
    apply ae_all_iff.mpr
    intro i
    simpa only [projectedObs,motion_zero,sub_zero] using inner_motion_sub (s i) 0 a
  filter_upwards [hsm,hs] with ω h1 h2
  rw [h1,PiLp.inner_apply]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  change ⟪projectedObs a s ω i,x i⟫_ℝ = x i * _
  rw [HearingTetrahedra.BridgeLaw.inner_real,h2,mul_comm]

/-- Exact time rescaling of every finite family; no independence of the
positions is assumed. The real comparison direction is not normalized
away, so its squared norm accounts for the diffusion clock. -/
theorem projected_finite_law {ι : Type*} [Fintype ι] (a : E)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) {m : ℝ} (hm : 0 ≤ m) :
    (bridgeProb E).map (projectedObs a (fun i => m*s i)) =
      (bridgeProb ℝ).map (projectedObs (Real.sqrt m*‖a‖) s) := by
  classical
  let b : ℝ := Real.sqrt m*‖a‖
  have hb : ‖b‖^2 = m * ‖a‖^2 := by
    rw [Real.norm_eq_abs,sq_abs]
    dsimp [b]
    rw [mul_pow,Real.sq_sqrt hm]
  have hnorm (x : PiLp 2 fun _ : ι => ℝ) :
      ‖∑ j, x j • increment (m*s j) 0 a‖^2 =
      ‖∑ j, x j • increment (s j) 0 b‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [obsGram (mul_nonneg hm (hs j)) (mul_nonneg hm (hs i)),obsGram (hs j) (hs i),hb]
    rcases le_total (s j) (s i) with h | h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hm)]
      ring
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hm)]
      ring
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp]
  have : IsProbabilityMeasure ((bridgeProb E).map (projectedObs a (fun i => m*s i))) :=
    Measure.isProbabilityMeasure_map (measurable_projectedObs _ _).aemeasurable
  have : IsProbabilityMeasure ((bridgeProb ℝ).map (projectedObs b s)) :=
    Measure.isProbabilityMeasure_map (measurable_projectedObs _ _).aemeasurable
  have hT : Measurable (toLp 2 : (ι → ℝ) → PiLp 2 fun _ : ι => ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
  have : IsProbabilityMeasure (((bridgeProb E).map (projectedObs a
      (fun i => m*s i))).map (toLp 2)) := Measure.isProbabilityMeasure_map hT.aemeasurable
  have : IsProbabilityMeasure (((bridgeProb ℝ).map (projectedObs b s)).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  apply Measure.ext_of_charFun
  funext x
  rw [projected_char,projected_char,hnorm x]

/-- Exact law for rational-time observations or, more generally, an
arbitrary indexed family in its product sigma algebra. -/
theorem projected_sampling_law {ι : Type*} (a : E)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) {m : ℝ} (hm : 0 ≤ m) :
    (bridgeProb E).map (projectedObs a (fun i => m*s i)) =
      (bridgeProb ℝ).map (projectedObs (Real.sqrt m*‖a‖) s) := by
  classical
  let Y := projectedObs (Real.sqrt m*‖a‖) s
  let P (I : Finset ι) : Measure (I → ℝ) :=
    (bridgeProb ℝ).map (projectedObs (Real.sqrt m*‖a‖) (fun i : I => s i.val))
  have (I : Finset ι) : IsProbabilityMeasure (P I) :=
    Measure.isProbabilityMeasure_map (measurable_projectedObs _ _).aemeasurable
  apply IsProjectiveLimit.unique (P := P)
  · intro I
    have hres : Measurable (I.restrict : (ι → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    rw [Measure.map_map hres (measurable_projectedObs _ _)]
    exact projected_finite_law a (fun i : I => s i.val) (fun i => hs i.val) hm
  · intro I
    have hres : Measurable (I.restrict : (ι → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    rw [Measure.map_map hres (measurable_projectedObs _ _)]
    rfl

end HearingTetrahedra.GermFormula.BlockAmplitude
