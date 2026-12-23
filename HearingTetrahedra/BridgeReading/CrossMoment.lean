import HearingTetrahedra.BridgeReading.LineMoments

/-!
# The mixed moment of two projected maxima

The mean product of two projected maxima depends only on the inner products of the
two projection vectors.  It is therefore the product of the two lengths and a
function of the angle.  The value of that function is recorded as a proposition.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeLaw

/-- The plane in which a pair of projections takes its values. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Pair

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pair of projections on two vectors. -/
def pairMap (a c : V) : V →ₗ[ℝ] Plane where
  toFun x := toLp 2 ![⟪a, x⟫, ⟪c, x⟫]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [inner_add_right]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [real_inner_smul_right]

/-- The first projection. -/
theorem pairMap_zero (a c x : V) : pairMap a c x 0 = ⟪a, x⟫ := rfl

/-- The second projection. -/
theorem pairMap_one (a c x : V) : pairMap a c x 1 = ⟪c, x⟫ := rfl

/-- Pairing with a plane vector is projection on a combination of the two vectors. -/
theorem inner_pairMap (a c x : V) (r : Plane) :
    ⟪pairMap a c x, r⟫ = ⟪x, r 0 • a + r 1 • c⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, PiLp.inner_apply,
    Fin.sum_univ_two, pairMap_zero, pairMap_one, inner_real, inner_real, real_inner_comm x a,
    real_inner_comm x c]
  ring

/-- The squared length of a combination in terms of the inner products. -/
theorem norm_combination (a c : V) (p q : ℝ) :
    ‖p • a + q • c‖ ^ 2 = p ^ 2 * ‖a‖ ^ 2 + 2 * (p * q * ⟪a, c⟫) + q ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

variable [FiniteDimensional ℝ V]

/-- The pair of projections is measurable. -/
theorem measurable_pairMap [MeasurableSpace V] [BorelSpace V] (a c : V) :
    Measurable (pairMap a c) :=
  (LinearMap.continuous_of_finiteDimensional (pairMap a c)).measurable

/-- The product of the two coordinate maxima of a loop in the plane. -/
def loopProduct {n : ℕ} (d : Fin n → Plane) : ℝ := (⨆ j, loop d j 0) * ⨆ j, loop d j 1

/-- The product of coordinate maxima is measurable. -/
theorem measurable_loopProduct {n : ℕ} : Measurable (loopProduct (n := n)) := by
  have h (i : Fin 2) : Measurable fun d : Fin n → Plane => ⨆ j, loop d j i :=
    Measurable.iSup fun j => (by fun_prop : Measurable fun x : Plane => x i).comp
      ((measurable_pi_apply j).comp measurable_loop)
  exact (h 0).mul (h 1)

/-- The product of the grid maxima is read from the projected increments. -/
theorem loopProduct_pairMap (a c : V) {n : ℕ} (hn : n ≠ 0) (ω : BridgeSpace V) :
    loopProduct (fun i => pairMap a c (gridIncrement 1 n ω i)) =
      lineGridMax a n ω * lineGridMax c n ω := by
  simp only [loopProduct, loop_map, loop_gridIncrement 1 hn, Real.sqrt_one, one_smul,
    pairMap_zero, pairMap_one, lineGridMax]

end Pair

section Comparison

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable [MeasurableSpace W] [BorelSpace W]

/-- The characteristic function of the projected heat kernel. -/
theorem charFun_pairMap {s : ℝ} (hs : 0 < s) (a c : V) (r : Plane) :
    charFun ((gaussMeasure V s).map (pairMap a c)) r =
      Complex.exp (-(s * ‖r 0 • a + r 1 • c‖ ^ 2 : ℝ)) := by
  rw [charFun_apply, integral_map (measurable_pairMap a c).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), ← charFun_gaussMeasure hs, charFun_apply]
  simp only [inner_pairMap]

/-- Pairs of vectors with equal inner products give equal projected heat kernels. -/
theorem map_pairMap_eq {s : ℝ} (hs : 0 < s) {a c : V} {a' c' : W} (ha : ‖a‖ = ‖a'‖)
    (hc : ‖c‖ = ‖c'‖) (hi : ⟪a, c⟫ = ⟪a', c'⟫) :
    (gaussMeasure V s).map (pairMap a c) = (gaussMeasure W s).map (pairMap a' c') := by
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  have := isProbabilityMeasure_gaussMeasure (V := W) hs
  have := Measure.isProbabilityMeasure_map (μ := gaussMeasure V s)
    (measurable_pairMap a c).aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := gaussMeasure W s)
    (measurable_pairMap a' c').aemeasurable
  refine Measure.ext_of_charFun (funext fun r => ?_)
  rw [charFun_pairMap hs, charFun_pairMap hs, norm_combination, norm_combination, ha, hc, hi]

/-- The mean product of grid maxima as an integral over independent plane steps. -/
theorem integral_grid_mul (a c : V) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, lineGridMax a n ω * lineGridMax c n ω ∂bridgeProb V =
      ∫ d, loopProduct d
        ∂Measure.pi fun _ : Fin n => (gaussMeasure V (1 / n)).map (pairMap a c) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have := isProbabilityMeasure_gaussMeasure (V := V) (s := 1 / n) (by positivity)
  have hm := measurable_pairMap a c
  have := Measure.isProbabilityMeasure_map (μ := gaussMeasure V (1 / n)) hm.aemeasurable
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => gaussMeasure V (1 / n))
    (f := fun _ => pairMap a c) fun _ => hm.aemeasurable
  have hmp : Measurable fun (x : Fin n → V) i => pairMap a c (x i) :=
    measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i)
  rw [← hpi, integral_map hmp.aemeasurable measurable_loopProduct.aestronglyMeasurable,
    ← map_gridIncrement one_pos hn]
  refine Eq.trans ?_ (integral_map (measurable_gridIncrement 1 n).aemeasurable
    (measurable_loopProduct.comp hmp).aestronglyMeasurable).symm
  exact integral_congr_ae (Eventually.of_forall fun ω => (loopProduct_pairMap a c hn ω).symm)

/-- The mean products of the dyadic grid maxima converge. -/
theorem tendsto_integral_grid_mul (a c : V) :
    Tendsto (fun k : ℕ => ∫ ω, lineGridMax a (2 ^ k) ω * lineGridMax c (2 ^ k) ω ∂bridgeProb V)
      atTop (𝓝 (∫ ω, lineMax a ω * lineMax c ω ∂bridgeProb V)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => lineMax a ω * lineMax c ω)
    (fun k => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_lineMax_mul a c)
    (fun k => ?_) ?_
  · filter_upwards [ae_tendsto_lineGridMax a, ae_tendsto_lineGridMax c] with ω h1 h2
    have hn : 2 ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [Real.norm_of_nonneg (mul_nonneg (lineGridMax_nonneg a hn ω) (lineGridMax_nonneg c hn ω))]
    exact mul_le_mul ((monotone_lineGridMax a ω).ge_of_tendsto h1 k)
      ((monotone_lineGridMax c ω).ge_of_tendsto h2 k) (lineGridMax_nonneg c hn ω)
      (lineMax_nonneg a ω)
  · filter_upwards [ae_tendsto_lineGridMax a, ae_tendsto_lineGridMax c] with ω h1 h2
    exact h1.mul h2

/-- The mean product of two projected maxima depends only on the inner products of
the two vectors, also across spaces of different dimensions. -/
theorem integral_lineMax_mul_congr {a c : V} {a' c' : W} (ha : ‖a‖ = ‖a'‖) (hc : ‖c‖ = ‖c'‖)
    (hi : ⟪a, c⟫ = ⟪a', c'⟫) :
    ∫ ω, lineMax a ω * lineMax c ω ∂bridgeProb V =
      ∫ ω, lineMax a' ω * lineMax c' ω ∂bridgeProb W := by
  refine tendsto_nhds_unique (tendsto_integral_grid_mul a c)
    ((tendsto_integral_grid_mul a' c').congr fun k => ?_)
  have hn : 2 ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [integral_grid_mul a c hn, integral_grid_mul a' c' hn,
    map_pairMap_eq (by positivity) ha hc hi]

end Comparison

/-- The unit vector of the plane at angle `θ`. -/
def direction (θ : ℝ) : Plane := toLp 2 ![Real.cos θ, Real.sin θ]

/-- Inner products of unit vectors of the plane. -/
theorem inner_direction (α β : ℝ) : ⟪direction α, direction β⟫ = Real.cos (β - α) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, inner_real, inner_real, Real.cos_sub]
  simp only [direction, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The plane directions are unit vectors. -/
theorem norm_direction (α : ℝ) : ‖direction α‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (direction α)
  rw [inner_direction, sub_self, Real.cos_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h.symm

/-- The mean product of the projected maxima of `bridge` on two unit vectors with inner
product `-cos θ`, evaluated on a pair in the plane. -/
def crossMoment (θ : ℝ) : ℝ :=
  ∫ ω, lineMax (direction 0) ω * lineMax (direction (Real.pi - θ)) ω ∂bridgeProb Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]

/-- The mean product of two projected maxima is the product of the lengths and the
cross moment at the supplementary angle. -/
theorem integral_lineMax_mul {a c : V} {θ : ℝ} (h : ⟪a, c⟫ = -(‖a‖ * ‖c‖ * Real.cos θ)) :
    ∫ ω, lineMax a ω * lineMax c ω ∂bridgeProb V = ‖a‖ * ‖c‖ * crossMoment θ := by
  rw [integral_lineMax_mul_congr (a' := ‖a‖ • direction 0)
    (c' := ‖c‖ • direction (Real.pi - θ))]
  · rw [crossMoment, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [lineMax_smul (norm_nonneg a), lineMax_smul (norm_nonneg c), mul_mul_mul_comm]
  · rw [norm_smul, norm_direction, norm_norm, mul_one]
  · rw [norm_smul, norm_direction, norm_norm, mul_one]
  · rw [h, real_inner_smul_left, real_inner_smul_right, inner_direction, sub_zero,
      Real.cos_pi_sub]
    ring

/-- The value of the cross moment at every angle strictly between zero and `π`. -/
def BridgeCrossMoment : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi →
    crossMoment θ = (Real.pi ^ 2 - θ ^ 2) * Real.sin θ / (6 * θ) - Real.cos θ

end HearingTetrahedra.BridgeLaw
