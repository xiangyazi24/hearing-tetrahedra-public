import HearingTetrahedra.ContactRate.CellComparison
import HearingTetrahedra.ContactRate.Definitions

/-!
# Scalar and vector increments of a grid walk

Independent scalar innovations of variance two, grouped in threes, have the law of
independent Gaussian vectors at time one.  In these terms the maximum of the grid
tilts is at most the exponential of the score of the vector walk, and the energy of
a sampling schedule is the sum of the squared lengths of its loop coefficients.
-/

noncomputable section

open MeasureTheory Module ProbabilityTheory WithLp
open HearingTetrahedra.TetraGram
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.ContactRate

open BridgeLaw GridGaussian

variable {N : ℕ}

/-- The vector increments given by triples of scalar innovations. -/
def vectors (x : Fin N × Fin 3 → ℝ) (m : Fin N) : Point := toLp 2 fun r => x (m, r)

/-- Grouping the innovations is measurable. -/
@[fun_prop]
theorem measurable_vectors : Measurable (vectors (N := N)) :=
  measurable_pi_iff.mpr fun m => (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun r => measurable_pi_apply (m, r))

/-- The characteristic function of a product of centered Gaussian laws of variance two. -/
theorem integral_cexp_linear {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    ∫ x, Complex.exp ((linear b x : ℝ) * Complex.I) ∂law ι = Complex.exp (-(∑ i, b i ^ 2 : ℝ)) := by
  have h1 (x : ι → ℝ) : Complex.exp ((linear b x : ℝ) * Complex.I) =
      ∏ i, Complex.exp ((b i : ℂ) * (x i : ℂ) * Complex.I) := by
    rw [linear, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp only [Complex.ofReal_mul]
  have h2 (i : ι) : ∫ y : ℝ, Complex.exp ((b i : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal 0 2 =
      Complex.exp (-((b i ^ 2 : ℝ) : ℂ)) := by
    have h := charFun_gaussianReal (μ := 0) (v := 2) (b i)
    rw [charFun_apply_real] at h
    rw [h]
    congr 1
    push_cast
    ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 2)
    (fun i (y : ℝ) => Complex.exp ((b i : ℂ) * (y : ℂ) * Complex.I))]
  simp_rw [h2]
  rw [← Complex.exp_sum, Finset.sum_neg_distrib, Complex.ofReal_sum]

/-- Triples of innovations are independent Gaussian vectors at time one. -/
theorem map_vectors :
    (law (Fin N × Fin 3)).map vectors = Measure.pi fun _ : Fin N => gaussMeasure Point 1 := by
  have := isProbabilityMeasure_gaussMeasure (V := Point) one_pos
  have hT : Measurable (toLp 2 : (Fin N → Point) → PiLp 2 fun _ : Fin N => Point) :=
    (MeasurableEquiv.toLp 2 (Fin N → Point)).measurable
  have hv := measurable_vectors (N := N)
  have : IsProbabilityMeasure ((law (Fin N × Fin 3)).map vectors) :=
    Measure.isProbabilityMeasure_map hv.aemeasurable
  apply (MeasurableEquiv.toLp 2 (Fin N → Point)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp]
  have : IsProbabilityMeasure (((law (Fin N × Fin 3)).map vectors).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin N => gaussMeasure Point 1).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  refine Measure.ext_of_charFun (funext fun y => ?_)
  rw [charFun_pi]
  simp_rw [charFun_gaussMeasure one_pos]
  have hc : AEStronglyMeasurable (fun d : Fin N → Point =>
      Complex.exp (⟪toLp 2 d, y⟫ * Complex.I)) ((law (Fin N × Fin 3)).map vectors) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [charFun_apply, integral_map hT.aemeasurable (by fun_prop), integral_map hv.aemeasurable hc]
  have hi (x : Fin N × Fin 3 → ℝ) :
      ⟪toLp 2 (vectors x), y⟫ = linear (fun q : Fin N × Fin 3 => y q.1 q.2) x := by
    rw [PiLp.inner_apply, linear, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ => by simp [vectors]
  simp_rw [hi]
  rw [integral_cexp_linear, ← Complex.exp_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
    Fintype.sum_prod_type]
  simp only [one_mul, EuclideanSpace.real_norm_sq_eq]

/-- The loop coefficients are the centered step coefficients of the grid tilt. -/
theorem loopCoeff_apply (w : Fin 4 → Fin 3 → ℝ) (t : Fin 4 → Fin N) (m : Fin N) (r : Fin 3) :
    loopCoeff (fun i => (toLp 2 (w i) : Point)) t m r = gridCoeff w t (m, r) := by
  have hcount (i : Fin 4) : ∑ l : Fin N, (if (l : ℕ) < t i then w i r else 0) = (t i : ℕ) * w i r := by
    have hs : (Finset.univ.filter fun l : Fin N => (l : ℕ) < t i) = Finset.Iio (t i) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hs,
      Fin.card_Iio]
  have hmean : GridGaussian.mean (GridGaussian.step w fun i => (t i : ℕ) : Fin N × Fin 3 → ℝ) r =
      ∑ i, ((t i : ℕ) : ℝ) / N * w i r := by
    simp only [GridGaussian.mean, GridGaussian.step]
    rw [Finset.sum_comm]
    simp_rw [hcount]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gridCoeff, center, hmean, GridGaussian.step, ← Finset.sum_sub_distrib, loopCoeff]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Fin.lt_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The energy of a schedule is the sum of the squared lengths of its coefficients. -/
theorem energy_gridCoeff (w : Fin 4 → Fin 3 → ℝ) (t : Fin 4 → Fin N) :
    energy (gridCoeff w t) = ∑ m, ‖loopCoeff (fun i => (toLp 2 (w i) : Point)) t m‖ ^ 2 := by
  rw [energy, Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq, loopCoeff_apply]

/-- The linear score of a schedule in terms of the vector increments. -/
theorem linear_gridCoeff (w : Fin 4 → Fin 3 → ℝ) (t : Fin 4 → Fin N) (x : Fin N × Fin 3 → ℝ) :
    linear (gridCoeff w t) x =
      ∑ m, ⟪loopCoeff (fun i => (toLp 2 (w i) : Point)) t m, vectors x m⟫ := by
  rw [linear, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [loopCoeff_apply]
  simp [vectors, mul_comm]

/-- The maximum of the grid tilts is at most the exponential of the score. -/
theorem peak_le_exp_score (w : Fin 4 → Fin 3 → ℝ) (x : Fin N × Fin 3 → ℝ) :
    peak (gridCoeff (N := N) w) Finset.univ x ≤
      Real.exp (score (fun i => (toLp 2 (w i) : Point)) (vectors x)) := by
  rw [peak, ← Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_le_coe]
  refine Finset.sup_le fun t _ => Real.toNNReal_le_toNNReal (Real.exp_le_exp.mpr ?_)
  rw [linear_gridCoeff]
  exact le_score _ _ t

/-- The grid moment is at most the exponential moment of the score of the vector walk. -/
theorem gridMoment_le (w : Fin 4 → Fin 3 → ℝ) :
    ENNReal.ofReal (gridMoment N w) ≤
      ∫⁻ d, ENNReal.ofReal (Real.exp (score (fun i => (toLp 2 (w i) : Point)) d))
        ∂Measure.pi (fun _ : Fin N => gaussMeasure Point 1) := by
  rw [← map_vectors, lintegral_map (measurable_exp_score _) measurable_vectors, gridMoment,
    ofReal_integral_eq_lintegral_ofReal (peak_integrable _ _)
      (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _)]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (peak_le_exp_score w x)

end HearingTetrahedra.ContactRate
