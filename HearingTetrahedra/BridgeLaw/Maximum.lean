import HearingTetrahedra.BridgeLaw.MaximumTail

/-!
# The bridge maximum and the limit of the cyclic integrals

Along dyadic grids the sums of projected bridge maxima increase.  Their supremum is
finite almost surely and has a sub-Gaussian tail.  Bounded convergence in the
finite cyclic identity gives the limit of the cyclic Gaussian integrals over an
open simplex.
-/

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

/-- The sum of projected maxima of the bridge over all dyadic times. -/
def bridgeMax (b : AffineBasis ι ℝ V) (ω : BridgeSpace V) : ℝ := ⨆ k : ℕ, gridMax b (2 ^ k) ω

/-- Refining a grid does not decrease the sum of the projected maxima. -/
theorem gridMax_le_mul (b : AffineBasis ι ℝ V) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (ω : BridgeSpace V) : gridMax b n ω ≤ gridMax b (n * m) ω := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine Finset.sum_le_sum fun i _ => ciSup_le fun j => ?_
  let k : Fin (n * m) := ⟨j * m, Nat.mul_lt_mul_of_pos_right j.isLt (Nat.pos_of_ne_zero hm)⟩
  have hk : ((k : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) = (j : ℝ) / n := by
    simp only [k]
    push_cast
    exact mul_div_mul_right _ _ hm'
  have h := le_ciSup (Set.finite_range fun j : Fin (n * m) =>
    slope b i (bridge ((j : ℝ) / ((n * m : ℕ) : ℝ)) ω)).bddAbove k
  beta_reduce at h
  rwa [hk] at h

/-- The dyadic grid maxima are increasing. -/
theorem monotone_gridMax (b : AffineBasis ι ℝ V) (ω : BridgeSpace V) :
    Monotone fun k : ℕ => gridMax b (2 ^ k) ω := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [pow_succ]
  exact gridMax_le_mul b (pow_ne_zero k two_ne_zero) two_ne_zero ω

/-- The bridge maximum is nonnegative. -/
theorem bridgeMax_nonneg (b : AffineBasis ι ℝ V) (ω : BridgeSpace V) : 0 ≤ bridgeMax b ω :=
  Real.iSup_nonneg fun k => gridMax_nonneg b (pow_ne_zero k two_ne_zero) ω

variable [MeasurableSpace V] [BorelSpace V]

/-- The bridge maximum is a random variable. -/
@[fun_prop]
theorem measurable_bridgeMax (b : AffineBasis ι ℝ V) : Measurable (bridgeMax b) :=
  Measurable.iSup fun k => measurable_gridMax b (2 ^ k)

/-- The probability that some dyadic grid maximum exceeds a level. -/
theorem measure_iUnion_gridMax_le (b : AffineBasis ι ℝ V) {r : ℝ} (hr : 0 ≤ r) :
    bridgeProb V (⋃ k : ℕ, {ω | r < gridMax b (2 ^ k) ω}) ≤
      ENNReal.ofReal (2 * Fintype.card ι * Real.exp (-(tailRate b * r ^ 2))) := by
  have hmono : Monotone fun k : ℕ => {ω | r < gridMax b (2 ^ k) ω} :=
    fun k l hkl ω hω => lt_of_lt_of_le hω (monotone_gridMax b ω hkl)
  rw [hmono.measure_iUnion]
  exact iSup_le fun k => measure_gridMax_gt_le b (pow_ne_zero k two_ne_zero) hr

/-- The bridge maximum has a sub-Gaussian tail. -/
theorem measure_bridgeMax_gt_le (b : AffineBasis ι ℝ V) {r : ℝ} (hr : 0 ≤ r) :
    bridgeProb V {ω | r < bridgeMax b ω} ≤
      ENNReal.ofReal (2 * Fintype.card ι * Real.exp (-(tailRate b * r ^ 2))) := by
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_gridMax_le b hr)
  by_cases hb : BddAbove (Set.range fun k : ℕ => gridMax b (2 ^ k) ω)
  · exact Set.mem_iUnion.mpr ((lt_ciSup_iff hb).mp hω)
  · have h0 : bridgeMax b ω = 0 := Real.iSup_of_not_bddAbove hb
    rw [Set.mem_ofPred_eq, h0] at hω
    exact absurd hω hr.not_gt

omit [MeasurableSpace V] [BorelSpace V] in
/-- The tail bound tends to zero. -/
theorem tendsto_tail_bound (b : AffineBasis ι ℝ V) :
    Tendsto (fun r : ℕ => ENNReal.ofReal
      (2 * Fintype.card ι * Real.exp (-(tailRate b * (r : ℝ) ^ 2)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => tailRate b * (r : ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (tailRate_pos b)
  have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
    (2 * (Fintype.card ι : ℝ)))
  rw [mul_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rwa [ENNReal.ofReal_zero] at h3

/-- Almost surely the dyadic grid maxima are bounded. -/
theorem ae_bddAbove_gridMax (b : AffineBasis ι ℝ V) :
    ∀ᵐ ω ∂bridgeProb V, BddAbove (Set.range fun k : ℕ => gridMax b (2 ^ k) ω) := by
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (tendsto_tail_bound b) fun r => ?_) zero_le
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_gridMax_le b r.cast_nonneg)
  by_contra hnot
  refine hω ⟨(r : ℝ), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact not_lt.mp fun h => hnot (Set.mem_iUnion.mpr ⟨k, h⟩)

/-- Almost surely the dyadic grid maxima increase to the bridge maximum. -/
theorem ae_tendsto_gridMax (b : AffineBasis ι ℝ V) :
    ∀ᵐ ω ∂bridgeProb V,
      Tendsto (fun k : ℕ => gridMax b (2 ^ k) ω) atTop (𝓝 (bridgeMax b ω)) := by
  filter_upwards [ae_bddAbove_gridMax b] with ω hω
  exact tendsto_atTop_ciSup (monotone_gridMax b ω) hω

/-- The mean truncated powers of the grid maxima converge. -/
theorem tendsto_integral_truncated (b : AffineBasis ι ℝ V) (t : ℝ) (d : ℕ) :
    Tendsto (fun k : ℕ => ∫ ω, max (1 - √t * gridMax b (2 ^ k) ω) 0 ^ d ∂bridgeProb V) atTop
      (𝓝 (∫ ω, max (1 - √t * bridgeMax b ω) 0 ^ d ∂bridgeProb V)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_const 1) (fun k => ?_) ?_
  · refine Eventually.of_forall fun ω => ?_
    have h := mul_nonneg (Real.sqrt_nonneg t) (gridMax_nonneg b (pow_ne_zero k two_ne_zero) ω)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
  · filter_upwards [ae_tendsto_gridMax b] with ω hω
    exact (((hω.const_mul _).const_sub _).max tendsto_const_nhds).pow d

/-- Along dyadic subdivisions the cyclic Gaussian integrals over an open simplex
converge to the normalized mean truncated power of the bridge maximum. -/
theorem tendsto_cyclicIntegral [Nontrivial V] (b : AffineBasis ι ℝ V) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => cyclicIntegral (openSimplex b) (t / (2 ^ k : ℕ)) (2 ^ k)) atTop
      (𝓝 ((4 * Real.pi * t) ^ (-(finrank ℝ V : ℝ) / 2) * (volume.real (openSimplex b) *
        ∫ ω, max (1 - √t * bridgeMax b ω) 0 ^ finrank ℝ V ∂bridgeProb V))) := by
  have he (k : ℕ) : cyclicIntegral (openSimplex b) (t / (2 ^ k : ℕ)) (2 ^ k) =
      (4 * Real.pi * t) ^ (-(finrank ℝ V : ℝ) / 2) * (volume.real (openSimplex b) *
        ∫ ω, max (1 - √t * gridMax b (2 ^ k) ω) 0 ^ finrank ℝ V ∂bridgeProb V) := by
    rw [← cyclicIntegral_openSimplex b (pow_ne_zero k two_ne_zero) ht, ← mul_assoc,
      mul_comm (_ ^ (-_ / 2)), factor_mul_factor ht, one_mul]
  simp_rw [he]
  exact ((tendsto_integral_truncated b t _).const_mul _).const_mul _

end HearingTetrahedra.BridgeLaw
