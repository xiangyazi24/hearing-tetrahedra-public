import HearingTetrahedra.BridgeGerm.OrderLimit

/-!
# The leading term of the exponential moments

For finitely many directions with sum zero, all but one of them linearly independent, the
exponential moment of the sum of the projected maxima grows like the exponential of the squared
maximal radius times a power of the length.  The coefficient is the sum over the orders of the
anchors of the integrals of their limiting densities.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : Fin (n + 1) → V}

/-- The normalized moment is the sum over the orders of the normalized summands. -/
theorem moment_eq_sum_orders (a : Fin (n + 1) → V) (R : ℝ) {N : ℕ} (hN : 0 < N) :
    ENNReal.ofReal (Real.exp (-(N * R ^ 2))) *
        ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V =
      ∑ σ, ∑' g, orderTerm (normalizedTerm a R N) σ N g := by
  rw [lintegral_exp_lineMax_eq_sum hN, Finset.mul_sum, ← sum_anchors_eq (normalizedTerm a R N) hN]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_prod_record_eq N a fun i => (t i : ℕ), normalizedTerm, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-- **The contribution of one order.** -/
theorem tendsto_order_sum (hn : 0 < n) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun N : ℕ => (∏ i, ENNReal.ofReal (anchorScale n N i))⁻¹ *
      ∑' g, orderTerm (normalizedTerm a R N) σ N g) atTop
        (𝓝 (∫⁻ z, orderDensity (B σ) R z)) := by
  obtain ⟨bound, hfin, hle⟩ := exists_orderTerm_bound ha hb (B σ) (hR σ)
  have hmeas : Measurable (orderDensity (B σ) R) := by
    classical
    unfold orderDensity
    have hcone : MeasurableSet (gapCone (B σ)) := by
      have h : gapCone (B σ) = ⋂ k, ⋂ _ : (B σ).weight k = 0, {z | 0 ≤ gapMap σ k z} := by
        ext z
        simp only [gapCone, Set.mem_iInter]
        rfl
      rw [h]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (LinearMap.continuous_of_finiteDimensional _).measurable
    refine Measurable.ite ((MeasurableSet.const _).inter hcone) ?_ measurable_const
    have := (continuous_directionForm a).measurable
    fun_prop
  have hint : ∫⁻ y : Fin (n + 1) → ℝ, (Set.Icc (0 : ℝ) 1).indicator 1 (y 0) *
      orderDensity (B σ) R (fun j => y j.succ) = ∫⁻ z, orderDensity (B σ) R z := by
    rw [lintegral_first_mul_rest (measurable_one.indicator measurableSet_Icc) hmeas,
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    simp
  rw [← hint]
  refine tendsto_tsum_of_scaled
    (c := fun N => Fin.cons 0 fun j => (N : ℝ) * optimum (B σ) j)
    (s := fun N => anchorScale n N) ?_ ?_ hfin ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN i
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [anchorScale] using hN0
    · simpa [anchorScale] using hN0
  · filter_upwards [eventually_gt_atTop 0] with N hN y
    exact hle N hN y
  · exact tendsto_orderTerm_scaledPoint hn ha ha0 B hR σ

/-- The product of the scales. -/
theorem prod_anchorScale (n N : ℕ) :
    ∏ i, ENNReal.ofReal (anchorScale n N i) = ENNReal.ofReal (N * √N ^ n) := by
  rw [Fin.prod_univ_succ]
  simp only [anchorScale, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul N.cast_nonneg]

/-- **The leading term.**  The exponential moments of the sum of the projected maxima, divided by
the maximal exponential and by the power of the length given by the number of directions, converge
to the sum of the integrals of the limiting densities of all orders. -/
theorem tendsto_moment (hn : 0 < n) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) :
    Tendsto (fun N : ℕ => (ENNReal.ofReal (N * √N ^ n))⁻¹ *
      (ENNReal.ofReal (Real.exp (-(N * R ^ 2))) *
        ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V)) atTop
        (𝓝 (∑ σ, ∫⁻ z, orderDensity (B σ) R z)) := by
  have h := tendsto_finsetSum Finset.univ fun σ (_ : σ ∈ Finset.univ) =>
    tendsto_order_sum hn ha ha0 hb B hR σ
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [moment_eq_sum_orders a R hN, ← Finset.mul_sum, prod_anchorScale]

end HearingTetrahedra.BridgeGerm
