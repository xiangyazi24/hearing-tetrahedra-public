import HearingTetrahedra.BridgeReading.WalkLaw

/-!
# The law of one projected maximum

For a unit vector the supremum `M` of the projected bridge over dyadic times
satisfies `P (M > b) = exp (-b ^ 2)` for `b ≥ 0`.  The two bounds for the killed
walk give this law with an error that vanishes along the dyadic grids.
-/

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The maximum of the bridge projected on `a` over the grid of mesh `1 / n`. -/
def lineGridMax (a : V) (n : ℕ) (ω : BridgeSpace V) : ℝ :=
  ⨆ j : Fin n, ⟪a, bridge ((j : ℝ) / n) ω⟫

/-- The supremum of the bridge projected on `a` over all dyadic times. -/
def lineMax (a : V) (ω : BridgeSpace V) : ℝ := ⨆ k : ℕ, lineGridMax a (2 ^ k) ω

/-- A grid value is at most the grid maximum. -/
theorem le_lineGridMax (a : V) {n : ℕ} (j : Fin n) (ω : BridgeSpace V) :
    ⟪a, bridge ((j : ℝ) / n) ω⟫ ≤ lineGridMax a n ω :=
  le_ciSup (Set.finite_range fun j : Fin n => ⟪a, bridge ((j : ℝ) / n) ω⟫).bddAbove j

/-- The grid maximum is nonnegative. -/
theorem lineGridMax_nonneg (a : V) {n : ℕ} (hn : n ≠ 0) (ω : BridgeSpace V) :
    0 ≤ lineGridMax a n ω := by
  have h := le_lineGridMax a ⟨0, Nat.pos_of_ne_zero hn⟩ ω
  simpa using h

/-- The grid maximum is at most a level exactly when every grid value is. -/
theorem lineGridMax_le_iff (a : V) {n : ℕ} (hn : n ≠ 0) (ω : BridgeSpace V) {b : ℝ} :
    lineGridMax a n ω ≤ b ↔ ∀ j : Fin n, ⟪a, bridge ((j : ℝ) / n) ω⟫ ≤ b := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  exact ciSup_le_iff (Set.finite_range fun j : Fin n => ⟪a, bridge ((j : ℝ) / n) ω⟫).bddAbove

/-- The dyadic grid maxima are increasing. -/
theorem monotone_lineGridMax (a : V) (ω : BridgeSpace V) :
    Monotone fun k : ℕ => lineGridMax a (2 ^ k) ω := by
  refine monotone_nat_of_le_succ fun k => ?_
  refine (lineGridMax_le_iff a (pow_ne_zero k two_ne_zero) ω).mpr fun j => ?_
  have hlt : (j : ℕ) * 2 < 2 ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_right j.isLt two_pos
  have h := le_lineGridMax a ⟨(j : ℕ) * 2, hlt⟩ ω
  have he : (((j : ℕ) * 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) = (j : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_right _ _ (by norm_num)
  simp only [he] at h
  exact h

/-- The projected maximum is nonnegative. -/
theorem lineMax_nonneg (a : V) (ω : BridgeSpace V) : 0 ≤ lineMax a ω :=
  Real.iSup_nonneg fun k => lineGridMax_nonneg a (pow_ne_zero k two_ne_zero) ω

/-- The projected maximum is positively homogeneous. -/
theorem lineMax_smul {c : ℝ} (hc : 0 ≤ c) (a : V) (ω : BridgeSpace V) :
    lineMax (c • a) ω = c * lineMax a ω := by
  simp only [lineMax, lineGridMax, real_inner_smul_left, Real.mul_iSup_of_nonneg hc]

variable [MeasurableSpace V] [BorelSpace V]

/-- The grid maximum is measurable. -/
@[fun_prop]
theorem measurable_lineGridMax (a : V) (n : ℕ) : Measurable (lineGridMax a n) :=
  Measurable.iSup fun _ => (by fun_prop : Measurable fun x : V => ⟪a, x⟫).comp (measurable_bridge _)

/-- The projected maximum is measurable. -/
@[fun_prop]
theorem measurable_lineMax (a : V) : Measurable (lineMax a) :=
  Measurable.iSup fun k => measurable_lineGridMax a (2 ^ k)

/-- The free return density cancels against its normalization. -/
theorem factor_mul_density (x : ℝ) :
    ENNReal.ofReal ((4 * Real.pi) ^ ((1 : ℝ) / 2)) * gaussDensity 1 x =
      ENNReal.ofReal (Real.exp (-(x ^ 2 / 4))) := by
  have h := factor_mul_factor (s := 1) one_pos 1
  rw [mul_one] at h
  rw [gaussDensity, ← ENNReal.ofReal_mul (by positivity), gaussKernel, finrank_self, Nat.cast_one,
    mul_one, ← mul_assoc, h, one_mul, mul_one, Real.norm_eq_abs, sq_abs, neg_div]

/-- The normalized maximum of the one-step density. -/
theorem factor_mul_density_zero {n : ℕ} (hn : n ≠ 0) :
    ENNReal.ofReal ((4 * Real.pi) ^ ((1 : ℝ) / 2)) * gaussDensity (1 / n) (0 : ℝ) =
      ENNReal.ofReal √n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h := factor_mul_factor (s := 1) one_pos 1
  rw [mul_one] at h
  rw [gaussDensity, ← ENNReal.ofReal_mul (by positivity), gaussKernel, finrank_self, Nat.cast_one,
    Real.mul_rpow (x := 4 * Real.pi) (by positivity) (by positivity), ← mul_assoc, ← mul_assoc, h, one_mul,
    norm_zero, one_div (n : ℝ), Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, Real.sqrt_eq_rpow]
  norm_num

/-- Lower bound for the probability of staying below a level on a grid. -/
theorem one_le_grid_add {a : V} (ha : ‖a‖ = 1) {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ (bridgeProb V).real {ω | lineGridMax a n ω ≤ b} + Real.exp (-b ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hh : (0 : ℝ) < 1 / (m + 1 : ℕ) := by positivity
  have ht : ((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℕ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)
  have h := mul_le_mul_right (density_le_halfLine_add hb hh m 0)
    (ENNReal.ofReal ((4 * Real.pi) ^ ((1 : ℝ) / 2)))
  rw [ht, mul_add, factor_mul_density, factor_mul_density, ← measure_bridge_le ha hb,
    ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [lineGridMax_le_iff a hn]
  have h1 : (2 * b - 0) ^ 2 / 4 = b ^ 2 := by ring
  rw [h1] at h
  simpa using h

/-- Upper bound for the probability of staying below a level on a grid. -/
theorem grid_add_le {a : V} (ha : ‖a‖ = 1) {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) {n : ℕ}
    (hn : n ≠ 0) :
    (bridgeProb V).real {ω | lineGridMax a n ω ≤ b} + Real.exp (-(b + e) ^ 2) ≤
      1 + n * (√n * Real.exp (-(e ^ 2 / 4 * n))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hh : (0 : ℝ) < 1 / (m + 1 : ℕ) := by positivity
  have ht : ((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℕ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)
  have h := mul_le_mul_right (halfLine_add_le hb hh he m 0 hb)
    (ENNReal.ofReal ((4 * Real.pi) ^ ((1 : ℝ) / 2)))
  rw [ht, mul_add (ENNReal.ofReal _), mul_add (ENNReal.ofReal _), factor_mul_density, factor_mul_density, ← measure_bridge_le ha hb,
    mul_left_comm, ← mul_assoc (ENNReal.ofReal ((4 * Real.pi) ^ ((1 : ℝ) / 2))),
    factor_mul_density_zero hn, ← ofReal_measureReal, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add measureReal_nonneg (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [lineGridMax_le_iff a hn]
  have h1 : (2 * (b + e) - 0) ^ 2 / 4 = (b + e) ^ 2 := by ring
  have h2 : e ^ 2 / (4 * (1 / ((m + 1 : ℕ) : ℝ))) = e ^ 2 / 4 * (m + 1 : ℕ) := by
    field_simp
  rw [h1, h2] at h
  simpa using h

/-- The error of the upper bound tends to zero along the dyadic grids. -/
theorem tendsto_grid_error {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ) * (√((2 ^ k : ℕ) : ℝ) *
      Real.exp (-(c * ((2 ^ k : ℕ) : ℝ))))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) c hc
  have h2 : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine (h1.comp h2).congr fun k => ?_
  have hp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [Function.comp_apply, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp.le (by norm_num),
    neg_mul]
  norm_num

/-- The probability of staying below a level converges along the dyadic grids. -/
theorem tendsto_grid_le {a : V} (ha : ‖a‖ = 1) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun k : ℕ => (bridgeProb V).real {ω | lineGridMax a (2 ^ k) ω ≤ b}) atTop
      (𝓝 (1 - Real.exp (-b ^ 2))) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · refine Eventually.of_forall fun k => ?_
    linarith [one_le_grid_add ha hb (pow_ne_zero k two_ne_zero)]
  · have hc : Tendsto (fun e : ℝ => 1 - Real.exp (-(b + e) ^ 2)) (𝓝[>] 0)
        (𝓝 (1 - Real.exp (-b ^ 2))) := by
      have : Continuous fun e : ℝ => 1 - Real.exp (-(b + e) ^ 2) := by fun_prop
      have h := this.tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨e, he, hpos⟩ := ((hc.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    have hpos' : 0 < e := hpos
    have hq := (tendsto_grid_error (c := e ^ 2 / 4) (by positivity)).eventually
      (gt_mem_nhds (sub_pos.mpr he))
    filter_upwards [hq] with k hk
    linarith [grid_add_le ha hb hpos'.le (pow_ne_zero k two_ne_zero)]

/-- The tail of a grid maximum in complementary form. -/
theorem grid_gt_eq (a : V) (n : ℕ) (b : ℝ) :
    (bridgeProb V).real {ω | b < lineGridMax a n ω} =
      1 - (bridgeProb V).real {ω | lineGridMax a n ω ≤ b} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext ω
  simp

/-- The law of the union of the grid events. -/
theorem measure_iUnion_line {a : V} (ha : ‖a‖ = 1) {b : ℝ} (hb : 0 ≤ b) :
    (bridgeProb V).real (⋃ k : ℕ, {ω | b < lineGridMax a (2 ^ k) ω}) = Real.exp (-b ^ 2) := by
  have hmono : Monotone fun k : ℕ => {ω | b < lineGridMax a (2 ^ k) ω} :=
    fun k l hkl ω hω => lt_of_lt_of_le hω (monotone_lineGridMax a ω hkl)
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top (bridgeProb V) _)).comp
    (tendsto_measure_iUnion_atTop (μ := bridgeProb V) hmono)
  have h2 := (tendsto_grid_le ha hb).const_sub 1
  rw [sub_sub_cancel] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun k => (grid_gt_eq a (2 ^ k) b).symm)

/-- Almost surely the dyadic grid maxima on a unit vector are bounded. -/
theorem ae_bddAbove_unit {a : V} (ha : ‖a‖ = 1) :
    ∀ᵐ ω ∂bridgeProb V, BddAbove (Set.range fun k : ℕ => lineGridMax a (2 ^ k) ω) := by
  rw [ae_iff]
  have hl : Tendsto (fun r : ℕ => ENNReal.ofReal (Real.exp (-(r : ℝ) ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => (r : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    have h3 := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)
    rwa [ENNReal.ofReal_zero] at h3
  refine le_antisymm (ge_of_tendsto' hl fun r => ?_) zero_le
  rw [← measure_iUnion_line ha r.cast_nonneg, ofReal_measureReal]
  refine measure_mono fun ω hω => ?_
  by_contra hnot
  refine hω ⟨(r : ℝ), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact not_lt.mp fun h => hnot (Set.mem_iUnion.mpr ⟨k, h⟩)

/-- Almost surely the dyadic grid maxima converge to the projected maximum. -/
theorem ae_tendsto_lineGridMax (a : V) :
    ∀ᵐ ω ∂bridgeProb V,
      Tendsto (fun k : ℕ => lineGridMax a (2 ^ k) ω) atTop (𝓝 (lineMax a ω)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · refine Eventually.of_forall fun ω => ?_
    simp [lineMax, lineGridMax]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr h0
  have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have ha : a = ‖a‖ • ‖a‖⁻¹ • a := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  filter_upwards [ae_bddAbove_unit hu] with ω hω
  have h := (tendsto_atTop_ciSup (monotone_lineGridMax _ ω) hω).const_mul ‖a‖
  have h1 : ‖a‖ * lineMax (‖a‖⁻¹ • a) ω = lineMax a ω := by
    rw [← lineMax_smul hn.le, ← ha]
  have h2 (k : ℕ) : ‖a‖ * lineGridMax (‖a‖⁻¹ • a) (2 ^ k) ω = lineGridMax a (2 ^ k) ω := by
    rw [lineGridMax, Real.mul_iSup_of_nonneg hn.le]
    simp only [← real_inner_smul_left]
    rw [← ha, lineGridMax]
  rw [← h1]
  exact h.congr h2

/-- The law of the projected maximum on a unit vector. -/
theorem measure_lineMax_gt {a : V} (ha : ‖a‖ = 1) {b : ℝ} (hb : 0 ≤ b) :
    (bridgeProb V).real {ω | b < lineMax a ω} = Real.exp (-b ^ 2) := by
  rw [← measure_iUnion_line ha hb]
  refine measureReal_congr ?_
  filter_upwards [ae_bddAbove_unit ha] with ω hω
  refine propext ?_
  have h : (b < lineMax a ω) ↔ ω ∈ ⋃ k : ℕ, {ω | b < lineGridMax a (2 ^ k) ω} := by
    rw [Set.mem_iUnion]
    exact lt_ciSup_iff hω
  exact h

end HearingTetrahedra.BridgeLaw
