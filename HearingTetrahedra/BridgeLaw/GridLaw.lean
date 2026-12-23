import HearingTetrahedra.BridgeLaw.Process
import HearingTetrahedra.BridgeLaw.SimplexCut

/-!
# The bridge on a regular grid and the finite cyclic identity

Scaled increments of the process over a regular grid are independent Gaussian
vectors.  Their closed loop is the scaled bridge at the grid times.  This gives
the exact formula for the cyclic Gaussian integral over a simplex in terms of the
sum of the maxima of the bridge projected to the slopes of the simplex.
-/

noncomputable section

open MeasureTheory Module ProbabilityTheory WithLp
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Scaled increments of the process between consecutive grid times. -/
def gridIncrement (t : ℝ) (n : ℕ) (ω : BridgeSpace V) (j : Fin n) : V :=
  √t • (motion (((j : ℝ) + 1) / n) ω - motion ((j : ℝ) / n) ω)

/-- The overlap of two grid intervals. -/
theorem grid_overlap {n : ℕ} (hn : n ≠ 0) (j k : Fin n) :
    min (((j : ℝ) + 1) / n) (((k : ℝ) + 1) / n) - min (((j : ℝ) + 1) / n) ((k : ℝ) / n) -
        (min ((j : ℝ) / n) (((k : ℝ) + 1) / n) - min ((j : ℝ) / n) ((k : ℝ) / n)) =
      if j = k then (n : ℝ)⁻¹ else 0 := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm (a b : ℝ) : min (a / n) (b / n) = min a b / n := (min_div_div_right hp.le a b)
  simp_rw [hm]
  rcases lt_trichotomy j k with h | h | h
  · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [min_eq_left (by linarith), min_eq_left hle, min_eq_left (by linarith),
      min_eq_left (by linarith), if_neg h.ne]
    ring
  · subst h
    rw [min_self, min_eq_right (by linarith), min_eq_left (by linarith), min_self, if_pos rfl]
    ring
  · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right hle,
      min_eq_right (by linarith), if_neg h.ne']
    ring

/-- Grid times are nonnegative. -/
theorem grid_nonneg {n : ℕ} (j : Fin n) : 0 ≤ (j : ℝ) / n := by positivity

/-- Partial sums of the increments are the scaled process. -/
theorem partialSum_gridIncrement (t : ℝ) (n : ℕ) (ω : BridgeSpace V) (i : Fin (n + 1)) :
    Fin.partialSum (gridIncrement t n ω) i = √t • motion ((i : ℝ) / n) ω := by
  refine Fin.induction ?_ (fun k hk => ?_) i
  · simp
  · rw [Fin.partialSum_succ, hk, gridIncrement, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, smul_sub, add_sub_cancel]

/-- The closed loop of the increments is the scaled bridge at the grid times. -/
theorem loop_gridIncrement (t : ℝ) {n : ℕ} (hn : n ≠ 0) (ω : BridgeSpace V) :
    loop (gridIncrement t n ω) = fun j : Fin n => √t • bridge ((j : ℝ) / n) ω := by
  funext j
  rw [loop, partialSum_gridIncrement, partialSum_gridIncrement, Fin.val_castSucc, Fin.val_last,
    div_self (Nat.cast_ne_zero.mpr hn), bridge, smul_sub, smul_comm]

variable [MeasurableSpace V] [BorelSpace V]

/-- The grid increments are measurable. -/
theorem measurable_gridIncrement (t : ℝ) (n : ℕ) :
    Measurable (gridIncrement (V := V) t n) := by
  unfold gridIncrement
  exact measurable_pi_iff.mpr fun j =>
    ((measurable_motion _).sub (measurable_motion _)).const_smul _

/-- The grid increments are independent Gaussian vectors at the mesh time. -/
theorem map_gridIncrement {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0) :
    (bridgeProb V).map (gridIncrement t n) =
      Measure.pi fun _ : Fin n => gaussMeasure V (t / n) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs : 0 < t / n := by positivity
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  have hG := measurable_gridIncrement (V := V) t n
  have : IsProbabilityMeasure ((bridgeProb V).map (gridIncrement t n)) :=
    Measure.isProbabilityMeasure_map hG.aemeasurable
  apply (MeasurableEquiv.toLp 2 (Fin n → V)).map_measurableEquiv_injective
  have hT : Measurable (toLp 2 : (Fin n → V) → PiLp 2 fun _ : Fin n => V) :=
    (MeasurableEquiv.toLp 2 (Fin n → V)).measurable
  rw [MeasurableEquiv.coe_toLp]
  have : IsProbabilityMeasure (((bridgeProb V).map (gridIncrement t n)).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n => gaussMeasure V (t / n)).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_pi]
  simp_rw [charFun_gaussMeasure hs]
  let a (j : Fin n) : ℝ := ((j : ℝ) + 1) / n
  let h : TimeSpace V := ∑ j : Fin n, √t • increment (a j) ((j : ℝ) / n) (x j)
  have hinner : ∀ᵐ ω ∂bridgeProb V,
      ⟪toLp 2 (gridIncrement t n ω), x⟫ = noise (timeBasis V) h ω := by
    have h1 := noise_sum (timeBasis V) Finset.univ (fun _ : Fin n => √t)
      fun j => increment (a j) ((j : ℝ) / n) (x j)
    have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ j : Fin n, _ :=
      ae_all_iff.mpr fun j => inner_motion_sub (a j) ((j : ℝ) / n) (x j)
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h4]
    exact real_inner_smul_left _ _ _
  have hnorm : ‖h‖ ^ 2 = ∑ j, 2 * (t / n * ‖x j‖ ^ 2) := by
    have ha (j : Fin n) : 0 ≤ a j := by positivity
    rw [← real_inner_self_eq_norm_sq]
    simp only [h, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjk (k : Fin n) : ⟪increment (a j) ((j : ℝ) / n) (x j),
        increment (a k) ((k : ℝ) / n) (x k)⟫ =
          2 * (if j = k then (n : ℝ)⁻¹ else 0) * ⟪x j, x k⟫ := by
      rw [inner_increment (ha j) (grid_nonneg j) (ha k) (grid_nonneg k), grid_overlap hn]
    rw [Finset.sum_eq_single j]
    · rw [hjk, if_pos rfl, real_inner_self_eq_norm_sq, ← mul_assoc, Real.mul_self_sqrt ht.le]
      ring
    · intro k _ hk
      first
        | rw [hjk, if_neg hk.symm]
        | rw [real_inner_comm, hjk, if_neg hk.symm]
      ring
    · simp
  have hc : AEStronglyMeasurable
      (fun y : Fin n → V => Complex.exp (⟪toLp 2 y, x⟫ * Complex.I))
      ((bridgeProb V).map (gridIncrement t n)) := Continuous.aestronglyMeasurable (by fun_prop)
  rw [charFun_apply, integral_map hT.aemeasurable (by fun_prop),
    integral_map hG.aemeasurable hc]
  calc ∫ ω, Complex.exp (⟪toLp 2 (gridIncrement t n ω), x⟫ * Complex.I) ∂bridgeProb V
      = ∫ ω, Complex.exp (noise (timeBasis V) h ω * Complex.I) ∂bridgeProb V := by
        refine integral_congr_ae ?_
        filter_upwards [hinner] with ω hω
        rw [hω]
    _ = _ := by
        rw [integral_exp_noise, hnorm, ← Complex.exp_sum, ← Finset.mul_sum]
        congr 1
        push_cast
        rw [Finset.sum_neg_distrib]
        ring

variable {ι : Type*} [Fintype ι]

/-- The sum of the projected maxima of the bridge on the grid with `n` steps. -/
def gridMax (b : AffineBasis ι ℝ V) (n : ℕ) (ω : BridgeSpace V) : ℝ :=
  totalMax b fun j : Fin n => bridge ((j : ℝ) / n) ω

/-- The grid maximum is measurable. -/
@[fun_prop]
theorem measurable_gridMax (b : AffineBasis ι ℝ V) (n : ℕ) : Measurable (gridMax b n) :=
  (measurable_totalMax b).comp (measurable_pi_iff.mpr fun _ => measurable_bridge _)

/-- The cyclic product of heat kernels at time `s`, integrated over all positions in `U`. -/
def cyclicIntegral (U : Set V) (s : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin n => U), ∏ i, gaussKernel s (x (finRotate n i) - x i)

/-- The cyclic integral as an extended nonnegative integral. -/
theorem cyclicIntegral_eq_toReal (U : Set V) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    cyclicIntegral U s n = (∫⁻ x in Set.univ.pi (fun _ : Fin n => U),
      ∏ i, gaussDensity s (x (finRotate n i) - x i)).toReal := by
  rw [cyclicIntegral, integral_eq_lintegral_of_nonneg_ae]
  · simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussKernel_nonneg hs _]
    rfl
  · exact Filter.Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => gaussKernel_nonneg hs _
  · refine Continuous.aestronglyMeasurable ?_
    exact continuous_finsetProd _ fun i _ => (continuous_gaussKernel s).comp (by fun_prop)

/-- The truncated power of one minus the scaled grid maximum is integrable. -/
theorem integrable_truncated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    Integrable (fun ω => max (1 - r * X ω) 0 ^ d) P := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (le_max_right _ _)
    (max_le (by linarith [mul_nonneg hr (h0 ω)]) zero_le_one)

omit [MeasurableSpace V] [BorelSpace V] in
/-- The grid maximum is nonnegative, because the bridge starts at the origin. -/
theorem gridMax_nonneg (b : AffineBasis ι ℝ V) {n : ℕ} (hn : n ≠ 0) (ω : BridgeSpace V) :
    0 ≤ gridMax b n ω := by
  refine totalMax_nonneg b (j := ⟨0, Nat.pos_of_ne_zero hn⟩) ?_
  simp

/-- Exact finite identity: the normalized cyclic Gaussian integral over an open
simplex is its volume times the mean truncated power of the grid maximum. -/
theorem cyclicIntegral_openSimplex [Nontrivial V] (b : AffineBasis ι ℝ V) {n : ℕ} (hn : n ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ ((finrank ℝ V : ℝ) / 2) * cyclicIntegral (openSimplex b) (t / n) n =
      volume.real (openSimplex b) *
        ∫ ω, max (1 - √t * gridMax b n ω) 0 ^ finrank ℝ V ∂bridgeProb V := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hU := measurableSet_openSimplex b
  have h := cyclic_eq_survival hn (s := t / n) (by positivity) hU
  have hF : Measurable fun d : Fin n → V => volume (survivors (openSimplex b) (loop d)) :=
    (measurable_volume_survivors volume hU).comp measurable_loop
  rw [← map_gridIncrement ht hn, lintegral_map hF (measurable_gridIncrement t n)] at h
  have hω (ω : BridgeSpace V) :
      volume (survivors (openSimplex b) (loop (gridIncrement t n ω))) =
        ENNReal.ofReal (max (1 - √t * gridMax b n ω) 0 ^ finrank ℝ V) *
          volume (openSimplex b) := by
    rw [volume_survivors_openSimplex b hn, loop_gridIncrement t hn,
      totalMax_smul b (Real.sqrt_nonneg t)]
    rfl
  simp_rw [hω] at h
  rw [lintegral_mul_const _ (by fun_prop), mul_div_cancel₀ t hp.ne',
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_truncated (by fun_prop) (gridMax_nonneg b hn) (Real.sqrt_nonneg t) _)
      (Filter.Eventually.of_forall fun ω => by positivity)] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun ω => by positivity),
    ← cyclicIntegral_eq_toReal _ (by positivity)] at h'
  rw [h', mul_comm]
  rfl

end HearingTetrahedra.BridgeLaw
