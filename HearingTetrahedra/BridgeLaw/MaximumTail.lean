import HearingTetrahedra.BridgeLaw.GridLaw
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A uniform sub-Gaussian tail for the bridge maxima on grids

An exponential inequality for the running maximum of a Gaussian walk is proved by
induction on the first increment.  Applied to the process on a regular grid it
bounds the sum of the projected bridge maxima, with constants that do not depend
on the grid.
-/

noncomputable section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The exponential moment of the Gaussian law. -/
theorem lintegral_exp_inner {s : ℝ} (hs : 0 < s) (a : V) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ⟪a, x⟫) ∂gaussMeasure V s =
      ENNReal.ofReal (Real.exp (s * ‖a‖ ^ 2)) := by
  rw [gaussMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussDensity s)
    (by fun_prop)]
  have he (x : V) : (gaussDensity s * (fun x : V => ENNReal.ofReal (Real.exp ⟪a, x⟫)) : V → ℝ≥0∞) x =
      gaussDensity s (x - (2 * s) • a) * ENNReal.ofReal (Real.exp (s * ‖a‖ ^ 2)) := by
    rw [Pi.mul_apply, gaussDensity, gaussDensity,
      ← ENNReal.ofReal_mul (gaussKernel_nonneg hs _), gaussKernel_mul_exp hs,
      ENNReal.ofReal_mul (gaussKernel_nonneg hs _)]
  rw [lintegral_congr he, lintegral_mul_const _ (by fun_prop),
    lintegral_sub_right_eq_self (fun x : V => gaussDensity s x), lintegral_gaussDensity hs,
    one_mul]

/-- The walk reaches level `r` in the direction `a` at some time. -/
def reaches (n : ℕ) (a : V) (r : ℝ) : Set (Fin n → V) :=
  {d | ∃ j : Fin (n + 1), r ≤ ⟪a, Fin.partialSum d j⟫}

/-- Reaching a level is a measurable event. -/
theorem measurableSet_reaches (n : ℕ) (a : V) (r : ℝ) : MeasurableSet (reaches n a r) := by
  rw [reaches, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const
      ((continuous_const.inner continuous_id).measurable.comp (measurable_partialSum j))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A positive level is reached after the first increment. -/
theorem cons_mem_reaches {n : ℕ} {a : V} {r : ℝ} (hr : 0 < r) (x : V) (d : Fin n → V) :
    (Fin.cons x d : Fin (n + 1) → V) ∈ reaches (n + 1) a r ↔ d ∈ reaches n a (r - ⟪a, x⟫) := by
  constructor
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.cases (fun h => ?_) (fun k h => ⟨k, ?_⟩) j
    · rw [Fin.partialSum_zero, inner_zero_right] at h
      exact absurd h hr.not_ge
    · rw [Fin.partialSum_succ', Fin.cons_zero, Fin.tail_cons, inner_add_right] at h
      linarith
  · rintro ⟨k, h⟩
    refine ⟨k.succ, ?_⟩
    rw [Fin.partialSum_succ', Fin.cons_zero, Fin.tail_cons, inner_add_right]
    linarith

/-- The exponential inequality for the running maximum of a Gaussian walk. -/
theorem measure_reaches_le {s : ℝ} (hs : 0 < s) (a : V) :
    ∀ (n : ℕ) (r : ℝ), Measure.pi (fun _ : Fin n => gaussMeasure V s) (reaches n a r) ≤
      ENNReal.ofReal (Real.exp (-r + n * (s * ‖a‖ ^ 2))) := by
  have := isProbabilityMeasure_gaussMeasure (V := V) hs
  intro n
  induction n with
  | zero =>
      intro r
      rcases le_or_gt r 0 with hr | hr
      · refine prob_le_one.trans ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        rw [Nat.cast_zero, zero_mul, add_zero]
        linarith
      · have he : reaches 0 a r = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun d => ?_
          rintro ⟨j, hj⟩
          rw [Subsingleton.elim (α := Fin 1) j 0, Fin.partialSum_zero, inner_zero_right] at hj
          exact hr.not_ge hj
        rw [he, measure_empty]
        exact zero_le
  | succ n ih =>
      intro r
      rcases le_or_gt r 0 with hr | hr
      · refine prob_le_one.trans ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        have : 0 ≤ ((n + 1 : ℕ) : ℝ) * (s * ‖a‖ ^ 2) := by positivity
        linarith
      · have hS := measurableSet_reaches (n + 1) a r
        rw [← lintegral_indicator_one hS, lintegral_pi_cons _ (measurable_one.indicator hS)]
        have hin (x : V) : ∫⁻ d : Fin n → V, (reaches (n + 1) a r).indicator 1 (Fin.cons x d)
              ∂Measure.pi (fun _ => gaussMeasure V s) ≤
            ENNReal.ofReal (Real.exp (-r + n * (s * ‖a‖ ^ 2))) *
              ENNReal.ofReal (Real.exp ⟪a, x⟫) := by
          have he (d : Fin n → V) : (reaches (n + 1) a r).indicator (1 : (Fin (n + 1) → V) → ℝ≥0∞)
              (Fin.cons x d) = (reaches n a (r - ⟪a, x⟫)).indicator 1 d := by
            by_cases h : d ∈ reaches n a (r - ⟪a, x⟫)
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((cons_mem_reaches hr x d).mpr h)]
              rfl
            · rw [Set.indicator_of_notMem h,
                Set.indicator_of_notMem (mt (cons_mem_reaches hr x d).mp h)]
          rw [lintegral_congr he, lintegral_indicator_one (measurableSet_reaches n a _)]
          refine (ih _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          ring
        refine (lintegral_mono hin).trans (le_of_eq ?_)
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_inner hs,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- The process on a grid exceeds a level with sub-Gaussian probability. -/
theorem measure_motion_reaches_le {n : ℕ} (hn : n ≠ 0) (a : V) {K r : ℝ} (hK : 0 < K)
    (haK : ‖a‖ ≤ K) (hr : 0 ≤ r) :
    bridgeProb V {ω | ∃ j : Fin (n + 1), r ≤ ⟪a, motion ((j : ℝ) / n) ω⟫} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2 / (4 * K ^ 2)))) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let l : ℝ := r / (2 * K ^ 2)
  have hl : 0 ≤ l := by positivity
  have hsub : {ω : BridgeSpace V | ∃ j : Fin (n + 1), r ≤ ⟪a, motion ((j : ℝ) / n) ω⟫} ⊆
      gridIncrement 1 n ⁻¹' reaches n (l • a) (l * r) := by
    rintro ω ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [partialSum_gridIncrement, Real.sqrt_one, one_smul, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hj hl
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_gridIncrement 1 n) (measurableSet_reaches _ _ _),
    map_gridIncrement one_pos hn]
  refine (measure_reaches_le (by positivity) _ n _).trans ?_
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h1 : ‖a‖ ^ 2 ≤ K ^ 2 := by gcongr
  have h2 : (n : ℝ) * (1 / n * ‖l • a‖ ^ 2) = l ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have h3 : -(l * r) + l ^ 2 * K ^ 2 = -(r ^ 2 / (4 * K ^ 2)) := by
    simp only [l]
    field_simp
    ring
  rw [h2, ← h3]
  gcongr

variable {ι : Type*} [Fintype ι]

/-- The vector representing a slope through the inner product. -/
def slopeVector (b : AffineBasis ι ℝ V) (i : ι) : V :=
  (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (slope b i))

omit [Fintype ι] [MeasurableSpace V] [BorelSpace V] in
/-- The slope is the inner product with its vector. -/
theorem inner_slopeVector (b : AffineBasis ι ℝ V) (i : ι) (z : V) :
    ⟪slopeVector b i, z⟫ = slope b i z := by
  rw [slopeVector, InnerProductSpace.toDual_symm_apply]
  rfl

/-- A bound for the norms of all slope vectors. -/
def slopeBound (b : AffineBasis ι ℝ V) : ℝ := 1 + ∑ i, ‖slopeVector b i‖

omit [MeasurableSpace V] [BorelSpace V] in
/-- The slope bound is positive. -/
theorem slopeBound_pos (b : AffineBasis ι ℝ V) : 0 < slopeBound b := by
  unfold slopeBound
  positivity

omit [MeasurableSpace V] [BorelSpace V] in
/-- Each slope vector is controlled by the slope bound. -/
theorem norm_slopeVector_le (b : AffineBasis ι ℝ V) (i : ι) : ‖slopeVector b i‖ ≤ slopeBound b := by
  have h := Finset.single_le_sum (f := fun i => ‖slopeVector b i‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  unfold slopeBound
  linarith

/-- The rate in the tail bound for the bridge maxima. -/
def tailRate (b : AffineBasis ι ℝ V) : ℝ :=
  1 / (16 * (Fintype.card ι : ℝ) ^ 2 * slopeBound b ^ 2)

omit [MeasurableSpace V] [BorelSpace V] in
/-- The tail rate is positive. -/
theorem tailRate_pos (b : AffineBasis ι ℝ V) : 0 < tailRate b := by
  have := b.nonempty
  have := slopeBound_pos b
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold tailRate
  positivity

/-- The sum of projected bridge maxima has a sub-Gaussian tail, uniformly over grids. -/
theorem measure_gridMax_gt_le (b : AffineBasis ι ℝ V) {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    bridgeProb V {ω | r < gridMax b n ω} ≤
      ENNReal.ofReal (2 * Fintype.card ι * Real.exp (-(tailRate b * r ^ 2))) := by
  have := b.nonempty
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let q : ℝ := r / (2 * Fintype.card ι)
  have hq : 0 ≤ q := by positivity
  let E (a : V) : Set (BridgeSpace V) :=
    {ω | ∃ j : Fin (n + 1), q ≤ ⟪a, motion ((j : ℝ) / n) ω⟫}
  have hsub : {ω | r < gridMax b n ω} ⊆
      ⋃ i, (E (slopeVector b i) ∪ E (-slopeVector b i)) := by
    intro ω hω
    have hsum : ∑ _i : ι, 2 * q < ∑ i, faceMax b (fun j : Fin n => bridge ((j : ℝ) / n) ω) i := by
      have : ∑ _i : ι, 2 * q = r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [q]
        field_simp
      rw [this]
      exact hω
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hi
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : ⟪slopeVector b i, motion ((j : ℝ) / n) ω⟫ < q :=
      not_le.mp fun h => hnot.1 ⟨j.castSucc, h⟩
    have h2 : ⟪-slopeVector b i, motion 1 ω⟫ < q := by
      refine not_le.mp fun h => hnot.2 ⟨Fin.last n, ?_⟩
      rwa [Fin.val_last, div_self hp.ne']
    have hu : (j : ℝ) / n ≤ 1 := by
      rw [div_le_one hp]
      exact_mod_cast j.isLt.le
    have h3 := mul_le_mul_of_nonneg_left h2.le (grid_nonneg j)
    have h4 := mul_le_mul_of_nonneg_right hu hq
    beta_reduce at hj
    rw [← inner_slopeVector, bridge, inner_sub_right, real_inner_smul_right] at hj
    rw [inner_neg_left] at h3
    linarith
  have hE (a : V) (ha : ‖a‖ ≤ slopeBound b) : bridgeProb V (E a) ≤
      ENNReal.ofReal (Real.exp (-(tailRate b * r ^ 2))) := by
    refine (measure_motion_reaches_le hn a (slopeBound_pos b) ha hq).trans (le_of_eq ?_)
    have := (slopeBound_pos b).ne'
    congr 3
    simp only [q, tailRate]
    field_simp
    ring
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hb (i : ι) : bridgeProb V (E (slopeVector b i) ∪ E (-slopeVector b i)) ≤
      2 * ENNReal.ofReal (Real.exp (-(tailRate b * r ^ 2))) := by
    rw [two_mul]
    refine (measure_union_le _ _).trans (add_le_add (hE _ (norm_slopeVector_le b i)) (hE _ ?_))
    rw [norm_neg]
    exact norm_slopeVector_le b i
  refine (Finset.sum_le_sum fun i _ => hb i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

end HearingTetrahedra.BridgeLaw
