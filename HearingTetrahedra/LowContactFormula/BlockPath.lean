import HearingTetrahedra.BridgeGerm.CellOverlap
import HearingTetrahedra.BridgeGerm.ModelAmplitude

/-!
# Cells of a path with constant drift

The labels of one block see the same path with constant drift.  The expected product
of suprema over unit cells is the exponential of an explicit exponent, up to a
constant.  If one label is asked to be large in two cells, the exponent is the mean
of the two exponents minus a multiple of the distance of the cells.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Type*} [Fintype L]

/-- The logarithm of the normalizer of a set of labels at the half-drift `w`. -/
def subsetExponent (b : L → V) (w : V) (J : Finset L) : ℝ :=
  2 * ⟪w, ∑ i ∈ J, b i⟫ + ‖∑ i ∈ J, b i‖ ^ 2

/-- The exponent of a placement of the labels. -/
def placeExponent (b : L → V) (w : V) (S : L → ℕ) : ℝ :=
  ∑ i, 2 * S i * ⟪w, b i⟫ + ∑ i, ∑ j, min (S i : ℝ) (S j) * ⟪b i, b j⟫

/-- The value of the drifted path in a direction. -/
def freeValue (w x : V) (s : ℝ) (ω : BridgeSpace V) : ℝ :=
  noise (timeBasis V) (increment s 0 x) ω + 2 * s * ⟪w, x⟫

/-- The supremum over `[j, j + 1)` of the exponential of the drifted path. -/
def freeCell (w x : V) (j : ℕ) (ω : BridgeSpace V) : ℝ≥0∞ :=
  ⨆ q : UnitTime, ENNReal.ofReal (Real.exp (freeValue w x (j + (q : ℚ)) ω))

@[fun_prop]
theorem measurable_freeCell (w x : V) (j : ℕ) : Measurable (freeCell w x j) :=
  Measurable.iSup fun _ => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((measurable_noise _ _).add_const _))

/-- Inner products of increments from the start. -/
theorem inner_start {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : V) :
    ⟪increment u 0 x, increment v 0 y⟫ = 2 * min u v * ⟪x, y⟫ := by
  rw [inner_increment hu le_rfl hv le_rfl, min_eq_right hu, min_eq_left hv, min_self]
  ring

theorem increment_smul (u v r : ℝ) (x : V) : increment u v (r • x) = r • increment u v x := by
  simp only [increment, Finset.smul_sum, smul_smul, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

/-- The exponent is the exponential moment of the values at the places. -/
theorem placeExponent_eq (b : L → V) (w : V) (S : L → ℕ) : placeExponent b w S =
    ∑ i, 2 * S i * ⟪w, b i⟫ + ‖∑ i, increment (S i : ℝ) 0 (b i)‖ ^ 2 / 2 := by
  rw [placeExponent, ← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_start (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

/-- The increments inside the cells. -/
def freeVector (b : L → V) (S : L → ℕ) (p : L × UnitTime) : TimeSpace V :=
  increment (S p.1 + (p.2 : ℚ)) (S p.1) (b p.1)

theorem increment_sub_start (u v : ℝ) (x : V) :
    increment u 0 x - increment v 0 x = increment u v x := by
  simp only [increment, ← Finset.sum_sub_distrib, ← smul_sub]
  exact Finset.sum_congr rfl fun c _ => by rw [sub_sub_sub_cancel_right]

/-- A product of cell suprema in terms of the values at the left ends. -/
theorem ae_prod_freeCell_eq (b : L → V) (w : V) (S : L → ℕ) : ∀ᵐ ω ∂bridgeProb V,
    ∏ l, freeCell w (b l) (S l) ω = ENNReal.ofReal (Real.exp (∑ l, 2 * S l * ⟪w, b l⟫)) *
      (ENNReal.ofReal (Real.exp (noise (timeBasis V) (∑ l, increment (S l : ℝ) 0 (b l)) ω)) *
        supProduct fun p : L × UnitTime => noise (timeBasis V) (freeVector b S p) ω +
          2 * (p.2 : ℚ) * ⟪w, b p.1⟫) := by
  have := Finite.to_countable (α := L)
  have hk : ∀ᵐ ω ∂bridgeProb V, ∀ p : L × UnitTime,
      noise (timeBasis V) (freeVector b S p) ω =
        noise (timeBasis V) (increment (S p.1 + (p.2 : ℚ) : ℝ) 0 (b p.1)) ω -
          noise (timeBasis V) (increment (S p.1 : ℝ) 0 (b p.1)) ω :=
    ae_all_iff.mpr fun p => by
      rw [freeVector, ← increment_sub_start]
      exact noise_sub (timeBasis V) _ _
  filter_upwards [hk, ae_noise_sum (timeBasis V) fun l => increment (S l : ℝ) 0 (b l)] with ω h1 h2
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← Finset.sum_add_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp only [supProduct, h1]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [freeCell, ENNReal.mul_iSup]
  refine iSup_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, freeValue]
  congr 2
  ring

/-- **The expected product of cell suprema.** -/
theorem exists_lintegral_prod_freeCell_le (b : L → V) (W : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (w : V) (S : L → ℕ), ‖w‖ ≤ W →
      ∫⁻ ω, ∏ l, freeCell w (b l) (S l) ω ∂bridgeProb V ≤
        C * ENNReal.ofReal (Real.exp (placeExponent b w S)) := by
  borelize V
  have := Finite.to_countable (α := L)
  obtain ⟨D, hD, hDle⟩ := exists_lintegral_prod_iSup_exp_noise_le b
  let B : L → ℝ := fun l => ∑ m, 2 * (‖b m‖ * ‖b l‖)
  let B' : L → ℝ := fun l => 2 * (W * ‖b l‖)
  refine ⟨(∏ l, ENNReal.ofReal (Real.exp (B' l))) *
    ((∏ l, ENNReal.ofReal (Real.exp (B l))) * D),
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun l _ => ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun l _ => ENNReal.ofReal_ne_top) hD),
    fun w S hw => ?_⟩
  have hW : 0 ≤ W := (norm_nonneg w).trans hw
  have hq0 (q : UnitTime) : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
  have hq1 (q : UnitTime) : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
  have hS0 (l : L) : (0 : ℝ) ≤ S l := Nat.cast_nonneg _
  have hB (p : L × UnitTime) :
      ⟪∑ l, increment (S l : ℝ) 0 (b l), freeVector b S p⟫ ≤ B p.1 := by
    refine (le_abs_self _).trans ?_
    rw [sum_inner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have h0 := hq0 p.2
    have h1 := hq1 p.2
    rw [freeVector, inner_increment (hS0 m) le_rfl (add_nonneg (hS0 _) h0) (hS0 _), abs_mul,
      min_eq_left (add_nonneg (hS0 p.1) h0), min_eq_left (hS0 p.1), sub_self, sub_zero, abs_mul,
      abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_real_inner_le_norm _ _)
    have h2 : min (S m : ℝ) (S p.1) ≤ min (S m : ℝ) (S p.1 + (p.2 : ℚ)) :=
      min_le_min le_rfl (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    rcases le_total (S m : ℝ) (S p.1) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (S m : ℝ) (S p.1 + (p.2 : ℚ))]
    · rw [min_eq_right h]
      linarith [min_le_right (S m : ℝ) (S p.1 + (p.2 : ℚ))]
  have hB' (p : L × UnitTime) : 2 * ((p.2 : ℚ) : ℝ) * ⟪w, b p.1⟫ ≤ B' p.1 := by
    have h1 : ⟪w, b p.1⟫ ≤ W * ‖b p.1‖ := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    have h2 : 0 ≤ W * ‖b p.1‖ := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 (hq0 p.2)
    have h4 := mul_le_mul_of_nonneg_right (hq1 p.2) h2
    simp only [B']
    linarith
  refine (lintegral_congr_ae (ae_prod_freeCell_eq b w S)).trans_le ?_
  have hsup : Measurable fun ω => supProduct fun p : L × UnitTime =>
      noise (timeBasis V) (freeVector b S p) ω :=
    measurable_supProduct.comp (measurable_pi_lambda _ fun p => measurable_noise _ _)
  have hexp : Measurable fun ω => ENNReal.ofReal (Real.exp (noise (timeBasis V)
      (∑ l, increment (S l : ℝ) 0 (b l)) ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_noise _ _))
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (∑ l, 2 * S l * ⟪w, b l⟫)) *
          ∏ l, ENNReal.ofReal (Real.exp (B' l))) *
            (ENNReal.ofReal (Real.exp (noise (timeBasis V) (∑ l, increment (S l : ℝ) 0 (b l)) ω)) *
              supProduct fun p : L × UnitTime => noise (timeBasis V) (freeVector b S p) ω)
                ∂bridgeProb V := by
        refine lintegral_mono fun ω => ?_
        beta_reduce
        rw [mul_assoc (ENNReal.ofReal (Real.exp (∑ l, 2 * S l * ⟪w, b l⟫)))]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm]
        exact mul_le_mul_right (supProduct_shift_le _ _ hB') _
    _ = (ENNReal.ofReal (Real.exp (∑ l, 2 * S l * ⟪w, b l⟫)) *
          ∏ l, ENNReal.ofReal (Real.exp (B' l))) *
            ∫⁻ ω, (ENNReal.ofReal (Real.exp (noise (timeBasis V)
              (∑ l, increment (S l : ℝ) 0 (b l)) ω)) *
                supProduct fun p : L × UnitTime => noise (timeBasis V) (freeVector b S p) ω)
                  ∂bridgeProb V := lintegral_const_mul _ (hexp.mul hsup)
    _ ≤ (ENNReal.ofReal (Real.exp (∑ l, 2 * S l * ⟪w, b l⟫)) *
          ∏ l, ENNReal.ofReal (Real.exp (B' l))) *
            (ENNReal.ofReal (Real.exp (‖∑ l, increment (S l : ℝ) 0 (b l)‖ ^ 2 / 2)) *
              ((∏ l, ENNReal.ofReal (Real.exp (B l))) * D)) := by
        refine mul_le_mul_right ((lintegral_exp_mul_le (timeBasis V) _ (freeVector b S)
          measurable_supProduct fun y => supProduct_shift_le y _ hB).trans ?_) _
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        refine hDle 0 (fun l q => freeVector b S (l, q)) le_rfl zero_le_one fun l p q => ?_
        have hp := hq0 p
        have hq := hq0 q
        have hs := hS0 l
        simp only [freeVector]
        rw [inner_increment (add_nonneg hs hp) hs (add_nonneg hs hq) hs, min_add_add_left,
          min_eq_right (by linarith : (S l : ℝ) ≤ S l + (p : ℚ)),
          min_eq_left (by linarith : (S l : ℝ) ≤ S l + (q : ℚ)), min_self]
        ring
    _ = _ := by
        rw [placeExponent_eq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

/-- A cell supremum is the square of the one with half the direction. -/
theorem ae_freeCell_eq_mul_self (w x : V) (j : ℕ) : ∀ᵐ ω ∂bridgeProb V, freeCell w x j ω =
    freeCell w ((1 / 2 : ℝ) • x) j ω * freeCell w ((1 / 2 : ℝ) • x) j ω := by
  have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ q : UnitTime,
      freeValue w ((1 / 2 : ℝ) • x) (j + (q : ℚ)) ω = 1 / 2 * freeValue w x (j + (q : ℚ)) ω := by
    refine ae_all_iff.mpr fun q => ?_
    have h2 := Lp.coeFn_smul (1 / 2 : ℝ) (noise (timeBasis V) (increment (j + (q : ℚ) : ℝ) 0 x))
    rw [← map_smul, ← increment_smul] at h2
    filter_upwards [h2] with ω h3
    rw [freeValue, h3, Pi.smul_apply, smul_eq_mul, freeValue, real_inner_smul_right]
    ring
  filter_upwards [h1] with ω h2
  rw [← sq, freeCell, freeCell, ENNReal.iSup_pow]
  refine iSup_congr fun q => ?_
  rw [h2 q, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ V] in
/-- A linear function of the labels, summed over labels of which one is split. -/
private theorem sum_split [DecidableEq L] (b : L → V) (S : L → ℕ) (i : L) (k : ℕ) {M : Type*}
    [AddCommGroup M] [Module ℝ M] (f : ℕ → V → M)
    (hf : ∀ n x, f n ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • f n x) :
    ∑ l, f (splitPosition S k l) (splitLabel b i l) =
      (1 / 2 : ℝ) • (∑ l, f (S l) (b l) + ∑ l, f (Function.update S i k l) (b l)) := by
  rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun l => f (S l) (b l)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun l => f (Function.update S i k l) (b l))
      (Finset.mem_univ i)]
  have h1 : ∑ l ∈ Finset.univ.erase i,
      f (splitPosition S k (some l)) (splitLabel b i (some l)) =
        ∑ l ∈ Finset.univ.erase i, f (S l) (b l) :=
    Finset.sum_congr rfl fun l hl => by
      simp only [splitPosition, splitLabel, if_neg (Finset.ne_of_mem_erase hl)]
  have h2 : ∑ l ∈ Finset.univ.erase i, f (Function.update S i k l) (b l) =
      ∑ l ∈ Finset.univ.erase i, f (S l) (b l) :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [h1, h2, Function.update_self]
  simp only [splitPosition, splitLabel, if_true, hf]
  module

/-- The exponent of a placement in which one label is split into two halves. -/
theorem placeExponent_split [DecidableEq L] (b : L → V) (w : V) (S : L → ℕ) (i : L) (k : ℕ) :
    placeExponent (splitLabel b i) w (splitPosition S k) =
      (placeExponent b w S + placeExponent b w (Function.update S i k)) / 2 -
        |(S i : ℝ) - k| * ‖b i‖ ^ 2 / 4 := by
  have h1 := sum_split b S i k (fun n x => 2 * (n : ℝ) * ⟪w, x⟫) fun n x => by
    rw [real_inner_smul_right, smul_eq_mul]
    ring
  have h2 := sum_split b S i k (fun n x => increment (n : ℝ) 0 x) fun n x => increment_smul _ _ _ _
  rw [placeExponent_eq, placeExponent_eq, placeExponent_eq, h1, h2, norm_smul, mul_pow,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  have h3 := parallelogram_law_with_norm ℝ (∑ l, increment (S l : ℝ) 0 (b l))
    (∑ l, increment (Function.update S i k l : ℝ) 0 (b l))
  have h4 : ∑ l, increment (S l : ℝ) 0 (b l) - ∑ l, increment (Function.update S i k l : ℝ) 0 (b l)
      =
      increment (S i : ℝ) k (b i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun l _ hl => by
      rw [Function.update_of_ne hl, sub_self]) (fun h => absurd (Finset.mem_univ i) h),
      Function.update_self, increment_sub_start]
  have h5 : ‖increment (S i : ℝ) k (b i)‖ ^ 2 = 2 * |(S i : ℝ) - k| * ‖b i‖ ^ 2 := by
    have hs : (0 : ℝ) ≤ S i := Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_increment hs hk hs hk, real_inner_self_eq_norm_sq,
      min_self, min_self]
    rcases le_total (S i : ℝ) k with h | h
    · rw [min_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      ring
  rw [h4] at h3
  linear_combination (1 / 8 : ℝ) * h3 - (1 / 8 : ℝ) * h5

/-- **One label in two cells.** -/
theorem exists_freeCell_overlap_le [DecidableEq L] (b : L → V) (W : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (w : V) (S : L → ℕ) (i : L) (k : ℕ), ‖w‖ ≤ W →
      ∫⁻ ω, min (freeCell w (b i) (S i) ω) (freeCell w (b i) k ω) *
          ∏ l ∈ Finset.univ.erase i, freeCell w (b l) (S l) ω ∂bridgeProb V ≤
        C * ENNReal.ofReal (Real.exp
          ((placeExponent b w S + placeExponent b w (Function.update S i k)) / 2 -
            |(S i : ℝ) - k| * ‖b i‖ ^ 2 / 4)) := by
  choose C hC h using fun i => exists_lintegral_prod_freeCell_le (splitLabel b i) W
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.mpr fun i _ => hC i, fun w S i k hw => ?_⟩
  rw [← placeExponent_split]
  refine le_trans (lintegral_mono_ae ?_) ((h i w _ hw).trans (mul_le_mul_left
    (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ i)) _))
  filter_upwards [ae_freeCell_eq_mul_self w (b i) (S i), ae_freeCell_eq_mul_self w (b i) k]
    with ω h1 h2
  rw [Fintype.prod_option, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  refine mul_le_mul' ?_ (le_of_eq (Finset.prod_congr rfl fun l hl => ?_))
  · refine (min_le_mul_of_sq h1 h2).trans (le_of_eq ?_)
    simp only [splitPosition, splitLabel, if_true]
    exact mul_comm _ _
  · simp only [splitPosition, splitLabel, if_neg (Finset.ne_of_mem_erase hl)]

end HearingTetrahedra.LowContactFormula
