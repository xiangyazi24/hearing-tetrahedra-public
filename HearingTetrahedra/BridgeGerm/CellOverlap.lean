import HearingTetrahedra.BridgeGerm.CellProduct

/-!
# Two cells of the same label

When the maximum of one label is taken in two cells at once, the expected product is smaller than
the exponential moment at the anchors by a factor exponential in the distance between the cells.
The minimum of two numbers is bounded by the product of their square roots, which splits the label
into two labels of half the size.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- The minimum of two numbers is at most the product of numbers with these squares. -/
theorem min_le_mul_of_sq {x y p q : ℝ≥0∞} (hx : x = p * p) (hy : y = q * q) :
    min x y ≤ p * q := by
  rw [hx, hy]
  rcases le_total p q with h | h
  · exact (min_le_left _ _).trans (mul_le_mul' le_rfl h)
  · exact (min_le_right _ _).trans (mul_le_mul' h le_rfl)

/-- The representing vectors are homogeneous in the direction. -/
theorem pathVector_smul (N s r : ℝ) (x : V) : pathVector N s (r • x) = r • pathVector N s x := by
  have hi (u w : ℝ) : increment (V := V) u w (r • x) = r • increment u w x := by
    simp only [increment, Finset.smul_sum, smul_smul, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [pathVector, pathVector, hi, hi, smul_sub, smul_comm]

/-- The labels in which one label is split into two halves. -/
def splitLabel (a : I → V) (i : I) : Option I → V
  | none => (1 / 2 : ℝ) • a i
  | some l => if l = i then (1 / 2 : ℝ) • a i else a l

/-- The positions in which the second half of the split label has its own cell. -/
def splitPosition (t : I → ℕ) (k : ℕ) : Option I → ℕ
  | none => k
  | some l => t l

/-- The score of the split labels is the mean of two scores. -/
theorem sum_splitLabel (N : ℝ) (a : I → V) (t : I → ℕ) (i : I) (k : ℕ) :
    ∑ l, pathVector N (splitPosition t k l) (splitLabel a i l) =
      (1 / 2 : ℝ) • (∑ l, pathVector N (t l) (a l) +
        ∑ l, pathVector N (Function.update t i k l) (a l)) := by
  rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun l => pathVector N (t l) (a l)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun l => pathVector N (Function.update t i k l) (a l))
      (Finset.mem_univ i)]
  have h1 : ∑ l ∈ Finset.univ.erase i,
      pathVector N (splitPosition t k (some l)) (splitLabel a i (some l)) =
        ∑ l ∈ Finset.univ.erase i, pathVector N (t l) (a l) :=
    Finset.sum_congr rfl fun l hl => by
      simp only [splitPosition, splitLabel, if_neg (Finset.ne_of_mem_erase hl)]
  have h2 : ∑ l ∈ Finset.univ.erase i, pathVector N (Function.update t i k l) (a l) =
      ∑ l ∈ Finset.univ.erase i, pathVector N (t l) (a l) :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [h1, h2, Function.update_self]
  simp only [splitPosition, splitLabel, if_true, pathVector_smul]
  module

omit [Fintype I] [DecidableEq I] in
/-- A cell supremum is the square of the one with half the direction. -/
theorem ae_cell_eq_mul_self (N : ℝ) (x : V) (j : ℕ) :
    ∀ᵐ ω ∂bridgeProb V, cell N x j ω =
      cell N ((1 / 2 : ℝ) • x) j ω * cell N ((1 / 2 : ℝ) • x) j ω := by
  have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ q : UnitTime,
      value N ((1 / 2 : ℝ) • x) (j + (q : ℚ)) ω = 1 / 2 * value N x (j + (q : ℚ)) ω := by
    refine ae_all_iff.mpr fun q => ?_
    have h2 := Lp.coeFn_smul (1 / 2 : ℝ) (noise (timeBasis V) (pathVector N (j + (q : ℚ)) x))
    rw [← map_smul, ← pathVector_smul] at h2
    filter_upwards [h2] with ω h3
    rw [value, h3, Pi.smul_apply, smul_eq_mul, value]
  filter_upwards [h1] with ω h2
  rw [← sq, cell, cell, ENNReal.iSup_pow]
  refine iSup_congr fun q => ?_
  rw [h2 q, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- The expected product with one label in two cells is bounded by the exponential of the mean of
the two rates minus an eighth of the squared distance of the two scores. -/
theorem exists_lintegral_overlap_le (a : I → V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (t : I → ℕ) (i : I) (k : ℕ), (∀ l, t l < N) → k < N →
      ∫⁻ ω, min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
          ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω ∂bridgeProb V ≤
        C * ENNReal.ofReal (Real.exp
          ((‖∑ l, pathVector N (t l) (a l)‖ ^ 2 / 2 +
            ‖∑ l, pathVector N (Function.update t i k l) (a l)‖ ^ 2 / 2) / 2 -
              (|(t i : ℝ) - k| - ((t i : ℝ) - k) ^ 2 / N) * ‖a i‖ ^ 2 / 4)) := by
  choose C hC h using fun i => exists_lintegral_prod_cell_le (splitLabel a i)
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.mpr fun i _ => hC i, fun N t i k ht hk => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hk
  have hs (l : Option I) : splitPosition t k l < N := by
    cases l with
    | none => exact hk
    | some l => exact ht l
  have hrate : ‖∑ l, pathVector N (splitPosition t k l) (splitLabel a i l)‖ ^ 2 / 2 =
      (‖∑ l, pathVector N (t l) (a l)‖ ^ 2 / 2 +
        ‖∑ l, pathVector N (Function.update t i k l) (a l)‖ ^ 2 / 2) / 2 -
          (|(t i : ℝ) - k| - ((t i : ℝ) - k) ^ 2 / N) * ‖a i‖ ^ 2 / 4 := by
    have h1 := norm_sq_pathVector_sub hN
      (⟨Nat.cast_nonneg _, by exact_mod_cast (ht i).le⟩ : (t i : ℝ) ∈ Set.Icc (0 : ℝ) N)
      (⟨Nat.cast_nonneg _, by exact_mod_cast hk.le⟩ : (k : ℝ) ∈ Set.Icc (0 : ℝ) N) (a i)
    have h2 : ∑ l, pathVector N (t l) (a l) - ∑ l, pathVector N (Function.update t i k l) (a l) =
        pathVector N (t i) (a i) - pathVector N k (a i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun l _ hl => by
        rw [Function.update_of_ne hl, sub_self]) (fun h => absurd (Finset.mem_univ i) h),
        Function.update_self]
    rw [← h2] at h1
    have h3 := parallelogram_law_with_norm ℝ (∑ l, pathVector N (t l) (a l))
      (∑ l, pathVector N (Function.update t i k l) (a l))
    rw [sum_splitLabel, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  rw [← hrate]
  refine le_trans (lintegral_mono_ae ?_) ((h i N _ hs).trans (mul_le_mul_left
    (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ i)) _))
  filter_upwards [ae_cell_eq_mul_self N (a i) (t i), ae_cell_eq_mul_self N (a i) k] with ω h1 h2
  rw [Fintype.prod_option, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  refine mul_le_mul' ?_ (le_of_eq (Finset.prod_congr rfl fun l hl => ?_))
  · refine (min_le_mul_of_sq h1 h2).trans (le_of_eq ?_)
    simp only [splitPosition, splitLabel, if_true]
    exact mul_comm _ _
  · simp only [splitPosition, splitLabel, if_neg (Finset.ne_of_mem_erase hl)]

end HearingTetrahedra.BridgeGerm
