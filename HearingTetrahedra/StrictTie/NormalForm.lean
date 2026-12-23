import HearingTetrahedra.StrictTie.HeatDefects
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Heat quantities in the strict-tie normal form

For four balanced area vectors with off-diagonal inner products `-wᵢwⱼ`, the balance relation
gives `Aᵢ² = wᵢ(W-wᵢ)`. The normalized products and the surface-area reading then have the
formulas used by the heat inverse.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie

open TetraGram
open scoped BigOperators InnerProductSpace

/-- The strict-tie normal form supplied by the complementary-sign
classification. -/
structure StrictTieShape {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The four area vectors. -/
  areaVector : Face → E
  /-- The four positive off-diagonal weights. -/
  weight : Face → ℝ
  /-- The oriented area vectors balance. -/
  balance : areaVector 0 + areaVector 1 + areaVector 2 + areaVector 3 = 0
  /-- Every weight is strictly positive. -/
  weight_pos : ∀ i, 0 < weight i
  /-- Distinct area vectors pair to minus the product of their weights. -/
  off_diagonal : ∀ i j, i ≠ j → ⟪areaVector i, areaVector j⟫_ℝ = -weight i * weight j

namespace StrictTieShape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (C : StrictTieShape (E := E))

/-- The sum of the four strict-tie weights. -/
def weightSum : ℝ := ∑ i, C.weight i

/-- The normalized weights whose sum is one. -/
def normalizedWeight (i : Face) : ℝ := C.weight i / C.weightSum

/-- The product of the original weights. -/
def weightProduct : ℝ := ∏ i, C.weight i

/-- The product of the complementary sums `W-wᵢ`. -/
def complementWeightProduct : ℝ := ∏ i, (C.weightSum - C.weight i)

/-- The product of the normalized weights. -/
def normalizedProduct : ℝ := ∏ i, C.normalizedWeight i

/-- The product of the normalized complementary weights. -/
def normalizedComplementProduct : ℝ := ∏ i, (1 - C.normalizedWeight i)

/-- Strict positivity of the weight sum. -/
theorem weightSum_pos : 0 < C.weightSum :=
  Finset.sum_pos (fun i _ => C.weight_pos i) Finset.univ_nonempty

/-- Balance gives the diagonal Gram entries in terms of the weights. -/
theorem norm_sq (i : Face) :
    ‖C.areaVector i‖ ^ 2 = C.weight i * (C.weightSum - C.weight i) := by
  have hb : ∑ j, ⟪C.areaVector i, C.areaVector j⟫_ℝ = 0 := by
    rw [← inner_sum, Fin.sum_univ_four, C.balance, inner_zero_right]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq] at hb
  have hoff : ∑ j ∈ Finset.univ.erase i, ⟪C.areaVector i, C.areaVector j⟫_ℝ =
      -C.weight i * (C.weightSum - C.weight i) := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i, (-C.weight i * C.weight j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact C.off_diagonal i j (Finset.mem_erase.mp hj).1.symm
      _ = -C.weight i * ∑ j ∈ Finset.univ.erase i, C.weight j := by rw [Finset.mul_sum]
      _ = _ := by rw [weightSum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [hoff] at hb
  nlinarith

/-- The erased weight sum is positive. -/
theorem weight_lt_weightSum (i : Face) : C.weight i < C.weightSum := by
  obtain ⟨j, hj⟩ := exists_ne i
  have hp : 0 < ∑ k ∈ Finset.univ.erase i, C.weight k :=
    Finset.sum_pos (fun k _ => C.weight_pos k)
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  rw [weightSum, ← sub_pos, ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact hp

/-- Each normalized weight lies strictly between zero and one. -/
theorem normalizedWeight_mem (i : Face) : C.normalizedWeight i ∈ Set.Ioo 0 1 := by
  constructor
  · exact div_pos (C.weight_pos i) C.weightSum_pos
  · exact (div_lt_one C.weightSum_pos).mpr (C.weight_lt_weightSum i)

/-- The normalized weights add up to one. -/
theorem sum_normalizedWeight : ∑ i, C.normalizedWeight i = 1 := by
  change (∑ i, C.weight i / C.weightSum) = 1
  rw [← Finset.sum_div]
  change (∑ i, C.weight i) / (∑ i, C.weight i) = 1
  exact div_self C.weightSum_pos.ne'

/-- The first normalized product is the original weight product divided by `W⁴`. -/
theorem normalizedProduct_eq : C.normalizedProduct = C.weightProduct / C.weightSum ^ 4 := by
  simp only [normalizedProduct, normalizedWeight, weightProduct, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The second normalized product is the complementary weight product divided by `W⁴`. -/
theorem normalizedComplementProduct_eq :
    C.normalizedComplementProduct = C.complementWeightProduct / C.weightSum ^ 4 := by
  have h (i : Face) : 1 - C.normalizedWeight i =
      (C.weightSum - C.weight i) / C.weightSum := by
    unfold normalizedWeight
    field_simp [C.weightSum_pos.ne']
  unfold normalizedComplementProduct complementWeightProduct
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_div_distrib]
  simp

/-- A normalized area radical squared is the corresponding normalized weight product. -/
theorem areaRadical_normalizedWeight_sq (i : Face) :
    areaRadical (C.normalizedWeight i) ^ 2 = C.normalizedWeight i * (1 - C.normalizedWeight i) :=
  Real.sq_sqrt (mul_nonneg (C.normalizedWeight_mem i).1.le (sub_nonneg.mpr (C.normalizedWeight_mem i).2.le))

/-- An area norm is the weight sum times its normalized area radical. -/
theorem norm_eq_weightSum_mul_areaRadical (i : Face) :
    ‖C.areaVector i‖ = C.weightSum * areaRadical (C.normalizedWeight i) := by
  have hs : (C.weightSum * areaRadical (C.normalizedWeight i)) ^ 2 = ‖C.areaVector i‖ ^ 2 := by
    calc
      _ = C.weightSum ^ 2 * (C.normalizedWeight i * (1 - C.normalizedWeight i)) := by
        rw [mul_pow, C.areaRadical_normalizedWeight_sq]
      _ = C.weight i * (C.weightSum - C.weight i) := by
        unfold normalizedWeight
        field_simp [C.weightSum_pos.ne']
      _ = ‖C.areaVector i‖ ^ 2 := (C.norm_sq i).symm
  exact (pow_left_inj₀ (norm_nonneg _)
    (mul_nonneg C.weightSum_pos.le (Real.sqrt_nonneg _)) (show 2 ≠ 0 by decide)).mp hs.symm

/-- Surface area divided by the weight sum is the sum of normalized area radicals. -/
theorem surface_div_weightSum {S : ℝ} (hS : S = ∑ i, ‖C.areaVector i‖) :
    S / C.weightSum = ∑ i, areaRadical (C.normalizedWeight i) := by
  rw [hS, Finset.sum_congr rfl (fun i _ => C.norm_eq_weightSum_mul_areaRadical i),
    ← Finset.mul_sum, mul_div_cancel_left₀ _ C.weightSum_pos.ne']

/-- The Crelle defect for the common negative strict-tie numerator is the
square of the weight product. -/
theorem heatDefect_eq_weightProduct_sq {P D R : ℝ}
    (h : CrelleEquation P D R (-2 * C.weightProduct)) :
    heatDefect P D R = C.weightProduct ^ 2 := by
  unfold CrelleEquation heatDefect at *
  nlinarith

/-- The weight product is positive. -/
theorem weightProduct_pos : 0 < C.weightProduct :=
  Finset.prod_pos fun i _ => C.weight_pos i

/-- The Crelle defect determines the original weight product. -/
theorem sqrt_heatDefect_eq_weightProduct {P D R : ℝ}
    (h : CrelleEquation P D R (-2 * C.weightProduct)) :
    √(heatDefect P D R) = C.weightProduct := by
  rw [C.heatDefect_eq_weightProduct_sq h, Real.sqrt_sq C.weightProduct_pos.le]

/-- The determinant relation and Crelle defect recover the weight sum. -/
theorem weightSum_eq_heat {P D R : ℝ}
    (hD : D = C.weightSum ^ 2 * C.weightProduct)
    (h : CrelleEquation P D R (-2 * C.weightProduct)) :
    C.weightSum = √(D / √(heatDefect P D R)) := by
  have hp := C.weightProduct_pos.ne'
  have hs : D / √(heatDefect P D R) = C.weightSum ^ 2 := by
    rw [C.sqrt_heatDefect_eq_weightProduct h, hD, mul_div_assoc, div_self hp, mul_one]
  rw [hs, Real.sqrt_sq C.weightSum_pos.le]

/-- The first normalized product is determined by the heat quantities. -/
theorem normalizedProduct_eq_heat {P D R : ℝ}
    (h : CrelleEquation P D R (-2 * C.weightProduct)) :
    C.normalizedProduct = √(heatDefect P D R) / C.weightSum ^ 4 := by
  rw [C.normalizedProduct_eq, C.sqrt_heatDefect_eq_weightProduct h]

/-- The second normalized product is determined by the area product and the
same heat defect. -/
theorem normalizedComplementProduct_eq_heat {P D R : ℝ}
    (hP : P = ∏ i, ‖C.areaVector i‖) (h : CrelleEquation P D R (-2 * C.weightProduct)) :
    C.normalizedComplementProduct = P ^ 2 / (C.weightSum ^ 4 * √(heatDefect P D R)) := by
  rw [C.normalizedComplementProduct_eq]
  have hw := C.weightSum_pos.ne'
  have hn := C.weightProduct_pos.ne'
  have hp : P ^ 2 = C.weightProduct * C.complementWeightProduct := by
    rw [hP, ← Finset.prod_pow]
    unfold weightProduct complementWeightProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => C.norm_sq i
  have hq : C.complementWeightProduct = P ^ 2 / C.weightProduct := by
    apply (eq_div_iff hn).mpr
    nlinarith
  rw [hq, C.sqrt_heatDefect_eq_weightProduct h]
  field_simp [hw, hn]

/-- The normalized strict-tie weights factor the heat quartic at their second
elementary symmetric parameter. -/
theorem normalizedWeight_quartic_factor (z : ℝ) :
    heatQuartic C.normalizedProduct C.normalizedComplementProduct
      (secondElementary C.normalizedWeight) z = ∏ i, (z - C.normalizedWeight i) :=
  heatQuartic_factorization C.sum_normalizedWeight rfl rfl rfl z

/-- Equality of strict-tie weights up to a face permutation determines every
entry of the area-vector Gram matrix. -/
theorem gram_eq_of_weight_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : StrictTieShape (E := F)} (σ : Equiv.Perm Face)
    (hw : ∀ i, C.weight i = K.weight (σ i)) (i j : Face) :
    ⟪C.areaVector i, C.areaVector j⟫_ℝ = ⟪K.areaVector (σ i), K.areaVector (σ j)⟫_ℝ := by
  have hW : C.weightSum = K.weightSum := by
    unfold weightSum
    calc
      ∑ i, C.weight i = ∑ i, K.weight (σ i) := Finset.sum_congr rfl fun i _ => hw i
      _ = ∑ i, K.weight i := Equiv.sum_comp σ K.weight
  by_cases hij : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, C.norm_sq, K.norm_sq, hW, hw i]
  · rw [C.off_diagonal i j hij, K.off_diagonal _ _ (σ.injective.ne hij), hw i, hw j]

end StrictTieShape

end HearingTetrahedra.StrictTie
