import HearingTetrahedra.Dirichlet.Diagonal
import HearingTetrahedra.Dirichlet.EigenvalueGrowth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries

/-!
# The Dirichlet heat semigroup and its trace

For nonnegative time, the heat semigroup is the diagonal spectral function with multipliers
`exp (-t μₙ)`. Its trace on the Dirichlet eigenbasis is the sum of these multipliers. Cell
approximants supply the growth needed for the sum to converge for every positive time.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators NNReal ENNReal lp

/-- The Dirichlet heat semigroup on physical L². -/
def heatSemigroup {U : Opens Point} (B : DirichletEigenbasis U) (t : ℝ) (ht : 0 ≤ t) :
    Physical U →L[ℂ] Physical U :=
  spectralFunction B (fun x => Real.exp (-t * x)) 1 (fun n => by
    have h : Real.exp (-t * B.value n) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [B.value_pos n]
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h)

/-- The scalar heat trace of a Dirichlet eigenbasis at time `t`. -/
def heatTrace {U : Opens Point} (B : DirichletEigenbasis U) (t : ℝ) : ℝ :=
  ∑' n, Real.exp (-t * B.value n)

/-- The heat semigroup's diagonal trace is the series of heat multipliers. -/
theorem basisTrace_heatSemigroup {U : Opens Point} (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 ≤ t) :
    basisTrace B (heatSemigroup B t ht) = ∑' n, (Real.exp (-t * B.value n) : ℂ) := by
  exact basisTrace_spectralFunction B (fun x => Real.exp (-t * x)) 1 _

/-- The real heat trace is the diagonal trace of the heat semigroup. -/
theorem heatTrace_eq_basisTrace {U : Opens Point} (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 ≤ t) : (heatTrace B t : ℂ) = basisTrace B (heatSemigroup B t ht) := by
  rw [basisTrace_heatSemigroup B ht]
  simpa only [heatTrace, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg] using
    Complex.ofReal_tsum (fun n => Real.exp (-t * B.value n))

/-- Equal Dirichlet eigenvalue sequences have equal scalar heat traces. -/
theorem heatTrace_eq_of_value_eq {U V : Opens Point} (B : DirichletEigenbasis U)
    (D : DirichletEigenbasis V) (t : ℝ) (h : ∀ n, B.value n = D.value n) :
    heatTrace B t = heatTrace D t := by
  unfold heatTrace
  apply tsum_congr
  intro n
  rw [h n]

/-- The bound assigned to one cubic block of the heat series. -/
def heatBlockBound {U : Opens Point} (B : DirichletEigenbasis U) (t R : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then Real.exp (-t * B.value 0) else
    7 * (m : ℝ) ^ 2 * Real.exp (-(t / cellGrowthConstant U R) * m)

/-- Every heat term in a positive cubic block is bounded by the block's geometric term. -/
theorem heat_exp_le_growth_block {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : m ^ 3 ≤ n) :
    Real.exp (-t * B.value n) ≤ Real.exp (-(t / cellGrowthConstant U R) * m) := by
  have hρ := (resolventValue_antitone B hn).trans
    (resolventValue_le_cellConstant_mul_inclusionNorm hU hR hsub hm B)
  rw [cellConstant_mul_inclusionNorm_eq U R hm] at hρ
  have hμ0 := inv_anti₀ (resolventValue_pos B n) hρ
  have hμ : (cellGrowthConstant U R / (m : ℝ))⁻¹ ≤ B.value n := by
    simpa [resolventValue] using hμ0
  have hK := cellGrowthConstant_pos hU hR hsub B
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hK' : cellGrowthConstant U R ≠ 0 := ne_of_gt hK
  have harg : (t / cellGrowthConstant U R) * m ≤ t * B.value n := by
    calc
      (t / cellGrowthConstant U R) * m =
          t * (cellGrowthConstant U R / (m : ℝ))⁻¹ := by
        field_simp [hm', hK']
      _ ≤ t * B.value n := mul_le_mul_of_nonneg_left hμ ht.le
  exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg harg)

/-- The heat sum in one cubic block is bounded by its block bound. -/
theorem heatBlock_sum_le {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∑ n ∈ Finset.Ico (m ^ 3) ((m + 1) ^ 3), Real.exp (-t * B.value n)) ≤
      heatBlockBound B t R m := by
  classical
  by_cases hm0 : m = 0
  · subst m
    simp [heatBlockBound]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hdiff : (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
    have hcard : (Finset.Ico (m ^ 3) ((m + 1) ^ 3)).card ≤ 7 * m ^ 2 := by
      simp only [Nat.card_Ico, hdiff, Nat.add_sub_cancel_left]
      nlinarith [sq_nonneg (m - 1)]
    simp only [heatBlockBound, hm0, if_false]
    calc
      (∑ n ∈ Finset.Ico (m ^ 3) ((m + 1) ^ 3), Real.exp (-t * B.value n)) ≤
          (Finset.Ico (m ^ 3) ((m + 1) ^ 3)).card •
            Real.exp (-(t / cellGrowthConstant U R) * m) := by
        apply Finset.sum_le_card_nsmul
        intro n hn
        exact heat_exp_le_growth_block hU hR hsub B ht hm (Finset.mem_Ico.mp hn).1
      _ ≤ (7 * m ^ 2 : ℕ) • Real.exp (-(t / cellGrowthConstant U R) * m) := by
        gcongr
      _ = 7 * (m : ℝ) ^ 2 * Real.exp (-(t / cellGrowthConstant U R) * m) := by
        simp [nsmul_eq_mul]

/-- Consecutive cubic blocks form the initial range of the heat series. -/
theorem heatBlock_partition (a : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico (m ^ 3) ((m + 1) ^ 3), a n) =
      ∑ n ∈ Finset.range (N ^ 3), a n := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_range_add_sum_Ico _ (by gcongr; omega)

/-- Every block bound is nonnegative. -/
theorem heatBlockBound_nonneg {U : Opens Point} (B : DirichletEigenbasis U)
    (t R : ℝ) (m : ℕ) : 0 ≤ heatBlockBound B t R m := by
  by_cases hm : m = 0
  · simp only [heatBlockBound, hm, if_pos]
    positivity
  · simp only [heatBlockBound, hm, if_false]
    positivity

/-- The block bounds are summable for every positive time. -/
theorem heatBlockBound_summable {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 < t) : Summable (heatBlockBound B t R) := by
  have hK := cellGrowthConstant_pos hU hR hsub B
  have hq : 0 < t / cellGrowthConstant U R := div_pos ht hK
  have hF0 := (Real.summable_pow_mul_exp_neg_nat_mul 2 hq).mul_left 7
  have hF : Summable (fun m : ℕ => 7 * (m : ℝ) ^ 2 *
      Real.exp (-(t / cellGrowthConstant U R) * m)) := by
    simpa only [mul_assoc] using hF0
  apply hF.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ne_atTop 0] with m hm
  simp [heatBlockBound, hm]

/-- The heat multiplier series converges for every positive time. -/
theorem summable_exp_neg_mul_value {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 < t) : Summable (fun n => Real.exp (-t * B.value n)) := by
  apply summable_of_sum_range_le (c := ∑' m, heatBlockBound B t R m)
    (fun n => Real.exp_nonneg _)
  intro N
  cases N with
  | zero => simpa using tsum_nonneg (fun m => heatBlockBound_nonneg B t R m)
  | succ N =>
    have hNpos : 0 < N + 1 := Nat.succ_pos N
    have hNN : N + 1 ≤ (N + 1) ^ 3 := by
      calc
        N + 1 = (N + 1) ^ 1 := by simp
        _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right hNpos (by omega)
    calc
      (∑ n ∈ Finset.range (N + 1), Real.exp (-t * B.value n)) ≤
          ∑ n ∈ Finset.range ((N + 1) ^ 3), Real.exp (-t * B.value n) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hNN)
        intro n _ _
        exact Real.exp_nonneg _
      _ = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico (m ^ 3) ((m + 1) ^ 3),
          Real.exp (-t * B.value n) := (heatBlock_partition _ (N + 1)).symm
      _ ≤ ∑ m ∈ Finset.range (N + 1), heatBlockBound B t R m := by
        apply Finset.sum_le_sum
        intro m _
        exact heatBlock_sum_le hU hR hsub B ht m
      _ ≤ ∑' m, heatBlockBound B t R m :=
        (heatBlockBound_summable hU hR hsub B ht).sum_le_tsum (Finset.range (N + 1))
          (fun m _ => heatBlockBound_nonneg B t R m)

/-- The heat multiplier series has the scalar heat trace as its sum. -/
theorem heatTrace_hasSum {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U)
    {t : ℝ} (ht : 0 < t) : HasSum (fun n => Real.exp (-t * B.value n)) (heatTrace B t) :=
  (summable_exp_neg_mul_value hU hR hsub B ht).hasSum

end HearingTetrahedra.Dirichlet
