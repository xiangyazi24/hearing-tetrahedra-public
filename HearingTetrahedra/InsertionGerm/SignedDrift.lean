import HearingTetrahedra.InsertionGerm.OrderReading

/-!
# Expansions of the drift sums at negative drift

If the exceptional point is strictly inside the sphere, the drift sum of an order is a finite sum
of exponentials and has an expansion on both sides of zero.  The coefficients of odd index of the
drift sum times the absolute value of the drift are the same on both sides.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ENNReal Nat RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

/-- The factor of the coefficients under a change of the side: one for odd index. -/
def signFactor (ε : ℝ) (j : ℕ) : ℝ := if Odd j then 1 else ε

/-- The factor at the positive side is one. -/
@[simp] theorem signFactor_one (j : ℕ) : signFactor 1 j = 1 := ite_self _

/-- The factor at an odd index is one. -/
@[simp] theorem signFactor_odd (ε : ℝ) (i : ℕ) : signFactor ε (2 * i + 1) = 1 := if_pos ⟨i, rfl⟩

/-- The coefficients of a summand at the opposite displacement. -/
theorem nearCoeff_neg (M : ℕ) (P y : ℝ) (j : ℕ) :
    nearCoeff M P (-y) j = signFactor (-1) j * nearCoeff M P y j := by
  rw [nearCoeff, nearCoeff, quadCoeff, quadCoeff, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hj : 2 * p.1 + p.2 = j := (mem_filter.mp hp).2
  rw [mul_left_comm]
  congr 1
  obtain ⟨p, b⟩ := p
  cases b with
  | zero => simp
  | succ b =>
    have h1 : -(2 * -y) = -1 * -(2 * y) := by ring
    have h2 : (-1 : ℝ) ^ b = signFactor (-1) j := by
      rw [signFactor]
      split_ifs with h
      · refine Even.neg_one_pow ?_
        obtain ⟨r, hr⟩ := h
        exact ⟨r - p, by dsimp only at hj; omega⟩
      · refine Odd.neg_one_pow ?_
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp h
        exact ⟨r - p - 1, by dsimp only at hj; omega⟩
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [h1, mul_pow, h2]
    ring

/-- A summand at negative drift is the summand of the opposite displacement. -/
theorem nearExp_neg (P y l : ℝ) : nearExp P y (-l) = nearExp P (-y) l := by
  simp only [nearExp, neg_sq]
  congr 2
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

/-- **Expansion of the drift sums at negative drift.** -/
theorem exists_driftSum_neg_expansion (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (hs : B.slack l₀ ≠ 0) (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (l : ℝ), 0 < l →
      (1 + shortLength n (m ^ 2) : ℝ) * l ≤ 1 →
        |l * F.driftSum B m (-l) - ∑ j ∈ range (2 * M + 1),
          signFactor (-1) j * F.orderCoeff B M m j * l ^ j| ≤
            K * growthBound n M m * l ^ (2 * M + 1) := by
  classical
  obtain ⟨C, hC, h1⟩ := F.exists_combine_error B
  obtain ⟨K, hK, h2⟩ := exists_near_uniform F.height_pos M
  refine ⟨K * C, by positivity, fun m l hl hPl => ?_⟩
  set P : ℝ := (shortLength n (m ^ 2) : ℝ) with hP
  have hPm := shortLength_ge n m
  rw [← hP] at hPm
  have hP1 : 1 ≤ P := by linarith [sq_nonneg (m : ℝ)]
  have hl' := pow_nonneg hl.le (2 * M + 1)
  have h4 := h1 m ℕ (range (2 * M + 1)) (fun j => l ^ j)
    (fun g x => l * nearExp P (-(g * F.height - x)) l) (fun _ => 0)
    (fun j g x => nearCoeff M P (-(g * F.height - x)) j) (fun _ _ => 0)
    (K * (1 + P) ^ (3 * M + 2) * l ^ (2 * M + 1)) (K * (1 + P) ^ (3 * M + 2))
    (by positivity) (by positivity)
    (fun g => ((measurable_nearExp P l).comp
      (measurable_const.sub measurable_id).neg).const_mul l) measurable_const
    (fun j g => (measurable_nearCoeff M P _).comp (measurable_const.sub measurable_id).neg)
    (fun _ => measurable_const)
    fun x q hq => by
      refine ⟨fun g hg => ?_, ?_, fun i => ?_⟩
      · have hg' : (g : ℝ) ≤ P := by
          have : (g : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hg
          linarith
        obtain ⟨-, h5, h6⟩ := h2 P g x q hP1 (Nat.cast_nonneg g) hg' hq
        refine ⟨h6 _ l (abs_neg _) hl.le hPl, fun i => ?_⟩
        rw [nearCoeff_neg, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (h5 i)
        rw [signFactor]
        split_ifs <;> simp
      · simp only [mul_zero, sum_const_zero, sub_zero, abs_zero]
        positivity
      · rw [abs_zero]
        positivity
  have h5 : F.combine B m (fun g x => l * nearExp P (-(g * F.height - x)) l) (fun _ => 0) =
      l * F.driftSum B m (-l) := by
    simp only [driftSum, combine, mean, if_neg hs, add_zero, mul_left_comm _ l,
      integral_const_mul, mul_sum, mul_ite, mul_zero, nearExp_neg, hP]
  have h6 (j : ℕ) : F.combine B m (fun g x => nearCoeff M P (-(g * F.height - x)) j)
      (fun _ => 0) = signFactor (-1) j * F.orderCoeff B M m j := by
    simp only [orderCoeff, combine, mean, if_neg hs, add_zero, nearCoeff_neg,
      mul_left_comm _ (signFactor (-1) j), integral_const_mul, mul_sum, mul_ite, mul_zero, hP]
  have h7 : ∑ j ∈ range (2 * M + 1), l ^ j * F.combine B m
      (fun g x => nearCoeff M P (-(g * F.height - x)) j) (fun _ => 0) =
        ∑ j ∈ range (2 * M + 1), signFactor (-1) j * F.orderCoeff B M m j * l ^ j :=
    sum_congr rfl fun j _ => by rw [h6, mul_comm]
  rw [h5, h7] at h4
  rw [growthBound, ← hP]
  refine h4.trans (le_of_eq ?_)
  ring

/-- A side of an order: the positive side, or the negative side if the exceptional point is
strictly inside the sphere. -/
def IsSide (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (l₀ : Fin (n + 1))
    (ε : ℝ) : Prop := ε = 1 ∨ ε = -1 ∧ B.slack l₀ ≠ 0

/-- **Expansion of the drift sums on a side.** -/
theorem exists_driftSum_side_expansion (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    {ε : ℝ} (hε : IsSide B l₀ ε) (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (l : ℝ), 0 < l →
      (1 + shortLength n (m ^ 2) : ℝ) * l ≤ 1 → 2 * F.height * l ≤ 1 →
        |l * F.driftSum B m (ε * l) - ∑ j ∈ range (2 * M + 1),
          signFactor ε j * F.orderCoeff B M m j * l ^ j| ≤
            K * growthBound n M m * l ^ (2 * M + 1) := by
  rcases hε with rfl | ⟨rfl, hs⟩
  · obtain ⟨K, hK, h⟩ := F.exists_driftSum_expansion B M
    refine ⟨K, hK, fun m l hl h1 h2 => ?_⟩
    simpa only [signFactor_one, one_mul] using h m l hl h1 h2
  · obtain ⟨K, hK, h⟩ := F.exists_driftSum_neg_expansion B hs M
    refine ⟨K, hK, fun m l hl h1 _ => ?_⟩
    simpa only [neg_one_mul] using h m l hl h1

end NormalFrame

end HearingTetrahedra.InsertionGerm
