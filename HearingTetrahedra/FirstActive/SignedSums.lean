import HearingTetrahedra.FirstActive.DualFrame

/-!
# Longest signed sums at an altitude foot

Let `n = B₀+B₁+B₂` have norm one and write `C_i = ‖B_i‖² - ⟪n,B_i⟫`.  The norm of `2•B_i-n` is
one plus four times this slack.  If that vector is a longest signed sum of the three normals,
flipping any coefficient proves the strict projections needed for the variation of an altitude.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open scoped RealInnerProductSpace

/-- Slack in the midpoint ball of the altitude diameter. -/
def normalSlack {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 3 → E) (n : E) (i : Fin 3) : ℝ :=
  ‖B i‖ ^ 2 - ⟪n, B i⟫

/-- The longest candidate signed sum supported at normal `i`. -/
def oppositeDirection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 3 → E) (n : E) (i : Fin 3) : E :=
  (2 : ℝ) • B i - n

/-- Squared norm of a longest candidate in terms of its midpoint-ball slack. -/
theorem oppositeDirection_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Fin 3 → E} {n : E} (hn : ‖n‖ = 1) (i : Fin 3) :
    ‖oppositeDirection B n i‖ ^ 2 = 1 + 4 * normalSlack B n i := by
  rw [oppositeDirection, normalSlack, norm_sub_sq_real, hn, norm_smul,
    Real.norm_eq_abs, real_inner_smul_left]
  norm_num
  rw [real_inner_comm (B i) n]
  ring

/-- The width inequality `‖n-B_i‖≤1` makes the squared normal at least twice
the midpoint-ball slack, allowing every equality. -/
theorem twice_slack_le_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Fin 3 → E} {n : E} (hn : ‖n‖ = 1) {i : Fin 3}
    (hb : ‖n - B i‖ ≤ 1) : 2 * normalSlack B n i ≤ ‖B i‖ ^ 2 := by
  have hp : ‖n - B i‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg (n - B i), hb]
  rw [norm_sub_sq_real, hn] at hp
  dsimp only [normalSlack]
  nlinarith only [hp]

/-- Combining the squares of the three basic signed sums. -/
def signedSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Fin 3 → E) (signs : Fin 3 → ℝ) : E :=
  ∑ i, signs i • B i

/-- One coefficient changes sign while all other summands stay fixed. -/
def flipSign {ι : Type*} [DecidableEq ι] (signs : ι → ℝ) (i : ι) (m : ι) : ℝ :=
  if m = i then -signs m else signs m

/-- Flipping one coefficient of a plus-or-minus-one sign assignment preserves its values. -/
theorem flipSign_pm_one {ι : Type*} [DecidableEq ι] {signs : ι → ℝ}
    (h : ∀ m, signs m = 1 ∨ signs m = -1)
    (i m : ι) : flipSign signs i m = 1 ∨ flipSign signs i m = -1 := by
  by_cases hm : m = i
  · subst m
    rw [show flipSign signs i i = -signs i from if_pos rfl]
    rcases h i with hs | hs
    · exact Or.inr (by simp [hs])
    · exact Or.inl (by simp [hs])
  · rw [show flipSign signs i m = signs m from if_neg hm]
    exact h m

/-- A signed sum with one flipped coefficient differs by twice that summand. -/
theorem signedSum_flip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 3 → E) (signs : Fin 3 → ℝ) (i : Fin 3) :
    signedSum B (flipSign signs i) = signedSum B signs - (2 : ℝ) • (signs i • B i) := by
  have split (s : Fin 3 → ℝ) : signedSum B s =
      (∑ m ∈ Finset.univ.erase i, s m • B m) + s i • B i := by
    dsimp only [signedSum]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [split signs, split (flipSign signs i), flipSign]
  simp only [if_pos, neg_smul]
  have hs : (∑ m ∈ Finset.univ.erase i, flipSign signs i m • B m) =
      ∑ m ∈ Finset.univ.erase i, signs m • B m := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmi : m ≠ i := Finset.ne_of_mem_erase hm
    simp only [flipSign, if_neg hmi]
  rw [hs]
  module

/-- Nonincrease after flipping a signed summand bounds the corresponding
normal projection by a coefficient times the projection on the longest sum. -/
private theorem projection_lower_of_flip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x z : E} (h : ‖z - (2 : ℝ) • x‖ ≤ ‖z‖) : ‖x‖ ^ 2 ≤ ⟪x, z⟫ := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (z - 2 • x)) h 2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right] at hsq
  norm_num at hsq
  rw [real_inner_comm x z] at hsq
  nlinarith only [hsq, real_inner_self_eq_norm_sq x]

/-- A longest signed sum has the strict projection at coefficient one. -/
theorem projection_of_longest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 3 → E) (signs : Fin 3 → ℝ)
    (hlong : ∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ‖signedSum B s‖ ≤ ‖signedSum B signs‖)
    (hsign : ∀ i, signs i = 1 ∨ signs i = -1) {i : Fin 3} (hi : signs i = 1) :
    ‖B i‖ ^ 2 ≤ ⟪B i, signedSum B signs⟫ := by
  have hlong' := hlong (flipSign signs i) (flipSign_pm_one hsign i)
  rw [signedSum_flip, hi, one_smul] at hlong'
  exact projection_lower_of_flip hlong'

/-- A longest signed sum has the strict negative projection at coefficient minus one. -/
theorem neg_projection_of_longest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 3 → E) (signs : Fin 3 → ℝ)
    (hlong : ∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ‖signedSum B s‖ ≤ ‖signedSum B signs‖)
    (hsign : ∀ i, signs i = 1 ∨ signs i = -1) {i : Fin 3} (hi : signs i = -1) :
    ‖B i‖ ^ 2 ≤ -⟪B i, signedSum B signs⟫ := by
  have hlong' := hlong (flipSign signs i) (flipSign_pm_one hsign i)
  rw [signedSum_flip, hi, neg_smul, one_smul] at hlong'
  have hf := projection_lower_of_flip (x := -B i) hlong'
  simpa only [norm_neg, inner_neg_left] using hf

/-- The marked normal pairs with the doubled-minus-base direction as squared
base length plus its midpoint-ball slack. -/
theorem inner_oppositeDirection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 3 → E) (n : E) (i : Fin 3) :
    ⟪B i, oppositeDirection B n i⟫ = ‖B i‖ ^ 2 + normalSlack B n i := by
  rw [oppositeDirection, normalSlack, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (B i) n]
  ring

/-- A longest candidate supported at `i` has the positive projection
`B_i·(2B_i-n)` when all other candidates come from the same signed-sum choice. -/
theorem positive_oppositeDirection_of_longest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Fin 3 → E} {n : E} (i : Fin 3)
    (hpos : 0 < ‖B i‖)
    (signs : Fin 3 → ℝ)
    (hz : oppositeDirection B n i = signedSum B signs)
    (hlong : ∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ‖signedSum B s‖ ≤ ‖signedSum B signs‖)
    (hsign : ∀ i, signs i = 1 ∨ signs i = -1) (hi : signs i = 1) :
    0 < ⟪B i, oppositeDirection B n i⟫ := by
  have hp := projection_of_longest B signs hlong hsign hi
  rw [← hz] at hp
  exact (sq_pos_of_pos hpos).trans_le hp

/-- A longest candidate at `i` has strictly negative projections onto both
other signed normals, supplied individually with their minimus-one coefficients. -/
theorem negative_oppositeDirection_of_longest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Fin 3 → E} {n : E} (i l : Fin 3)
    (hpos : 0 < ‖B l‖)
    (signs : Fin 3 → ℝ)
    (hz : oppositeDirection B n i = signedSum B signs)
    (hlong : ∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ‖signedSum B s‖ ≤ ‖signedSum B signs‖)
    (hsign : ∀ i, signs i = 1 ∨ signs i = -1) (hl : signs l = -1) :
    ⟪B l, oppositeDirection B n i⟫ < 0 := by
  have hp := neg_projection_of_longest B signs hlong hsign hl
  rw [← hz] at hp
  have hs : ‖B l‖ ^ 2 ≤ -⟪B l, oppositeDirection B n i⟫ := hp
  have hsq : 0 < ‖B l‖ ^ 2 := sq_pos_of_pos hpos
  nlinarith only [hs, hsq]

/-- At three distinct indices, the difference of the first two midpoint-ball
slacks is exactly the difference of the other two Gram off-diagonal entries. -/
theorem slack_sub_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Fin 3 → E} {n : E} (hn : n = ∑ m, B m)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normalSlack B n i - normalSlack B n j = ⟪B j, B k⟫ - ⟪B i, B k⟫ := by
  rw [hn]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [normalSlack, Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk,
      inner_add_left, real_inner_comm (B 0) (B 1), real_inner_comm (B 0) (B 2),
      real_inner_comm (B 1) (B 2)] <;> ring

/-- The analogous difference between the first and third slack values. -/
theorem slack_sub_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Fin 3 → E} {n : E} (hn : n = ∑ m, B m)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normalSlack B n i - normalSlack B n k = ⟪B j, B k⟫ - ⟪B i, B j⟫ := by
  rw [hn]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [normalSlack, Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk,
      inner_add_left, real_inner_comm (B 0) (B 1), real_inner_comm (B 0) (B 2),
      real_inner_comm (B 1) (B 2)] <;> ring

end HearingTetrahedra.FirstActive
