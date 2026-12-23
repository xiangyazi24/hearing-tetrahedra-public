import HearingTetrahedra.BridgeGerm.GapSum

/-!
# Gap vectors near the optimal schedule

A gap vector is good if every gap other than the cut one is either a short gap of weight zero, or close to
its optimal value on the scale of the square root, starting behind the window for weight zero.  For large
lengths the good gaps of positive weight are longer than the window, and the short path fits into the
circle.
-/

noncomputable section

open Finset
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The first place behind the window for a gap of weight zero. -/
def behind (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ)
    (l : Fin (n + 1)) : ℕ := if B.weight l = 0 then m ^ 2 + 1 else 0

/-- Gap vectors near the optimal schedule. -/
def IsGood (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) (m N : ℕ)
    (g : Fin (n + 1) → ℕ) : Prop := ∀ l ≠ k, (B.weight l = 0 ∧ g l ≤ m ^ 2) ∨
  (B.slack l = 0 ∧ |mesh N * (g l - N * B.weight l - behind B m l)| ≤ m ∧ behind B m l ≤ g l)

/-- Lengths for which the optimal gaps are much longer than the windows and the displacements. -/
structure IsLarge (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m N : ℕ) : Prop where
  /-- The index is positive. -/
  one_le : 1 ≤ m
  /-- The length is positive. -/
  pos : 0 < N
  /-- The windows are short compared with the square root of the length. -/
  window_le : mesh N * (m ^ 2 + 1) ≤ 1
  /-- The optimal gaps are long. -/
  gap_ge : ∀ l, 0 < B.weight l → (n + 1) * (m * √N + (m ^ 2 + 1)) ≤ N * B.weight l

/-- A nonzero weight is positive. -/
theorem EnclosingBall.weight_pos {K : Type*} [Fintype K] {p : K → V} (B : EnclosingBall p) {l : K}
    (h : B.weight l ≠ 0) : 0 < B.weight l := lt_of_le_of_ne (B.weight_nonneg l) h.symm

/-- All long dyadic ranges are large. -/
theorem exists_isLarge (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (J : ℕ) :
    ∃ m₀, ∀ m ≥ m₀, ∀ N, InBlock J m N → IsLarge B m N := by
  classical
  have hsq : Moderate fun m => (m : ℝ) ^ 2 + 1 := (moderate_id.pow 2).add (moderate_const 1)
  obtain ⟨m₁, h1⟩ := hsq.eventually_mesh_le J one_pos
  have h2 (l : Fin (n + 1)) : ∃ m₂, ∀ m ≥ m₂, ∀ N, InBlock J m N → 0 < B.weight l →
      |((n : ℝ) + 1) * (m + (m ^ 2 + 1))| * mesh N ≤ B.weight l := by
    by_cases hl : 0 < B.weight l
    · obtain ⟨m₂, h⟩ := ((moderate_const ((n : ℝ) + 1)).mul (moderate_id.add hsq)).eventually_mesh_le J hl
      exact ⟨m₂, fun m hm N hN _ => h m hm N hN⟩
    · exact ⟨0, fun _ _ _ _ h => absurd h hl⟩
  choose m₂ h2 using h2
  refine ⟨max 1 (max m₁ (univ.sup m₂)), fun m hm N hN => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hx := mesh_nonneg N
  refine ⟨(le_max_left _ _).trans hm, hN0, ?_, fun l hl => ?_⟩
  · have h := h1 m (((le_max_left _ _).trans (le_max_right _ _)).trans hm) N hN
    rwa [abs_of_nonneg (by positivity), mul_comm] at h
  · have h := h2 l m ((Finset.le_sup (mem_univ l)).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hm)) N hN hl
    rw [abs_of_nonneg (by positivity)] at h
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hr : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN'.le
    have hr0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN'
    have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN0)
    have h3 : mesh N * N = √N := by
      rw [mesh, inv_mul_eq_div, div_eq_iff hr0.ne', hr]
    calc ((n : ℝ) + 1) * (m * √N + (m ^ 2 + 1)) ≤ (n + 1) * (m * √N + (m ^ 2 + 1) * √N) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hr1
      _ = (n + 1) * (m + (m ^ 2 + 1)) * mesh N * N := by rw [mul_assoc _ (mesh N), h3]; ring
      _ ≤ B.weight l * N := by gcongr
      _ = _ := mul_comm _ _

variable {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {k : Fin (n + 1)} {m N : ℕ}
  {g : Fin (n + 1) → ℕ}

/-- The distance to the optimal value in terms of the scaled distance. -/
theorem abs_le_of_mesh_mul_le (hN : 0 < N) {y : ℝ} (h : |mesh N * y| ≤ m) : |y| ≤ m * √N := by
  have hr0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [abs_mul, abs_of_nonneg (mesh_nonneg N), mesh, inv_mul_eq_div, div_le_iff₀ hr0] at h
  exact h

/-- Good gaps are close to the optimal ones. -/
theorem IsGood.abs_sub_le (hN : 0 < N) (hg : IsGood B k m N g) {l : Fin (n + 1)}
    (hl : l ≠ k) : |(g l : ℝ) - N * B.weight l| ≤ m * √N + (m ^ 2 + 1) := by
  have hr0 := Real.sqrt_nonneg (N : ℝ)
  rcases hg l hl with ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · have h3 : (g l : ℝ) ≤ m ^ 2 := by exact_mod_cast h2
    rw [h1, mul_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [mul_nonneg (m.cast_nonneg (α := ℝ)) hr0]
  · have h3 := abs_le_of_mesh_mul_le hN h2
    have h4 : (behind B m l : ℝ) ≤ m ^ 2 + 1 := by
      rw [behind]
      split_ifs
      · push_cast
        exact le_rfl
      · rw [Nat.cast_zero]
        positivity
    have h5 : (0 : ℝ) ≤ behind B m l := Nat.cast_nonneg _
    rw [abs_le] at h3 ⊢
    constructor <;> linarith

/-- Good gaps of positive weight are longer than the window. -/
theorem IsGood.window_lt (hL : IsLarge B m N) (hk : 0 < B.weight k) (hg : IsGood B k m N g)
    (hsum : ∑ l, g l = N) {l : Fin (n + 1)} (hl : 0 < B.weight l) : m ^ 2 + 1 ≤ g l := by
  have hr0 := Real.sqrt_nonneg (N : ℝ)
  let D : ℝ := m * √N + (m ^ 2 + 1)
  have hD : (m : ℝ) ^ 2 + 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have h1 := hL.gap_ge l hl
  suffices h : (N * B.weight l : ℝ) - n * D ≤ g l by
    have h2 : ((m ^ 2 + 1 : ℕ) : ℝ) ≤ g l := by
      push_cast
      change (n + 1) * D ≤ _ at h1
      linarith
    exact_mod_cast h2
  by_cases hlk : l = k
  · subst hlk
    have h2 : ∑ i, ((g i : ℝ) - N * B.weight i) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, B.weight_sum]
      have : ∑ i, (g i : ℝ) = N := by exact_mod_cast hsum
      rw [this]
      ring
    rw [← add_sum_erase _ _ (mem_univ l)] at h2
    have h3 : ∑ i ∈ univ.erase l, ((g i : ℝ) - N * B.weight i) ≤ n * D := by
      refine (sum_le_card_nsmul _ _ D fun i hi =>
        (le_abs_self _).trans (hg.abs_sub_le hL.pos (ne_of_mem_erase hi))).trans (le_of_eq ?_)
      rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        nsmul_eq_mul]
    linarith
  · have h2 := (abs_le.mp (hg.abs_sub_le hL.pos hlk)).1
    have h3 : 0 < n := by
      by_contra h
      have h4 : n = 0 := by omega
      subst h4
      exact hlk (Subsingleton.elim (α := Fin 1) l k)
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast h3
    have h5 : D ≤ n * D := le_mul_of_one_le_left hD0 h4
    change -D ≤ _ at h2
    linarith

/-- The short path fits into the circle. -/
theorem IsLarge.shortLength_lt (hL : IsLarge B m N) (hk : 0 < B.weight k) :
    shortLength n (m ^ 2) < N := by
  have h1 := hL.gap_ge k hk
  have h2 : B.weight k ≤ 1 := by
    rw [← B.weight_sum]
    exact single_le_sum (f := B.weight) (fun i _ => B.weight_nonneg i) (mem_univ k)
  have hN : (0 : ℝ) < N := by exact_mod_cast hL.pos
  have hm : (0 : ℝ) < m := by exact_mod_cast hL.one_le
  have h3 : 0 < ((n : ℝ) + 1) * (m * √N) := by
    have := Real.sqrt_pos.mpr hN
    positivity
  have h4 : (N : ℝ) * B.weight k ≤ N := mul_le_of_le_one_right hN.le h2
  have h5 : ((shortLength n (m ^ 2) : ℕ) : ℝ) < N := by
    rw [shortLength]
    push_cast
    linarith
  exact_mod_cast h5

end HearingTetrahedra.BridgeGerm
