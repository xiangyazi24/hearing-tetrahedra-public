import HearingTetrahedra.InsertionGerm.SliceReduction

/-!
# Reduction of one order

The sum over the gap vectors of an order with a single vanishing weight is, up to every power of the
mesh, the reduced sum: short exceptional gaps and one half-line.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

omit [FiniteDimensional ℝ V] in
/-- Only configurations have good gap vectors. -/
theorem goodFibre_eq_empty_of_not_isConfig
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {k : Fin (n + 1)} {m N : ℕ}
    (hL : IsLarge B m N) (hk : 0 < B.weight k) {c : Fin (n + 1) → ℕ} (hc : ¬ IsConfig B k m c) :
    goodFibre B k m N c = ∅ := by
  by_contra h
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨h1, h2, h3⟩ : g ∈ gapSet σ N ∧ IsGood B k m N g ∧ truncate (m ^ 2) g = c := by
    simpa [goodFibre] using hg
  exact hc (h3 ▸ h2.isConfig hL hk h1)

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

open Classical in
/-- The contribution of a short exceptional gap. -/
def shortPart (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m g : ℕ) (t : ℝ) : ℝ :=
  if Admissible σ (slice l₀ m g) then
    planeMass F.dir * (Real.exp (-(g * B.slack l₀)) * F.nearMean B m g t) else 0

/-- The reduced sum as a sum over the slices. -/
theorem reduced_eq_sum (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ)
    (t : ℝ) : F.reduced B m t = ∑ g ∈ range (m ^ 2 + 1), F.shortPart B m g t +
      planeMass F.dir * (if B.slack l₀ = 0 then F.farMean B m t else 0) := by
  rw [reduced, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [shortPart]
  split_ifs
  · rfl
  · exact mul_zero _

open Classical in
/-- The sum over the boxes of the full lines, for all exceptional gaps. -/
def boxTotal (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m N : ℕ) (u : V) : ℝ :=
  ∑ g ∈ range (m ^ 2 + 1), (if Admissible σ (slice l₀ m g) then Real.exp (-(g * B.slack l₀)) *
    (mesh N ^ (d + 1) * ∑ h ∈ F.box B m N, F.value B m N (F.places m g) u g h) else 0) +
      if B.slack l₀ = 0 then ∑ j ∈ range (⌊m / mesh N⌋₊ + 1), mesh N ^ (d + 1) *
        ∑ h ∈ F.box B m N,
          F.value B m N (F.places m (m ^ 2 + 1)) u ((m ^ 2 + 1 + j : ℕ) : ℝ) h else 0

/-- **Reduction of the sums over the boxes.**  The weights of the ball are not used. -/
theorem exists_boxTotal_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (J : ℕ) (D : ℝ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N, InBlock J m N → ∀ u : V, ⟪u, F.normal⟫ = 0 →
      ‖mesh N • u‖ ≤ D → |F.boxTotal B m N u - F.reduced B m (mesh N)| ≤ C * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := F.exists_value_sum ha hb hV B (J + 3) D
  obtain ⟨D₁, m₃, hD₁, h4⟩ := exists_block_bounds n J hc₁
  obtain ⟨C₂, m₄, hC₂, h3⟩ := F.exists_far_sum_error ha hb hV B J D
  refine ⟨C₁ * D₁ + C₂, max m₃ m₄, by positivity, fun m hm N hN u hu hD => ?_⟩
  obtain ⟨hN0, ht2, hPt, -, -, hcount, h4⟩ := h4 m ((le_max_left _ _).trans hm) N hN
  have h3 := h3 m ((le_max_right _ _).trans hm) N hN u hu hD
  have hpow : 0 ≤ mesh N ^ (J + 1) := pow_nonneg (mesh_nonneg N) _
  have ht := mesh_nonneg N
  set E₁ := mesh N ^ (J + 3) + Real.exp (-(c₁ * (m : ℝ) ^ 2))
  have hE0 : 0 ≤ E₁ := by positivity
  have hshort : ∀ g ∈ range (m ^ 2 + 1), |(if Admissible σ (slice l₀ m g) then
      Real.exp (-(g * B.slack l₀)) * (mesh N ^ (d + 1) * ∑ h ∈ F.box B m N,
        F.value B m N (F.places m g) u g h) else 0) - F.shortPart B m g (mesh N)| ≤ C₁ * E₁ := by
    intro g _
    rw [shortPart]
    split_ifs
    · rw [mul_left_comm (planeMass _), ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
        (h1 m N _ u g hN0 hu hD ht2 hPt)
      exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg g) (B.slack_nonneg l₀))
    · rw [sub_zero, abs_zero]
      positivity
  rw [boxTotal, reduced_eq_sum, add_sub_add_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hshort).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    calc ((m : ℝ) ^ 2 + 1) * (C₁ * E₁) ≤ N * (C₁ * E₁) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg hC₁ hE0)
      _ = C₁ * (N * E₁) := by ring
      _ ≤ C₁ * (D₁ * mesh N ^ (J + 1)) := mul_le_mul_of_nonneg_left h4 hC₁
      _ = _ := by ring
  · split_ifs
    · exact h3
    · rw [mul_zero, sub_zero, abs_zero]
      positivity

/-- **Reduction of one order.** -/
theorem exists_reduced_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n) (hkl : k ≠ l₀)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (hk : 0 < B.weight k)
    (hw₀ : B.weight l₀ = 0) (hw : ∀ l ≠ l₀, 0 < B.weight l) (J : ℕ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N, InBlock J m N →
      |mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g - F.reduced B m (mesh N)| ≤
        C * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C₀, m₁, hC₀, h0⟩ := exists_sum_goodFibre_error ha hb B k J
  obtain ⟨m₂, h2⟩ := exists_isLarge B J
  obtain ⟨C₂, m₄, hC₂, h3⟩ := F.exists_boxTotal_error ha hb hV B J 0
  refine ⟨C₀ + C₂, max (max m₁ m₂) m₄, by positivity, fun m hm N hN => ?_⟩
  have hL := h2 m ((le_max_right _ _).trans ((le_max_left _ _).trans hm)) N hN
  have h3 := h3 m ((le_max_right _ _).trans hm) N hN 0 (inner_zero_left _) (by simp)
  have hgood := h0 m ((le_max_left _ _).trans ((le_max_left _ _).trans hm)) N hN
  have htotal : ∑ g ∈ range (m ^ 2 + 2), mesh N ^ n * ∑ g' ∈ goodFibre B k m N (slice l₀ m g),
      gapTerm a σ B.radius m N g' = F.boxTotal B m N 0 := by
    rw [sum_range_succ, boxTotal]
    congr 1
    · refine sum_congr rfl fun g hg => ?_
      have hg' : g ≤ m ^ 2 := Nat.lt_succ_iff.mp (mem_range.mp hg)
      split_ifs with hadm
      · exact F.slice_sum_eq ha hk hw₀ hw hN hL hg' ((isConfig_slice hkl hw₀ hw hg').mpr hadm)
      · rw [goodFibre_eq_empty_of_not_isConfig hL hk fun h =>
          hadm ((isConfig_slice hkl hw₀ hw hg').mp h), sum_empty, mul_zero]
    · split_ifs with hs
      · exact F.long_slice_sum_eq ha hkl hk hw₀ hw hN hL hs
      · rw [goodFibre_eq_empty_of_not_isConfig hL hk fun h =>
          hs ((isConfig_slice_long hkl hw m).mp h), sum_empty, mul_zero]
  rw [sum_goodFibre_eq_slices hk hw hL, htotal] at hgood
  exact (abs_sub_le _ _ _).trans ((add_le_add hgood h3).trans (le_of_eq (add_mul _ _ _).symm))

end NormalFrame

end HearingTetrahedra.InsertionGerm
