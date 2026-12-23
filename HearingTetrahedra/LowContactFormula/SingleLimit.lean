import HearingTetrahedra.GermFormula.BlockSingletonRecord
import HearingTetrahedra.LowContactFormula.BlockBox
import HearingTetrahedra.LowContactFormula.BlockFactor

/-!
# Blocks with one label

The windowed moment of one label at its critical drift converges at an exponential rate to the
square of the length of the label.  Two distant labels factor.
-/

noncomputable section

open Finset MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open GermFormula.BlockAmplitude BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The windowed moment of one label. -/
def singleTerm (K : ℕ) (b w : V) : ℝ := blockTerm K (fun _ : Fin 1 => b) w 0

omit [FiniteDimensional ℝ V] in
/-- The total exponent of a block with one label. -/
theorem subsetExponent_single (b w : V) :
    subsetExponent (fun _ : Fin 1 => b) w univ = 2 * ⟪w, b⟫ + ‖b‖ ^ 2 := by
  rw [subsetExponent, Fin.sum_univ_one]

/-- **One label at its critical drift.** -/
theorem exists_single_error {b : V} (hb : b ≠ 0) (W : ℝ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ w : V, ‖w‖ ≤ W → 2 * ⟪w, b⟫ + ‖b‖ ^ 2 = 0 → ∀ K : ℕ,
      |singleTerm K b w - ‖b‖ ^ 2| ≤ C * Real.exp (-(c * K)) := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := exists_blockBox_error (0 : Fin 1) (b := fun _ => b) (fun _ => hb) W
    one_pos le_rfl
  refine ⟨C, c, hC, hc, fun w hw hcrit K => ?_⟩
  have h1 := h w hw ((subsetExponent_single b w).trans hcrit) (fun J h0 h1 => by
    refine absurd (Finset.eq_univ_iff_forall.mpr fun i => ?_) h1
    obtain ⟨j, hj⟩ := h0
    rwa [Subsingleton.elim i j]) K {⟨0, rfl⟩} fun g _ => by
      rw [mem_singleton]
      exact Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact g.2)
  rw [sum_singleton] at h1
  borelize V
  have h2 : (blockMoment univ (0 : Fin 1) (fun _ => b) 1 ((2 : ℝ) • (w + ∑ _i : Fin 1, b))
      ((2 : ℝ) • w)).toReal = ‖b‖ ^ 2 := by
    have h3 : (univ : Finset (Fin 1)) = {0} := rfl
    rw [h3, singleton_record 0 (fun _ : Fin 1 => b) 1 _ _ (by rwa [one_smul])
      (by
        rw [sum_singleton, one_mul, one_smul, real_inner_smul_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_comm]
        linarith)
      (by
        rw [one_mul, one_smul, real_inner_smul_right, real_inner_comm]
        linarith), one_smul, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [h2] at h1
  exact h1

/-- The product of the moments of two distant labels; the sign says which one comes first. -/
def outerTerm (K : ℕ) (x y w : V) (s : Bool) : ℝ :=
  if s then singleTerm K x (w + y) * singleTerm K y w else
    singleTerm K x w * singleTerm K y (w + x)

/-- The labels in the order `x, y`. -/
private def forwardEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) fun _ => 1
  invFun := ![.inl 0, .inr 0]
  left_inv := by decide
  right_inv := by decide

/-- The labels in the order `y, x`. -/
private def backwardEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 1) fun _ => 0
  invFun := ![.inr 0, .inl 0]
  left_inv := by decide
  right_inv := by decide

/-- At the critical drift, the moment of one label does not depend on its place. -/
private theorem placed_single {K : ℕ} {b w : V} (hcrit : 2 * ⟪w, b⟫ + ‖b‖ ^ 2 = 0)
    {S : Fin 1 → ℕ} (hS : ∀ i, K ≤ S i) :
    (placedMoment K (fun _ : Fin 1 => b) w S).toReal = singleTerm K b w := by
  rw [singleTerm, blockTerm_eq_toReal]
  congr 1
  refine placedMoment_congr ((subsetExponent_single b w).trans hcrit) hS (le_anchors _ _)
    fun i j => ?_
  rw [Subsingleton.elim i j, sub_self, sub_self]

/-- **Two distant labels factor.** -/
theorem placedMoment_outer {K : ℕ} {x y w : V} {S : Fin 2 → ℕ} (hS : ∀ i, K ≤ S i) {s : Bool}
    (h₁ : s = true → S 0 + K + 1 ≤ S 1 ∧ 2 * ⟪w + y, x⟫ + ‖x‖ ^ 2 = 0 ∧
      2 * ⟪w, y⟫ + ‖y‖ ^ 2 = 0)
    (h₂ : s = false → S 1 + K + 1 ≤ S 0 ∧ 2 * ⟪w, x⟫ + ‖x‖ ^ 2 = 0 ∧
      2 * ⟪w + x, y⟫ + ‖y‖ ^ 2 = 0) :
    (placedMoment K ![x, y] w S).toReal = outerTerm K x y w s := by
  cases s
  · obtain ⟨h3, h4, h5⟩ := h₂ rfl
    rw [← placedMoment_comp backwardEquiv, placedMoment_sum _ _ (fun i => hS _)
      fun _ _ => h3, ENNReal.toReal_mul]
    have h6 : w + ∑ j : Fin 1, (![x, y] : Fin 2 → V) (backwardEquiv (.inr j)) = w + x := by
      rw [Fin.sum_univ_one]
      rfl
    rw [h6]
    have h7 := placed_single h5 (S := fun i : Fin 1 => S (backwardEquiv (.inl i))) fun i => hS _
    have h8 := placed_single h4 (S := fun i : Fin 1 => S (backwardEquiv (.inr i))) fun i => hS _
    rw [outerTerm, if_neg Bool.false_ne_true, ← h7, ← h8, mul_comm]
    rfl
  · obtain ⟨h3, h4, h5⟩ := h₁ rfl
    rw [← placedMoment_comp forwardEquiv, placedMoment_sum _ _ (fun i => hS _)
      fun _ _ => h3, ENNReal.toReal_mul]
    have h6 : w + ∑ j : Fin 1, (![x, y] : Fin 2 → V) (forwardEquiv (.inr j)) = w + y := by
      rw [Fin.sum_univ_one]
      rfl
    rw [h6]
    have h7 := placed_single h4 (S := fun i : Fin 1 => S (forwardEquiv (.inl i))) fun i => hS _
    have h8 := placed_single h5 (S := fun i : Fin 1 => S (forwardEquiv (.inr i))) fun i => hS _
    rw [outerTerm, if_pos rfl, ← h7, ← h8]
    rfl

/-- Products of convergent factors converge at an exponential rate. -/
theorem abs_mul_sub_mul_le {S₁ S₂ v₁ v₂ C₁ C₂ E₁ E₂ X : ℝ} (hX : 0 ≤ X) (hX1 : X ≤ 1)
    (h₁ : |S₁ - v₁| ≤ C₁ * X) (h₂ : |S₂ - v₂| ≤ C₂ * X) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (e₁ : |v₁| ≤ E₁) (e₂ : |v₂| ≤ E₂) :
    |S₁ * S₂ - v₁ * v₂| ≤ (C₁ * C₂ + C₁ * E₂ + E₁ * C₂) * X := by
  have hE₁ := (abs_nonneg _).trans e₁
  have hsplit : S₁ * S₂ - v₁ * v₂ =
    (S₁ - v₁) * (S₂ - v₂) + (S₁ - v₁) * v₂ + v₁ * (S₂ - v₂) := by ring
  have t₁ : |(S₁ - v₁) * (S₂ - v₂)| ≤ C₁ * C₂ * X := by
    rw [abs_mul]
    calc _ ≤ C₁ * X * (C₂ * X) := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * X * X := by ring
      _ ≤ C₁ * C₂ * X * 1 := by gcongr
      _ = _ := mul_one _
  have t₂ : |(S₁ - v₁) * v₂| ≤ C₁ * E₂ * X := by
    rw [abs_mul]
    calc _ ≤ C₁ * X * E₂ := mul_le_mul h₁ e₂ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have t₃ : |v₁ * (S₂ - v₂)| ≤ E₁ * C₂ * X := by
    rw [abs_mul]
    calc _ ≤ E₁ * (C₂ * X) := mul_le_mul e₁ h₂ (abs_nonneg _) hE₁
      _ = _ := by ring
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end HearingTetrahedra.LowContactFormula
