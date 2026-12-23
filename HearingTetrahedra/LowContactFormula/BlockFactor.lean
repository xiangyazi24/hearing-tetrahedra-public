import HearingTetrahedra.LowContactFormula.BlockSplit
import HearingTetrahedra.LowContactFormula.BlockTerm

/-!
# Placed moments of separated blocks

The placed moment of a set of labels which falls into two separated blocks is the
product of the placed moments of the blocks.  The later block adds its sum to the
drift of the earlier one.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

universe u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Relabelling a placed moment. -/
theorem placedMoment_comp {I J : Type*} [Fintype I] [Fintype J] (e : J ≃ I) (K : ℕ) (b : I → V)
    (w : V) (S : I → ℕ) :
    placedMoment K (fun j => b (e j)) w (fun j => S (e j)) = placedMoment K b w S := by
  have h1 : placeExponent (fun j => b (e j)) w (fun j => S (e j)) = placeExponent b w S := by
    rw [placeExponent, placeExponent, ← e.sum_comp fun i => 2 * (S i : ℝ) * ⟪w, b i⟫,
      ← e.sum_comp fun i => ∑ j, min (S i : ℝ) (S j) * ⟪b i, b j⟫]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      e.sum_comp fun j => min (S (e i) : ℝ) (S j) * ⟪b (e i), b j⟫
  have h2 (ω : BridgeSpace V) : shortRecord K (fun j => b (e j)) (fun j => S (e j)) w ω =
      shortRecord K b S w ω := by
    rw [shortRecord, shortRecord, ← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    funext p
    rw [shortPath, shortPath, meanShift, meanShift, ← e.sum_comp fun j =>
      2 * (min (S j : ℝ) (S (e i) + offset K p) - min (S j : ℝ) (S (e i))) * ⟪b j, b (e i)⟫]
    rfl
  rw [placedMoment, placedMoment, h1]
  simp only [h2]

variable {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂]

omit [FiniteDimensional ℝ V] in
/-- The exponent of two ordered blocks. -/
theorem placeExponent_sum (b : I₁ ⊕ I₂ → V) (w : V) {S : I₁ ⊕ I₂ → ℕ}
    (h : ∀ i j, S (.inl i) ≤ S (.inr j)) : placeExponent b w S =
      placeExponent (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) (fun i => S (.inl i)) +
        placeExponent (fun i => b (.inr i)) w (fun i => S (.inr i)) := by
  have h1 (i : I₁) (j : I₂) : min (S (.inl i) : ℝ) (S (.inr j)) = S (.inl i) :=
    min_eq_left (by exact_mod_cast h i j)
  have h2 (i : I₁) (j : I₂) : min (S (.inr j) : ℝ) (S (.inl i)) = S (.inl i) :=
    min_eq_right (by exact_mod_cast h i j)
  simp only [placeExponent, Fintype.sum_sum_type, h1, h2, inner_add_left, sum_inner,
    Finset.sum_add_distrib, mul_add]
  have h3 : ∑ j : I₂, ∑ i : I₁, (S (.inl i) : ℝ) * ⟪b (.inr j), b (.inl i)⟫ =
      ∑ i : I₁, ∑ j : I₂, (S (.inl i) : ℝ) * ⟪b (.inl i), b (.inr j)⟫ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
  have h4 : ∑ i : I₁, 2 * (S (.inl i) : ℝ) * ∑ j : I₂, ⟪b (.inr j), b (.inl i)⟫ =
      2 * ∑ i : I₁, ∑ j : I₂, (S (.inl i) : ℝ) * ⟪b (.inl i), b (.inr j)⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]; ring
  rw [h3, h4]
  ring

/-- **Separated blocks.** -/
theorem placedMoment_sum {K : ℕ} (b : I₁ ⊕ I₂ → V) (w : V) {S : I₁ ⊕ I₂ → ℕ} (hS : ∀ i, K ≤ S i)
    (hsep : ∀ i j, S (.inl i) + K + 1 ≤ S (.inr j)) : placedMoment K b w S =
      placedMoment K (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) (fun i => S (.inl i)) *
        placedMoment K (fun i => b (.inr i)) w (fun i => S (.inr i)) := by
  rw [placedMoment, lintegral_shortRecord_sum b hS hsep,
    placeExponent_sum b w fun i j => by have := hsep i j; omega, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, placedMoment, placedMoment]
  ring

end HearingTetrahedra.LowContactFormula
