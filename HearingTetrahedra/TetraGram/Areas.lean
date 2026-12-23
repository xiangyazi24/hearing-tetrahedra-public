import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Face areas from their six pair products

The total area gives the third elementary symmetric function. The roots of the resulting quartic
retain all multiplicities.
-/

noncomputable section

namespace HearingTetrahedra.TetraGram

/-- The faces are indexed by their opposite vertices. -/
abbrev Face := Fin 4

/-- The six values attached to unordered pairs of different faces, with multiplicities. -/
def edges {α : Type*} (f : Face → Face → α) : Multiset α :=
  f 0 1 ::ₘ f 0 2 ::ₘ f 0 3 ::ₘ f 1 2 ::ₘ f 1 3 ::ₘ f 2 3 ::ₘ 0

/-- Applying a function to each observation commutes with collecting the six observations. -/
theorem map_edges {α β : Type*} (g : α → β) (f : Face → Face → α) :
    (edges f).map g = edges (fun i j => g (f i j)) := by
  simp only [edges, Multiset.map_cons, Multiset.map_zero]

/-- Counting both orientations gives two copies of each unordered edge. -/
private theorem directed_edges {α : Type*} (f : Face → Face → α)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if i = j then (0 : Multiset α) else {f i j}) = edges f + edges f := by
  classical
  apply Multiset.ext.mpr
  intro x
  simp +decide only [Fin.sum_univ_four, ite_true, ite_false, edges, ← Multiset.singleton_add,
    hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, Multiset.count_add, Multiset.count_zero]
  omega

/-- A multiset is determined by two copies of itself. -/
theorem double_cancel {α : Type*} {s t : Multiset α} (he : s + s = t + t) : s = t := by
  classical
  apply Multiset.ext.mpr
  intro x
  have h := congrArg (Multiset.count x) he
  simp only [Multiset.count_add] at h
  omega

/-- A permutation of the faces preserves the multiset of symmetric edge observations. -/
theorem edges_reindex {α : Type*} (f : Face → Face → α)
    (hs : ∀ i j, f i j = f j i) (σ : Equiv.Perm Face) :
    edges (fun i j => f (σ i) (σ j)) = edges f := by
  have hd := directed_edges (fun i j => f (σ i) (σ j)) (fun i j => hs (σ i) (σ j))
  have he : edges (fun i j => f (σ i) (σ j)) + edges (fun i j => f (σ i) (σ j)) =
      edges f + edges f := by
    rw [← hd, ← directed_edges f hs]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    simp only [EmbeddingLike.apply_eq_iff_eq]
  exact double_cancel he

/-- The six products of areas of adjacent faces. -/
def pairProducts (a : Face → ℝ) : Multiset ℝ := edges fun i j => a i * a j

/-- The third elementary symmetric function of the four face areas. -/
def tripleSum (a : Face → ℝ) : ℝ :=
  a 0 * a 1 * a 2 + a 0 * a 1 * a 3 + a 0 * a 2 * a 3 + a 1 * a 2 * a 3

/-- Each face contributes to three pair products. -/
theorem prod_pairProducts (a : Face → ℝ) :
    (pairProducts a).prod = (∏ i, a i) ^ 3 := by
  simp only [pairProducts, edges, Multiset.prod_cons, Multiset.prod_zero, Fin.prod_univ_four]
  ring

/-- Squaring the second elementary symmetric function separates adjacent and opposite edges. -/
theorem sum_pairProducts_sq (a : Face → ℝ) :
    (pairProducts a).sum ^ 2 = ((pairProducts a).map (fun p => p ^ 2)).sum +
      2 * (∑ i, a i) * tripleSum a - 2 * ∏ i, a i := by
  simp only [pairProducts, edges, tripleSum, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero, Fin.sum_univ_four, Fin.prod_univ_four]
  ring

open Polynomial in
/-- The monic quartic whose roots count the four areas with multiplicity. -/
private theorem area_quartic (a : Face → ℝ) :
    (((List.ofFn a : List ℝ) : Multiset ℝ).map (fun x => X - C x)).prod =
      X ^ 4 - C (∑ i, a i) * X ^ 3 + C (pairProducts a).sum * X ^ 2 -
        C (tripleSum a) * X + C (∏ i, a i) := by
  have h : (List.ofFn a : Multiset ℝ) = a 0 ::ₘ a 1 ::ₘ a 2 ::ₘ a 3 ::ₘ 0 := rfl
  rw [h]
  simp only [Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, Fin.sum_univ_four, Fin.prod_univ_four, tripleSum,
    pairProducts, edges, Multiset.sum_cons, Multiset.sum_zero, map_add, map_mul, map_zero]
  ring

/-- Positive areas are determined as a multiset by their sum and the six pair products. -/
theorem areas_eq_of_pairProducts {a b : Face → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hs : ∑ i, a i = ∑ i, b i) (hp : pairProducts a = pairProducts b) :
    (List.ofFn a : Multiset ℝ) = (List.ofFn b : Multiset ℝ) := by
  have hprod : ∏ i, a i = ∏ i, b i := by
    apply (pow_left_inj₀ (Finset.prod_pos (fun i _ => ha i)).le
      (Finset.prod_pos (fun i _ => hb i)).le (show 3 ≠ 0 by decide)).mp
    rw [← prod_pairProducts, ← prod_pairProducts, hp]
  have htriple : tripleSum a = tripleSum b := by
    have h := sum_pairProducts_sq a
    rw [hp, hs, hprod] at h
    have hpos : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
    apply mul_left_cancel₀ hpos.ne'
    linarith only [h, sum_pairProducts_sq b]
  rw [← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn a : Multiset ℝ),
    ← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn b : Multiset ℝ),
    area_quartic, area_quartic, hs, hp, htriple, hprod]

/-- Ordering the faces by area puts two equal area multisets in the same order. -/
theorem sorted_areas_eq {a b : Face → ℝ}
    (h : (List.ofFn a : Multiset ℝ) = (List.ofFn b : Multiset ℝ)) :
    a ∘ Tuple.sort a = b ∘ Tuple.sort b := by
  have hp := ((Tuple.sort a).ofFn_comp_perm a).trans
    ((Multiset.coe_eq_coe.mp h).trans ((Tuple.sort b).ofFn_comp_perm b).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort a).sortedLE_ofFn.pairwise (Tuple.monotone_sort b).sortedLE_ofFn.pairwise)

end HearingTetrahedra.TetraGram
