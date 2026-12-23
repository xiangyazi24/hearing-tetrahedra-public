import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Record increments of a finite sequence

The maximum of a finite sequence of extended nonnegative numbers is the sum of the amounts by which
each term exceeds all earlier terms.  A product of several maxima therefore expands into a finite
sum of products of nonnegative terms.  Comparing a term only with a bounded number of its
predecessors enlarges the increment by at most a sum of pairwise minima.
-/

noncomputable section

open Finset
open scoped ENNReal

namespace HearingTetrahedra.BridgeGerm

/-- The amount by which the term at `j` exceeds all earlier terms. -/
def record (x : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ := x j - (range j).sup x

/-- The amount by which the term at `j` exceeds the `K` preceding terms. -/
def localRecord (K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ := x j - (Ico (j - K) j).sup x

/-- The record increments sum to the maximum. -/
theorem sum_record (x : ℕ → ℝ≥0∞) (N : ℕ) : ∑ j ∈ range N, record x j = (range N).sup x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, record, add_tsub_eq_max, range_add_one, sup_insert, sup_comm]

/-- A record increment is at most the term. -/
theorem record_le (x : ℕ → ℝ≥0∞) (j : ℕ) : record x j ≤ x j := tsub_le_self

/-- A local record increment is at most the term. -/
theorem localRecord_le (K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) : localRecord K x j ≤ x j := tsub_le_self

/-- Comparing with fewer predecessors does not decrease the increment. -/
theorem record_le_localRecord (K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) : record x j ≤ localRecord K x j :=
  tsub_le_tsub_left (sup_mono fun _ hk => mem_range.mpr (mem_Ico.mp hk).2) _

/-- The error of a local increment is a sum of pairwise minima with distant predecessors. -/
theorem localRecord_le_record_add (K : ℕ) (x : ℕ → ℝ≥0∞) (j : ℕ) :
    localRecord K x j ≤ record x j + ∑ k ∈ range (j - K), min (x j) (x k) := by
  have hr : range j = range (j - K) ∪ Ico (j - K) j := by
    ext k
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have h1 : (range (j - K)).sup (fun k => min (x j) (x k)) ≤
      ∑ k ∈ range (j - K), min (x j) (x k) :=
    Finset.sup_le fun k hk => single_le_sum (f := fun k => min (x j) (x k))
      (fun _ _ => zero_le) hk
  refine le_trans ?_ (add_le_add le_rfl h1)
  have h2 : (range (j - K)).sup (fun k => min (x j) (x k)) = min (x j) ((range (j - K)).sup x) :=
    (Finset.sup_inf_distrib_left (range (j - K)) x (x j)).symm
  rw [h2, record, localRecord, hr, sup_union]
  set A := (range (j - K)).sup x
  set B := (Ico (j - K) j).sup x
  rcases le_total A B with h | h
  · rw [max_eq_right h]
    exact le_self_add
  · rw [max_eq_left h]
    rcases le_total (x j) A with h3 | h3
    · rw [min_eq_left h3]
      exact tsub_le_self.trans le_add_self
    · rw [min_eq_right h3, tsub_add_cancel_of_le h3]
      exact tsub_le_self

/-- A product of maxima is the sum over all choices of positions of the products of record
increments. -/
theorem prod_sup_eq_sum_prod_record {I : Type*} [Fintype I] [DecidableEq I] (N : ℕ)
    (x : I → ℕ → ℝ≥0∞) :
    ∏ i, (range N).sup (x i) = ∑ t : I → Fin N, ∏ i, record (x i) (t i) := by
  have h (i : I) : (range N).sup (x i) = ∑ j : Fin N, record (x i) j := by
    rw [← sum_record, sum_range]
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Replacing all increments in a product by local increments costs at most a sum of products in
which one factor is a pairwise minimum. -/
theorem prod_localRecord_le {I : Type*} [Fintype I] [DecidableEq I] (K : ℕ) (x : I → ℕ → ℝ≥0∞)
    (t : I → ℕ) :
    ∏ i, localRecord K (x i) (t i) ≤ ∏ i, record (x i) (t i) +
      ∑ i, ∑ k ∈ range (t i - K), min (x i (t i)) (x i k) * ∏ l ∈ univ.erase i, x l (t l) := by
  have h (s : Finset I) : ∏ i ∈ s, localRecord K (x i) (t i) ≤ ∏ i ∈ s, record (x i) (t i) +
      ∑ i ∈ s, (∑ k ∈ range (t i - K), min (x i (t i)) (x i k)) *
        ∏ l ∈ s.erase i, x l (t l) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
      have h1 : ∑ i ∈ s, (∑ k ∈ range (t i - K), min (x i (t i)) (x i k)) *
          ∏ l ∈ (insert a s).erase i, x l (t l) =
          x a (t a) * ∑ i ∈ s, (∑ k ∈ range (t i - K), min (x i (t i)) (x i k)) *
            ∏ l ∈ s.erase i, x l (t l) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hai : a ≠ i := fun h => ha (h ▸ hi)
        rw [erase_insert_of_ne hai, prod_insert (fun h => ha (mem_of_mem_erase h))]
        ring
      rw [h1]
      set E := ∑ k ∈ range (t a - K), min (x a (t a)) (x a k)
      set P := ∏ i ∈ s, localRecord K (x i) (t i)
      set Q := ∏ i ∈ s, record (x i) (t i)
      set G := ∑ i ∈ s, (∑ k ∈ range (t i - K), min (x i (t i)) (x i k)) *
        ∏ l ∈ s.erase i, x l (t l)
      set X := ∏ i ∈ s, x i (t i)
      have h2 : localRecord K (x a) (t a) ≤ record (x a) (t a) + E := localRecord_le_record_add _ _ _
      have h3 : P ≤ X := prod_le_prod' fun i _ => localRecord_le _ _ _
      calc localRecord K (x a) (t a) * P ≤ (record (x a) (t a) + E) * P := mul_le_mul_left h2 _
        _ = record (x a) (t a) * P + E * P := add_mul _ _ _
        _ ≤ record (x a) (t a) * (Q + G) + E * X :=
            add_le_add (mul_le_mul_right ih _) (mul_le_mul_right h3 _)
        _ ≤ (record (x a) (t a) * Q + x a (t a) * G) + E * X := by
            rw [mul_add]
            exact add_le_add (add_le_add le_rfl (mul_le_mul_left (record_le _ _) _)) le_rfl
        _ = _ := by ring
  refine (h univ).trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  rw [sum_mul]

/-- Record increments of measurable sequences are measurable. -/
theorem measurable_record {Ω : Type*} [MeasurableSpace Ω] {x : ℕ → Ω → ℝ≥0∞}
    (hx : ∀ k, Measurable (x k)) (j : ℕ) : Measurable fun ω => record (fun k => x k ω) j := by
  have h : Measurable fun ω => (range j).sup fun k => x k ω := by
    simp only [Finset.sup_eq_iSup]
    exact Measurable.biSup _ (Finset.countable_toSet _) fun k _ => hx k
  exact (hx j).sub h

/-- Local record increments of measurable sequences are measurable. -/
theorem measurable_localRecord {Ω : Type*} [MeasurableSpace Ω] {x : ℕ → Ω → ℝ≥0∞}
    (hx : ∀ k, Measurable (x k)) (K j : ℕ) :
    Measurable fun ω => localRecord K (fun k => x k ω) j := by
  have h : Measurable fun ω => (Ico (j - K) j).sup fun k => x k ω := by
    simp only [Finset.sup_eq_iSup]
    exact Measurable.biSup _ (Finset.countable_toSet _) fun k _ => hx k
  exact (hx j).sub h

end HearingTetrahedra.BridgeGerm
