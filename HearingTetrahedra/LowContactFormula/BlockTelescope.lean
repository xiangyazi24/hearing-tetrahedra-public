import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Records of a two-sided sequence

The records of a sequence indexed by the integers sum to its supremum when the
sequence vanishes at minus infinity.  Products of records with finite windows are
compared with products of full records.
-/

noncomputable section

open Finset Filter
open scoped ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

/-- The excess of the term at `j` over the `K` preceding terms. -/
def lineRecord (K : ℕ) (x : ℤ → ℝ≥0∞) (j : ℤ) : ℝ≥0∞ := x j - (Ico (j - K) j).sup x

/-- The excess of the term at `j` over all preceding terms. -/
def fullRecord (x : ℤ → ℝ≥0∞) (j : ℤ) : ℝ≥0∞ := x j - ⨆ k : ℕ, x (j - 1 - k)

theorem lineRecord_le (K : ℕ) (x : ℤ → ℝ≥0∞) (j : ℤ) : lineRecord K x j ≤ x j := tsub_le_self

theorem fullRecord_le (x : ℤ → ℝ≥0∞) (j : ℤ) : fullRecord x j ≤ x j := tsub_le_self

theorem fullRecord_le_lineRecord (K : ℕ) (x : ℤ → ℝ≥0∞) (j : ℤ) :
    fullRecord x j ≤ lineRecord K x j := by
  refine tsub_le_tsub_left (Finset.sup_le fun k hk => ?_) _
  obtain ⟨-, h2⟩ := mem_Ico.mp hk
  refine le_iSup_of_le (j - 1 - k).toNat (le_of_eq ?_)
  congr 1
  omega

/-- The error of a finite window is a sum of pairwise minima. -/
theorem lineRecord_le_add (K : ℕ) (x : ℤ → ℝ≥0∞) (j : ℤ) :
    lineRecord K x j ≤ fullRecord x j + ∑' k : ℕ, min (x j) (x (j - K - 1 - k)) := by
  set A := (Ico (j - K) j).sup x
  set B := ⨆ k : ℕ, x (j - K - 1 - k)
  have h1 : ⨆ k : ℕ, x (j - 1 - k) ≤ max A B := by
    refine iSup_le fun k => ?_
    rcases lt_or_ge k K with h | h
    · exact le_max_of_le_left (Finset.le_sup (f := x) (mem_Ico.mpr ⟨by omega, by omega⟩))
    · refine le_max_of_le_right (le_iSup_of_le (k - K) (le_of_eq ?_))
      congr 1
      omega
  have h2 : min (x j) B ≤ ∑' k : ℕ, min (x j) (x (j - K - 1 - k)) := by
    rw [inf_iSup_eq]
    exact iSup_le fun k => ENNReal.le_tsum (f := fun k : ℕ => min (x j) (x (j - K - 1 - k))) k
  refine le_trans ?_ (add_le_add (tsub_le_tsub_left h1 _) h2)
  change x j - A ≤ x j - max A B + min (x j) B
  rcases le_total B A with h | h
  · rw [max_eq_left h]
    exact le_self_add
  · rw [max_eq_right h]
    rcases le_total (x j) B with h3 | h3
    · rw [min_eq_left h3]
      exact tsub_le_self.trans le_add_self
    · rw [min_eq_right h3, tsub_add_cancel_of_le h3]
      exact tsub_le_self

/-- A product of factors with errors. -/
theorem prod_le_prod_add {I : Type*} [DecidableEq I] (s : Finset I) {a r e x : I → ℝ≥0∞}
    (h : ∀ i, a i ≤ r i + e i) (ha : ∀ i, a i ≤ x i) (hr : ∀ i, r i ≤ x i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, r i + ∑ i ∈ s, e i * ∏ l ∈ s.erase i, x l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj, erase_insert hj]
    have h1 : ∑ i ∈ s, e i * ∏ l ∈ (insert j s).erase i, x l =
        x j * ∑ i ∈ s, e i * ∏ l ∈ s.erase i, x l := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [erase_insert_of_ne hji, prod_insert fun h => hj (mem_of_mem_erase h)]
      ring
    rw [h1]
    calc a j * ∏ i ∈ s, a i ≤ (r j + e j) * ∏ i ∈ s, a i := by gcongr; exact h j
      _ = r j * ∏ i ∈ s, a i + e j * ∏ i ∈ s, a i := add_mul _ _ _
      _ ≤ r j * (∏ i ∈ s, r i + ∑ i ∈ s, e i * ∏ l ∈ s.erase i, x l) + e j * ∏ i ∈ s, x i :=
          add_le_add (mul_le_mul_right ih _) (mul_le_mul_right (prod_le_prod' fun i _ => ha i) _)
      _ ≤ r j * ∏ i ∈ s, r i + x j * (∑ i ∈ s, e i * ∏ l ∈ s.erase i, x l) + e j * ∏ i ∈ s, x i :=
          by
          rw [mul_add]
          gcongr
          exact hr j
      _ = _ := by ring

/-- The supremum of all terms before `m`. -/
private def before (x : ℤ → ℝ≥0∞) (m : ℤ) : ℝ≥0∞ := ⨆ k : ℕ, x (m - 1 - k)

private theorem before_succ (x : ℤ → ℝ≥0∞) (m : ℤ) :
    fullRecord x m + before x m = before x (m + 1) := by
  rw [fullRecord, before, tsub_add_eq_max]
  refine le_antisymm (max_le ?_ (iSup_le fun k => ?_)) (iSup_le fun k => ?_)
  · refine le_iSup_of_le 0 (le_of_eq ?_)
    congr 1
    simp
  · refine le_iSup_of_le (k + 1) (le_of_eq ?_)
    congr 1
    push_cast
    ring
  · rcases k with _ | k
    · refine le_max_of_le_left (le_of_eq ?_)
      congr 1
      simp
    · refine le_max_of_le_right (le_iSup_of_le k (le_of_eq ?_))
      congr 1
      push_cast
      ring

private theorem sum_before (x : ℤ → ℝ≥0∞) (m : ℤ) (n : ℕ) :
    ∑ k ∈ range n, fullRecord x (m + k) + before x m = before x (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_right_comm, ih, add_comm, before_succ]
    congr 1
    push_cast
    ring

/-- **The records sum to the supremum**, if the terms tend to zero at minus infinity in the
summable sense after truncation at a positive level. -/
theorem tsum_fullRecord (x : ℤ → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : ∑' k : ℕ, min c (x (-1 - k)) ≠ ⊤) : ∑' j : ℤ, fullRecord x j = ⨆ j, x j := by
  have hbl (m : ℤ) : before x m ≤ ⨆ j, x j := iSup_le fun k => le_iSup x _
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j ∈ T, |j| ≤ M := by
      refine ⟨T.sup fun j => j.natAbs, fun j hj => ?_⟩
      have h1 := Finset.le_sup (f := fun j : ℤ => j.natAbs) hj
      beta_reduce at h1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    have h1 : T ⊆ (range (2 * M + 1)).image fun k : ℕ => -(M : ℤ) + k := fun j hj => by
      have h2 := abs_le.mp (hM j hj)
      exact mem_image.mpr ⟨(j + M).toNat, mem_range.mpr (by omega), by omega⟩
    refine (sum_le_sum_of_subset h1).trans ?_
    rw [sum_image fun a _ b _ hab => by simpa using hab]
    exact le_self_add.trans ((sum_before x (-M) (2 * M + 1)).le.trans (hbl _))
  · -- the part before a very early time is small
    have ht := ENNReal.tendsto_sum_nat_add _ h
    have hle (M : ℕ) (hM : ∑' k : ℕ, min c (x (-1 - (k + M : ℕ))) < c) :
        before x (-M) ≤ ∑' k : ℕ, min c (x (-1 - (k + M : ℕ))) := by
      refine iSup_le fun k => ?_
      have h1 := ENNReal.le_tsum (f := fun k : ℕ => min c (x (-1 - (k + M : ℕ)))) k
      have h2 : (-(M : ℤ) - 1 - k) = -1 - (k + M : ℕ) := by push_cast; ring
      rw [h2]
      rcases le_total c (x (-1 - (k + M : ℕ))) with h3 | h3
      · beta_reduce at h1
        rw [min_eq_left h3] at h1
        exact absurd (h1.trans_lt hM) (lt_irrefl _)
      · beta_reduce at h1
        rwa [min_eq_right h3] at h1
    have h3 : Tendsto (fun M : ℕ => ∑' j : ℤ, fullRecord x j +
        ∑' k : ℕ, min c (x (-1 - (k + M : ℕ)))) atTop (𝓝 (∑' j : ℤ, fullRecord x j + 0)) :=
      tendsto_const_nhds.add ht
    rw [add_zero] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [ht.eventually_lt_const (pos_iff_ne_zero.mpr hc),
      eventually_ge_atTop j.natAbs] with M hM hjM
    have h4 := sum_before x (-M) (j + M + 1).toNat
    have h5 : -(M : ℤ) + ((j + M + 1).toNat : ℤ) = j + 1 := by omega
    rw [h5] at h4
    have h6 : x j ≤ before x (j + 1) := le_iSup_of_le 0 (le_of_eq (by congr 1; simp))
    refine h6.trans (h4.symm.le.trans (add_le_add ?_ (hle M hM)))
    have h7 : ∑ k ∈ range (j + M + 1).toNat, fullRecord x (-M + k) =
        ∑ j ∈ (range (j + M + 1).toNat).image fun k : ℕ => -(M : ℤ) + k, fullRecord x j :=
      (sum_image fun a _ b _ hab => by simpa using hab).symm
    rw [h7]
    exact ENNReal.sum_le_tsum _

/-- A product of sums over a finite set of coordinates. -/
theorem tsum_prod_apply {I : Type*} [Fintype I] (f : I → ℤ → ℝ≥0∞) :
    ∑' g : I → ℤ, ∏ i, f i (g i) = ∏ i, ∑' n, f i n := by
  have hfin (n : ℕ) (f : Fin n → ℤ → ℝ≥0∞) :
      ∑' g : Fin n → ℤ, ∏ i, f i (g i) = ∏ i, ∑' n, f i n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, ENNReal.tsum_prod',
          Fin.prod_univ_succ,
        ← ih fun i => f i.succ, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun m => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun g => ?_
      rw [Fin.prod_univ_succ]
      rfl
  let e := Fintype.equivFin I
  have h := hfin _ fun i => f (e.symm i)
  rw [← Equiv.prod_comp e.symm fun i => ∑' n, f i n, ← h,
    ← (Equiv.arrowCongr e (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun g => ?_
  rw [← Equiv.prod_comp e.symm fun i => f i (g i)]
  rfl

/-- The same with one coordinate held at zero. -/
theorem tsum_pinned {I : Type*} [Fintype I] [DecidableEq I] (p : I) (f : I → ℤ → ℝ≥0∞) :
    ∑' g : {g : I → ℤ // g p = 0}, ∏ i, f i (g.1 i) =
      f p 0 * ∏ i ∈ univ.erase p, ∑' n, f i n := by
  let f' : I → ℤ → ℝ≥0∞ := fun i n => if i = p ∧ n ≠ 0 then 0 else f i n
  have h1 : ∑' g : {g : I → ℤ // g p = 0}, ∏ i, f i (g.1 i) = ∑' g : I → ℤ, ∏ i, f' i (g i) := by
    refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset
      (f := fun g : I → ℤ => ∏ i, f' i (g i)) (s := {g : I → ℤ | g p = 0}) ?_)
    · refine tsum_congr fun g => prod_congr rfl fun i _ => ?_
      refine (if_neg fun h => h.2 ?_).symm
      rw [h.1]
      exact g.2
    · intro g hg
      by_contra h
      exact hg (prod_eq_zero (mem_univ p) (if_pos ⟨rfl, h⟩))
  rw [h1, tsum_prod_apply, ← mul_prod_erase _ _ (mem_univ p)]
  congr 1
  · rw [tsum_eq_single 0 fun n hn => if_pos ⟨rfl, hn⟩]
    exact if_neg fun h => h.2 rfl
  · refine prod_congr rfl fun i hi => tsum_congr fun n => ?_
    exact if_neg fun h => ne_of_mem_erase hi h.1

end HearingTetrahedra.LowContactFormula
