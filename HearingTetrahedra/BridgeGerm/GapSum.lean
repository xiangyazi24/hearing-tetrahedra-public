import HearingTetrahedra.BridgeGerm.CutPlaces
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Sums over schedules as sums over gaps

The sum over all anchors on the circle is, for a function invariant under turning, a sum over the schedules
that start at zero, and hence over the orders and over the gaps in the given order.  Which gap vectors
belong to an order depends only on the set of vanishing gaps.
-/

noncomputable section

open Finset
open scoped ENNReal

namespace HearingTetrahedra.BridgeGerm

variable {n : ℕ}

/-- The gap vectors that belong to an order: anchors at the same place are ordered by their
labels, and the last gap does not vanish. -/
def Admissible (σ : Equiv.Perm (Fin n)) (g : Fin (n + 1) → ℕ) : Prop :=
  (∀ i j : Fin n, i < j → (∀ l : Fin (n + 1), (i : ℕ) < l → (l : ℕ) ≤ j → g l = 0) → σ i < σ j) ∧
    ∀ j : Fin n, ∃ l : Fin (n + 1), (j : ℕ) < l ∧ g l ≠ 0

/-- Whether a gap vector belongs to an order depends only on its zeros. -/
theorem admissible_congr {σ : Equiv.Perm (Fin n)} {g g' : Fin (n + 1) → ℕ}
    (h : ∀ l, g l = 0 ↔ g' l = 0) : Admissible σ g ↔ Admissible σ g' := by
  simp only [Admissible, ne_eq, h]

/-- The schedule in the given order. -/
theorem gapPlaces_apply (σ : Equiv.Perm (Fin n)) (g : Fin (n + 1) → ℕ) (i : Fin n) :
    gapPlaces σ g (σ i) = ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ i), g l := by
  rw [gapPlaces, Equiv.symm_apply_apply]

/-- Sums over later initial segments. -/
theorem sum_initial_add (g : Fin (n + 1) → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ j), g l =
      ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ i), g l +
        ∑ l ∈ univ.filter (fun l : Fin (n + 1) => i < (l : ℕ) ∧ (l : ℕ) ≤ j), g l := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [disjoint_filter]
    intro l _ h1 h2
    omega

/-- The order of a schedule with given gaps. -/
theorem sort_gapPlaces_iff (σ : Equiv.Perm (Fin n)) {g : Fin (n + 1) → ℕ} {N : ℕ}
    (hg : ∑ l, g l = N) :
    (σ = Tuple.sort (gapPlaces σ g) ∧ ∀ j, gapPlaces σ g j < N) ↔ Admissible σ g := by
  rw [Tuple.eq_sort_iff, Admissible]
  have hmono : Monotone (gapPlaces σ g ∘ σ) := by
    intro i j hij
    simp only [Function.comp_apply, gapPlaces_apply]
    rw [sum_initial_add g (Fin.le_def.mp hij)]
    exact Nat.le_add_right _ _
  refine and_congr ?_ ?_
  · rw [and_iff_right hmono]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
    refine imp_congr_left ?_
    simp only [gapPlaces_apply]
    rw [sum_initial_add g (Fin.lt_def.mp hij).le, left_eq_add, sum_eq_zero_iff]
    simp only [mem_filter, mem_univ, true_and, and_imp]
  · rw [← σ.forall_congr_right]
    refine forall_congr' fun j => ?_
    have h1 : ∑ l, g l = ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ j), g l +
        ∑ l ∈ univ.filter (fun l : Fin (n + 1) => ¬(l : ℕ) ≤ j), g l :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    rw [gapPlaces_apply, ← hg, h1, Nat.lt_add_right_iff_pos, Nat.pos_iff_ne_zero, ne_eq,
      sum_eq_zero_iff]
    simp only [mem_filter, mem_univ, true_and, not_le, not_forall, exists_prop, ne_eq]

/-- Gap vectors with the same sum and the same schedule agree. -/
theorem gapPlaces_injective (σ : Equiv.Perm (Fin n)) {g g' : Fin (n + 1) → ℕ}
    (hsum : ∑ l, g l = ∑ l, g' l) (h : gapPlaces σ g = gapPlaces σ g') : g = g' := by
  have h1 (r : ℕ) : ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) < r), g l =
      ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) < r), g' l := by
    rcases r with _ | r
    · simp
    · by_cases hr : r < n
      · have h2 := congrFun h (σ ⟨r, hr⟩)
        simpa only [gapPlaces_apply, Nat.lt_succ_iff] using h2
      · have h2 : univ.filter (fun l : Fin (n + 1) => (l : ℕ) < r + 1) = univ :=
          filter_true_of_mem fun l _ => by omega
        rw [h2, hsum]
  funext l
  have h3 (f : Fin (n + 1) → ℕ) : ∑ k ∈ univ.filter (fun k : Fin (n + 1) => (k : ℕ) < l + 1), f k =
      f l + ∑ k ∈ univ.filter (fun k : Fin (n + 1) => (k : ℕ) < l), f k := by
    rw [← sum_insert (by simp)]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have h4 := h1 (l + 1)
  rw [h3, h3, h1 l] at h4
  omega

/-- Every ordered schedule has gaps. -/
theorem exists_gaps (σ : Equiv.Perm (Fin n)) {u : Fin n → ℕ} {N : ℕ} (hu : Monotone (u ∘ σ))
    (hN : ∀ j, u j ≤ N) : ∃ g : Fin (n + 1) → ℕ, ∑ l, g l = N ∧ gapPlaces σ g = u := by
  let T : ℕ → ℕ := fun r => match r with
    | 0 => 0
    | r + 1 => if h : r < n then u (σ ⟨r, h⟩) else N
  have hT : Monotone T := by
    refine monotone_nat_of_le_succ fun r => ?_
    rcases r with _ | r
    · exact Nat.zero_le _
    · simp only [T]
      split_ifs with h1 h2 h2
      · exact hu (Fin.le_def.mpr (Nat.le_succ r))
      · exact hN _
      · omega
      · exact le_rfl
  have hsum (r : ℕ) (hr : r ≤ n) :
      ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ r), (T (l + 1) - T l) = T (r + 1) := by
    have h1 : ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ r), (T (l + 1) - T l) =
        ∑ l ∈ range (r + 1), (T (l + 1) - T l) := by
      refine sum_bij (fun l _ => (l : ℕ)) ?_ ?_ ?_ ?_
      · intro l hl
        rw [mem_filter] at hl
        exact mem_range.mpr (by omega)
      · exact fun l _ l' _ h => Fin.ext h
      · intro l hl
        rw [mem_range] at hl
        exact ⟨⟨l, by omega⟩, by simp; omega, rfl⟩
      · exact fun _ _ => rfl
    rw [h1, sum_range_tsub hT]
    exact Nat.sub_zero _
  refine ⟨fun l => T (l + 1) - T l, ?_, ?_⟩
  · have h1 := hsum n le_rfl
    rw [filter_true_of_mem fun l _ => by omega] at h1
    rw [h1]
    simp [T]
  · funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [gapPlaces_apply, hsum i i.2.le]
    simp [T]

/-- The gap vectors of an order for a circle of given length. -/
def gapSet (σ : Equiv.Perm (Fin n)) (N : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (univ.piAntidiag N).filter (Admissible σ)

/-- Membership in the set of gap vectors. -/
theorem mem_gapSet {σ : Equiv.Perm (Fin n)} {N : ℕ} {g : Fin (n + 1) → ℕ} :
    g ∈ gapSet σ N ↔ ∑ l, g l = N ∧ Admissible σ g := by
  classical
  simp [gapSet, mem_piAntidiag]

/-- The sum over the schedules in a given order is a sum over gaps. -/
theorem sum_order_eq {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin n)) (N : ℕ)
    (f : (Fin n → ℕ) → M) :
    ∑ u ∈ univ.filter (fun u : Fin n → Fin N => Tuple.sort (fun j => (u j : ℕ)) = σ),
      f (fun j => u j) = ∑ g ∈ gapSet σ N, f (gapPlaces σ g) := by
  symm
  refine sum_bij (fun g hg j => ⟨gapPlaces σ g j,
    ((sort_gapPlaces_iff σ (mem_gapSet.mp hg).1).mpr (mem_gapSet.mp hg).2).2 j⟩) ?_ ?_ ?_ ?_
  · intro g hg
    have h := (sort_gapPlaces_iff σ (mem_gapSet.mp hg).1).mpr (mem_gapSet.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _, h.1.symm⟩
  · intro g hg g' hg' h
    refine gapPlaces_injective σ ((mem_gapSet.mp hg).1.trans (mem_gapSet.mp hg').1.symm) ?_
    funext j
    exact congrArg Fin.val (congrFun h j)
  · intro u hu
    have h1 := (mem_filter.mp hu).2
    have h2 : Monotone ((fun j => (u j : ℕ)) ∘ σ) := h1 ▸ Tuple.monotone_sort _
    obtain ⟨g, hg, hgu⟩ := exists_gaps σ h2 fun j => (u j).2.le
    have h3 : Admissible σ g := (sort_gapPlaces_iff σ hg).mp
      ⟨by rw [hgu, h1], fun j => by rw [hgu]; exact (u j).2⟩
    exact ⟨g, mem_gapSet.mpr ⟨hg, h3⟩, funext fun j => Fin.ext (congrFun hgu j)⟩
  · exact fun _ _ => rfl

/-- The number of gap vectors. -/
theorem card_gapSet_le (σ : Equiv.Perm (Fin n)) (N : ℕ) : #(gapSet σ N) ≤ N ^ n := by
  have h := sum_order_eq σ N fun _ => 1
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  rw [← h]
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Sums over all anchors of a function invariant under turning. -/
theorem sum_turn_invariant {N : ℕ} (f : (Fin (n + 1) → ℕ) → ℝ≥0∞)
    (hf : ∀ s < N, ∀ u : Fin (n + 1) → ℕ, (∀ i, u i < N) → f (fun i => (s + u i) % N) = f u) :
    ∑ t : Fin (n + 1) → Fin N, f (fun i => t i) =
      N * ∑ u : Fin n → Fin N, f (Fin.cons 0 fun j => (u j : ℕ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have := NeZero.of_pos hN
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
  have h1 (s : Fin N) : ∑ y : Fin n → Fin N,
      f (fun i => ((Fin.consEquiv fun _ : Fin (n + 1) => Fin N) (s, y) i : ℕ)) =
        ∑ u : Fin n → Fin N, f (Fin.cons 0 fun j => (u j : ℕ)) := by
    refine (Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr (Equiv.addLeft s)) _ _
      fun u => ?_).symm
    rw [← hf s s.2 (Fin.cons 0 fun j => (u j : ℕ)) fun i => Fin.cases hN (fun j => (u j).2) i]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.consEquiv, Nat.mod_eq_of_lt s.2]
    · simp [Fin.consEquiv, Fin.val_add]
  rw [sum_congr rfl fun s _ => h1 s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Sums over anchors as sums over orders and gaps.** -/
theorem sum_anchors_eq_gaps {N : ℕ} (f : (Fin (n + 1) → ℕ) → ℝ≥0∞)
    (hf : ∀ s < N, ∀ u : Fin (n + 1) → ℕ, (∀ i, u i < N) → f (fun i => (s + u i) % N) = f u) :
    ∑ t : Fin (n + 1) → Fin N, f (fun i => t i) =
      N * ∑ σ : Equiv.Perm (Fin n), ∑ g ∈ gapSet σ N, f (Fin.cons 0 (gapPlaces σ g)) := by
  rw [sum_turn_invariant f hf]
  congr 1
  rw [← sum_fiberwise univ (fun u : Fin n → Fin N => Tuple.sort fun j => (u j : ℕ))]
  exact sum_congr rfl fun σ _ => sum_order_eq σ N fun u => f (Fin.cons 0 u)

end HearingTetrahedra.BridgeGerm
