import HearingTetrahedra.LowContactFormula.BlockDensity
import HearingTetrahedra.LowContactFormula.BlockFactor

/-!
# Two groups of labels at a large distance

If the second group of labels is far behind the first, a shift of the second group multiplies the
term by the exponential of its exponent.  When this exponent vanishes, the sum of the
differences under the shift is the product of the sums of the two groups.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

universe u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]

/-- The labels of the second group. -/
def backSet (I₁ I₂ : Type*) [Fintype I₂] : Finset (I₁ ⊕ I₂) := (∅ : Finset I₁).disjSum univ

omit [Fintype I₁] [DecidableEq I₁] [DecidableEq I₂] in
/-- The labels of the second group belong to the back set. -/
theorem inr_mem_backSet (j : I₂) : (Sum.inr j : I₁ ⊕ I₂) ∈ backSet I₁ I₂ := by simp [backSet]

omit [Fintype I₁] [DecidableEq I₁] [DecidableEq I₂] in
/-- The labels of the first group do not belong to the back set. -/
theorem inl_notMem_backSet (i : I₁) : (Sum.inl i : I₁ ⊕ I₂) ∉ backSet I₁ I₂ := by simp [backSet]

/-! ### Exponents of the groups -/

omit [Fintype I₁] [FiniteDimensional ℝ V] [DecidableEq I₁] [DecidableEq I₂] in
/-- The exponent of the back set is the total exponent of the second group. -/
theorem subsetExponent_backSet (b : I₁ ⊕ I₂ → V) (w : V) :
    subsetExponent b w (backSet I₁ I₂) = subsetExponent (fun j => b (.inr j)) w univ := by
  rw [subsetExponent, subsetExponent, backSet, sum_disjSum, sum_empty, zero_add]

omit [Fintype I₁] [FiniteDimensional ℝ V] [DecidableEq I₁] [DecidableEq I₂] in
/-- The exponent of labels in front, together with the second group. -/
theorem subsetExponent_front (b : I₁ ⊕ I₂ → V) (w : V) (J : Finset I₁) :
    subsetExponent (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) J =
      subsetExponent b w (J.disjSum univ) - subsetExponent b w (backSet I₁ I₂) := by
  rw [subsetExponent_backSet, subsetExponent, subsetExponent, subsetExponent, sum_disjSum,
    inner_add_right, inner_add_left, norm_add_sq_real,
    real_inner_comm (∑ i ∈ J, b (.inl i)) (∑ j, b (.inr j))]
  ring

omit [FiniteDimensional ℝ V] [DecidableEq I₁] [DecidableEq I₂] in
/-- At a wall, both groups are critical and strict. -/
theorem wall_strict {b : I₁ ⊕ I₂ → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    (h0 : subsetExponent b w (backSet I₁ I₂) = 0)
    (hJ : ∀ J : Finset (I₁ ⊕ I₂), J.Nonempty → J ≠ univ → J ≠ backSet I₁ I₂ →
      subsetExponent b w J < 0) :
    (subsetExponent (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) univ = 0 ∧
      IsStrict (fun i => b (.inl i)) (w + ∑ j, b (.inr j))) ∧
    (subsetExponent (fun j => b (.inr j)) w univ = 0 ∧ IsStrict (fun j => b (.inr j)) w) := by
  refine ⟨⟨?_, fun J h1 h2 => ?_⟩, ?_, fun J h1 h2 => ?_⟩
  · rw [subsetExponent_front, h0, univ_disjSum_univ, hcrit, sub_zero]
  · obtain ⟨i, hi⟩ := h1
    rw [subsetExponent_front, h0, sub_zero]
    refine hJ _ ⟨.inl i, by simpa using hi⟩ (fun h3 => h2 (eq_univ_iff_forall.mpr fun l => ?_))
      fun h3 => inl_notMem_backSet i (h3 ▸ (by simpa using hi : Sum.inl i ∈ J.disjSum univ))
    have h4 : (Sum.inl l : I₁ ⊕ I₂) ∈ J.disjSum univ := h3 ▸ mem_univ _
    simpa using h4
  · rw [← subsetExponent_backSet, h0]
  · obtain ⟨j, hj⟩ := h1
    have h3 : subsetExponent (fun j => b (.inr j)) w J =
        subsetExponent b w ((∅ : Finset I₁).disjSum J) := by
      rw [subsetExponent, subsetExponent, sum_disjSum, sum_empty, zero_add]
    have h4 (h5 : ∀ l, (Sum.inr l : I₁ ⊕ I₂) ∈ (∅ : Finset I₁).disjSum J) : J = univ :=
      eq_univ_iff_forall.mpr fun l => by simpa using h5 l
    rw [h3]
    exact hJ _ ⟨.inr j, by simpa using hj⟩ (fun h5 => h2 (h4 fun l => h5 ▸ mem_univ _))
      fun h5 => h2 (h4 fun l => h5 ▸ inr_mem_backSet l)

/-! ### Shifts of the second group -/

/-- The shift of the second group. -/
def pushBack (n : ℤ) (g : I₁ ⊕ I₂ → ℤ) : I₁ ⊕ I₂ → ℤ :=
  Sum.elim (fun i => g (.inl i)) fun j => g (.inr j) + n

/-- The second group is behind the first by more than the window `K`. -/
def Separated (K : ℕ) (g : I₁ ⊕ I₂ → ℤ) : Prop := ∀ i j, g (.inl i) + K + 1 ≤ g (.inr j)

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- Separated relative places have separated anchors. -/
private theorem anchors_separated {K : ℕ} {g : I₁ ⊕ I₂ → ℤ} (h : Separated K g) (i : I₁) (j : I₂) :
    anchors K g (.inl i) + K + 1 ≤ anchors K g (.inr j) := by
  have h1 := anchors_cast K g (.inl i)
  have h2 := anchors_cast K g (.inr j)
  have h3 := h i j
  omega

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- **A shift of the second group.** -/
theorem blockTerm_pushBack {K : ℕ} {b : I₁ ⊕ I₂ → V} {w : V}
    (hcrit : subsetExponent b w univ = 0) {g : I₁ ⊕ I₂ → ℤ} (h : Separated K g) :
    blockTerm K b w (pushBack 1 g) =
      Real.exp (subsetExponent b w (backSet I₁ I₂)) * blockTerm K b w g := by
  let S := anchors K g
  let S' : I₁ ⊕ I₂ → ℕ := Sum.elim (fun i => S (.inl i)) fun j => S (.inr j) + 1
  have hS (i) : K ≤ S i := le_anchors K g i
  have hS' (i) : K ≤ S' i := by
    rcases i with i | j
    · exact hS _
    · exact (hS (.inr j)).trans (Nat.le_succ _)
  have h1 : placedMoment K b w (anchors K (pushBack 1 g)) = placedMoment K b w S' := by
    refine placedMoment_congr hcrit (le_anchors K _) hS' fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [S', S, pushBack, Sum.elim_inl, Sum.elim_inr, anchors_cast, Nat.cast_add,
        Nat.cast_one] <;> ring
  rw [blockTerm_eq_toReal, blockTerm_eq_toReal, h1, placedMoment_sum b w hS fun i j =>
    anchors_separated h i j, placedMoment_sum b w hS' fun i j =>
      (anchors_separated h i j).trans (Nat.le_succ _)]
  have h2 : placedMoment K (fun j => b (.inr j)) w (fun j => S' (.inr j)) =
      ENNReal.ofReal (Real.exp (subsetExponent b w (backSet I₁ I₂))) *
        placedMoment K (fun j => b (.inr j)) w (fun j => S (.inr j)) := by
    have h3 := placedMoment_add_exp (fun j => b (.inr j)) w (S := fun j => S (.inr j))
      (fun j => hS _) 1
    rwa [Nat.cast_one, one_mul, ← subsetExponent_backSet] at h3
  rw [h2]
  change (placedMoment K _ _ (fun i => S (.inl i)) * _).toReal = _ * (placedMoment K _ _
    (fun i => S (.inl i)) * _).toReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- **At a wall, distant groups factor.** -/
theorem blockTerm_factor {K : ℕ} {b : I₁ ⊕ I₂ → V} {w : V}
    (h₁ : subsetExponent (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) univ = 0)
    (h₂ : subsetExponent (fun j => b (.inr j)) w univ = 0) {g : I₁ ⊕ I₂ → ℤ}
    (h : Separated K g) {g₁ : I₁ → ℤ} {g₂ : I₂ → ℤ}
    (hg₁ : ∀ i j, g (.inl i) - g (.inl j) = g₁ i - g₁ j)
    (hg₂ : ∀ i j, g (.inr i) - g (.inr j) = g₂ i - g₂ j) :
    blockTerm K b w g = blockTerm K (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) g₁ *
      blockTerm K (fun j => b (.inr j)) w g₂ := by
  have hS (i) : K ≤ anchors K g i := le_anchors K g i
  rw [blockTerm_eq_toReal, placedMoment_sum b w hS fun i j => anchors_separated h i j,
    ENNReal.toReal_mul, blockTerm_eq_toReal, blockTerm_eq_toReal]
  congr 2
  · refine placedMoment_congr h₁ (fun i => hS _) (le_anchors K _) fun i j => ?_
    have := hg₁ i j
    simp only [anchors_cast]
    linarith
  · refine placedMoment_congr h₂ (fun i => hS _) (le_anchors K _) fun i j => ?_
    have := hg₂ i j
    simp only [anchors_cast]
    linarith

/-! ### Summation by differences -/

/-- A summable series of differences over the integers. -/
theorem tsum_int_sub {a : ℤ → ℝ} {A : ℝ} (hs : Summable fun n => a n - a (n - 1))
    (h₁ : Tendsto (fun n : ℕ => a n) atTop (𝓝 A))
    (h₂ : Tendsto (fun n : ℕ => a (-(n : ℤ) - 1)) atTop (𝓝 0)) :
    ∑' n, (a n - a (n - 1)) = A := by
  have h3 : Tendsto (fun N : ℕ => Icc (-(N : ℤ)) N) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun M N h => Icc_subset_Icc ?_ ?_) fun n =>
      ⟨n.natAbs, mem_Icc.mpr ?_⟩ <;> omega
  have h4 (N : ℕ) : ∑ n ∈ Icc (-(N : ℤ)) N, (a n - a (n - 1)) = a N - a (-(N : ℤ) - 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h5 : Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
          insert ((N : ℤ) + 1) (insert (-(N : ℤ) - 1) (Icc (-(N : ℤ)) N)) := by
        ext n
        simp only [mem_Icc, mem_insert]
        push_cast
        omega
      rw [h5, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega), ih]
      push_cast
      rw [show (N : ℤ) + 1 - 1 = N by ring, show -((N : ℤ) + 1) - 1 = -(N : ℤ) - 1 - 1 by ring]
      ring
  have h6 := hs.hasSum.comp h3
  refine tendsto_nhds_unique h6 ?_
  have h7 := h₁.sub h₂
  rw [sub_zero] at h7
  exact h7.congr fun N => (h4 N).symm

/-- Relative places of two groups: the places inside the groups and the distance of the groups. -/
def groupEquiv (p₁ : I₁) (p₂ : I₂) :
    (Pinned p₁ × Pinned p₂) × ℤ ≃ Pinned (Sum.inl p₁ : I₁ ⊕ I₂) where
  toFun t := ⟨Sum.elim t.1.1.1 fun j => t.1.2.1 j + t.2, t.1.1.2⟩
  invFun g := ((⟨fun i => g.1 (.inl i), g.2⟩, ⟨fun j => g.1 (.inr j) - g.1 (.inr p₂), sub_self _⟩),
    g.1 (.inr p₂))
  left_inv t := by
    obtain ⟨⟨⟨g₁, h₁⟩, g₂, h₂⟩, n⟩ := t
    refine Prod.ext (Prod.ext rfl (Subtype.ext (funext fun j => ?_))) ?_
    · change g₂ j + n - (g₂ p₂ + n) = g₂ j
      rw [h₂]
      ring
    · change g₂ p₂ + n = n
      rw [h₂, zero_add]
  right_inv g := Subtype.ext (funext fun i => by
    rcases i with i | j
    · rfl
    · exact sub_add_cancel _ _)

end HearingTetrahedra.LowContactFormula
