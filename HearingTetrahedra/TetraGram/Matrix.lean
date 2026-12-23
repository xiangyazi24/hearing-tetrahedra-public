import HearingTetrahedra.TetraGram.Areas
import Mathlib.Tactic.FinCases

/-!
# Reconstructing the Gram matrix of the face area vectors

Multiply the unit-normal Gram entry in position `ij` by the two face areas. The resulting
symmetric matrix has zero row sums. Once the diagonal is known, any two incident off-diagonal
entries determine the whole matrix.
-/

noncomputable section

namespace HearingTetrahedra.TetraGram

/-- The algebraic properties of the Gram matrix of four balanced face area vectors. -/
structure FaceGram where
  /-- The four face areas. -/
  area : Face → ℝ
  /-- Inner products of the oriented area vectors. -/
  gram : Face → Face → ℝ
  /-- Each face has positive area. -/
  pos : ∀ i, 0 < area i
  /-- The inner products are symmetric. -/
  symm : ∀ i j, gram i j = gram j i
  /-- The diagonal records squared areas. -/
  diag : ∀ i, gram i i = area i ^ 2
  /-- The four oriented area vectors sum to zero. -/
  balance : ∀ i, ∑ j, gram i j = 0

namespace FaceGram

variable (A B : FaceGram)

/-- Observations with no face labels, recording the area product and weighted Gram entry. -/
def observations : Multiset (ℝ × ℝ) := edges fun i j => (A.area i * A.area j, A.gram i j)

/-- A simultaneous relabelling of the areas and the matrix. -/
def reindex (σ : Equiv.Perm Face) : FaceGram where
  area := A.area ∘ σ
  gram i j := A.gram (σ i) (σ j)
  pos i := A.pos (σ i)
  symm i j := A.symm (σ i) (σ j)
  diag i := A.diag (σ i)
  balance i := (Equiv.sum_comp σ (A.gram (σ i))).trans (A.balance (σ i))

/-- Forgetting the face labels commutes with permuting them. -/
theorem observations_reindex (σ : Equiv.Perm Face) :
    (A.reindex σ).observations = A.observations :=
  edges_reindex (fun i j => (A.area i * A.area j, A.gram i j))
    (fun i j => Prod.ext (mul_comm _ _) (A.symm i j)) σ

/-- The areas and all the Gram entries agree under a single permutation of faces. -/
def Matches : Prop :=
  ∃ σ : Equiv.Perm Face, (∀ i, A.area i = B.area (σ i)) ∧
    ∀ i j, A.gram i j = B.gram (σ i) (σ j)

variable {A B}

/-- A matching in any two labellings descends to the original faces. -/
theorem Matches.unreindex {σ τ : Equiv.Perm Face}
    (h : (A.reindex σ).Matches (B.reindex τ)) : A.Matches B := by
  obtain ⟨ρ, ha, hg⟩ := h
  refine ⟨(σ.symm.trans ρ).trans τ, fun i => ?_, fun i j => ?_⟩
  · simpa only [reindex, Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply]
      using ha (σ.symm i)
  · simpa only [reindex, Equiv.apply_symm_apply, Equiv.trans_apply]
      using hg (σ.symm i) (σ.symm j)

/-- Relabelling just the second matrix also suffices. -/
private theorem matches_right {τ : Equiv.Perm Face} (h : A.Matches (B.reindex τ)) :
    A.Matches B := by
  obtain ⟨ρ, ha, hg⟩ := h
  exact ⟨ρ.trans τ, ha, hg⟩

/-- Swapping coordinates carrying the same area preserves the area function. -/
private theorem swap_area {i j : Face} (ha : A.area = B.area) (hij : A.area i = A.area j) :
    A.area = (B.reindex (Equiv.swap i j)).area := by
  change A.area = B.area ∘ Equiv.swap i j
  rw [← ha]
  funext k
  by_cases hi : k = i
  · subst k
    rw [Function.comp_apply, Equiv.swap_apply_left, hij]
  by_cases hj : k = j
  · subst k
    rw [Function.comp_apply, Equiv.swap_apply_right, hij]
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Expanding the four balance equations in upper-triangular coordinates. -/
private theorem rows (A : FaceGram) :
    A.area 0 ^ 2 + A.gram 0 1 + A.gram 0 2 + A.gram 0 3 = 0 ∧
    A.gram 0 1 + A.area 1 ^ 2 + A.gram 1 2 + A.gram 1 3 = 0 ∧
    A.gram 0 2 + A.gram 1 2 + A.area 2 ^ 2 + A.gram 2 3 = 0 ∧
    A.gram 0 3 + A.gram 1 3 + A.gram 2 3 + A.area 3 ^ 2 = 0 := by
  have h := A.balance
  simp only [Fin.sum_univ_four] at h
  exact ⟨by simpa only [A.diag] using h 0,
    by simpa only [A.diag, A.symm 1 0] using h 1,
    by simpa only [A.diag, A.symm 2 0, A.symm 2 1] using h 2,
    by simpa only [A.diag, A.symm 3 0, A.symm 3 1, A.symm 3 2] using h 3⟩

/-- Summing the four balance equations expresses the square of the total area
as twice the sum of area products minus twice the sum of weighted Gram entries. -/
theorem sum_area_sq (A : FaceGram) :
    (∑ i, A.area i) ^ 2 =
      2 * ((A.observations.map Prod.fst).sum - (A.observations.map Prod.snd).sum) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := A.rows
  simp only [Fin.sum_univ_four, observations, edges, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero]
  linarith only [h₀, h₁, h₂, h₃]

/-- The unordered observations themselves determine the total area. -/
theorem sum_area_eq (ho : A.observations = B.observations) :
    ∑ i, A.area i = ∑ i, B.area i := by
  have hp (C : FaceGram) : 0 < ∑ i, C.area i :=
    Finset.sum_pos (fun i _ => C.pos i) Finset.univ_nonempty
  apply (pow_left_inj₀ (hp A).le (hp B).le (show 2 ≠ 0 by decide)).mp
  rw [A.sum_area_sq, B.sum_area_sq, ho]

/-- The sum of the three Gram entries on a triangle is fixed by the four areas. -/
private theorem triangle_sum (A : FaceGram) :
    2 * (A.gram 0 1 + A.gram 0 2 + A.gram 1 2) =
      A.area 3 ^ 2 - A.area 0 ^ 2 - A.area 1 ^ 2 - A.area 2 ^ 2 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := A.rows
  linarith only [h₀, h₁, h₂, h₃]

/-- Equality of the diagonal and of one triangle determines the three remaining entries. -/
private theorem matches_triangle (ha : A.area = B.area) (h₀₁ : A.gram 0 1 = B.gram 0 1)
    (h₀₂ : A.gram 0 2 = B.gram 0 2) (h₁₂ : A.gram 1 2 = B.gram 1 2) : A.Matches B := by
  obtain ⟨a₀, a₁, a₂, -⟩ := A.rows
  obtain ⟨b₀, b₁, b₂, -⟩ := B.rows
  rw [ha, h₀₁, h₀₂] at a₀
  rw [ha, h₀₁, h₁₂] at a₁
  rw [ha, h₀₂, h₁₂] at a₂
  have h₀₃ := add_left_cancel (a₀.trans b₀.symm)
  have h₁₃ := add_left_cancel (a₁.trans b₁.symm)
  have h₂₃ := add_left_cancel (a₂.trans b₂.symm)
  refine ⟨Equiv.refl _, congrFun ha, fun i j => ?_⟩
  simp only [Equiv.refl_apply]
  fin_cases i <;> fin_cases j <;>
    first | exact h₀₁ | exact h₀₂ | exact h₀₃ | exact h₁₂ | exact h₁₃ | exact h₂₃
          | rw [A.diag, B.diag, ha]
          | (rw [A.symm, B.symm]; assumption)

/-- Two incident entries determine a third using the triangle sum. -/
private theorem matches_corner (ha : A.area = B.area) (h₀₁ : A.gram 0 1 = B.gram 0 1)
    (h₀₂ : A.gram 0 2 = B.gram 0 2) : A.Matches B := by
  have h := A.triangle_sum
  rw [ha, h₀₁, h₀₂] at h
  exact matches_triangle ha h₀₁ h₀₂ (by linarith only [h, B.triangle_sum])

/-- The same determination from the two entries incident to the third face. -/
private theorem matches_column (ha : A.area = B.area) (h₀₂ : A.gram 0 2 = B.gram 0 2)
    (h₁₂ : A.gram 1 2 = B.gram 1 2) : A.Matches B := by
  have h := A.triangle_sum
  rw [ha, h₀₂, h₁₂] at h
  exact matches_triangle ha (by linarith only [h, B.triangle_sum]) h₀₂ h₁₂

/-- The entries attached to a specified product of areas, retaining repetitions. -/
private def block (A : FaceGram) (p : ℝ) : Multiset ℝ :=
  (A.observations.filter (fun t => t.1 = p)).map Prod.snd

/-- Equal observations have equal multisets at each product. -/
private theorem block_eq (ho : A.observations = B.observations) (p : ℝ) :
    A.block p = B.block p := by
  unfold block
  rw [ho]

/-- With four different areas the two smallest products are unique and incident. -/
private theorem matches_distinct (ha : A.area = B.area) (ho : A.observations = B.observations)
    (h₀₁ : A.area 0 < A.area 1) (h₁₂ : A.area 1 < A.area 2)
    (h₂₃ : A.area 2 < A.area 3) : A.Matches B := by
  have h₁ := mul_lt_mul_of_pos_left h₁₂ (A.pos 0)
  have h₂ := mul_lt_mul_of_pos_left h₂₃ (A.pos 0)
  have h₃ := mul_lt_mul_of_pos_right h₀₁ (A.pos 2)
  have h₄ := h₃.trans (mul_lt_mul_of_pos_left h₂₃ (A.pos 1))
  have h₅ := h₄.trans (mul_lt_mul_of_pos_right h₁₂ (A.pos 3))
  apply matches_corner ha
  · have h := block_eq ho (A.area 0 * A.area 1)
    simpa [block, observations, edges, -Multiset.cons_zero, ← ha, h₁.ne',
      (h₁.trans h₂).ne', (h₁.trans h₃).ne', (h₁.trans h₄).ne', (h₁.trans h₅).ne'] using h
  · have h := block_eq ho (A.area 0 * A.area 2)
    simpa [block, observations, edges, -Multiset.cons_zero, ← ha, h₁.ne, h₂.ne', h₃.ne',
      h₄.ne', h₅.ne'] using h

/-- An unordered pair has just two possible orders, including when both entries coincide. -/
private theorem pair_orders {x y u v : ℝ} (h : x ::ₘ y ::ₘ 0 = u ::ₘ v ::ₘ 0) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x ∈ u ::ₘ v ::ₘ (0 : Multiset ℝ) := h ▸ Multiset.mem_cons_self _ _
  rcases (show x = u ∨ x = v by simpa using hx) with hxu | hxv
  · subst u
    exact Or.inl ⟨rfl, (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right x).mp h)⟩
  · subst v
    rw [Multiset.cons_swap u x] at h
    exact Or.inr ⟨rfl, (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right x).mp h)⟩

/-- With just one repeated area, both observations to a third face are known as a pair.
This also covers a collision of the product within the repeated pair with its opposite. -/
private theorem matches_one_pair (ha : A.area = B.area) (ho : A.observations = B.observations)
    (h₀₁ : A.area 0 = A.area 1) (h₀₂ : A.area 0 ≠ A.area 2)
    (h₀₃ : A.area 0 ≠ A.area 3) (h₂₃ : A.area 2 ≠ A.area 3) : A.Matches B := by
  have h₁ : A.area 0 * A.area 0 ≠ A.area 0 * A.area 2 :=
    fun h => h₀₂ (mul_left_cancel₀ (A.pos 0).ne' h)
  have h₂ : A.area 0 * A.area 3 ≠ A.area 0 * A.area 2 :=
    fun h => h₂₃ (mul_left_cancel₀ (A.pos 0).ne' h.symm)
  have h₃ : A.area 2 * A.area 3 ≠ A.area 0 * A.area 2 := by
    rw [mul_comm (A.area 2)]
    exact fun h => h₀₃ (mul_right_cancel₀ (A.pos 2).ne' h.symm)
  have h : A.gram 0 2 ::ₘ A.gram 1 2 ::ₘ 0 = B.gram 0 2 ::ₘ B.gram 1 2 ::ₘ 0 := by
    simpa [block, observations, edges, -Multiset.cons_zero, ← ha, ← h₀₁, h₁, h₂, h₃]
      using block_eq ho (A.area 0 * A.area 2)
  rcases pair_orders h with ⟨h, k⟩ | ⟨h, k⟩
  · exact matches_column ha h k
  · exact matches_right (matches_column (swap_area ha h₀₁) h k)

/-- Equal areas within each opposite pair force the cross block to be a checkerboard. -/
private theorem checkerboard (h₀₁ : A.area 0 = A.area 1) (h₂₃ : A.area 2 = A.area 3) :
    A.gram 0 2 = A.gram 1 3 ∧ A.gram 0 3 = A.gram 1 2 := by
  obtain ⟨a, b, c, d⟩ := A.rows
  rw [h₀₁] at a
  rw [h₂₃] at c
  constructor <;> linarith only [a, b, c, d]

/-- Two distinct equal-area pairs give a unique internal entry and a checkerboard
determined up to swapping the two faces in the first pair. -/
private theorem matches_two_pairs (ha : A.area = B.area) (ho : A.observations = B.observations)
    (h₀₁ : A.area 0 = A.area 1) (h₂₃ : A.area 2 = A.area 3)
    (h₀₂ : A.area 0 ≠ A.area 2) : A.Matches B := by
  have h₁ : A.area 0 * A.area 2 ≠ A.area 0 * A.area 0 :=
    fun h => h₀₂ (mul_left_cancel₀ (A.pos 0).ne' h.symm)
  have h₂ : A.area 2 * A.area 2 ≠ A.area 0 * A.area 0 :=
    fun h => h₀₂ ((mul_self_inj_of_nonneg (A.pos 0).le (A.pos 2).le).mp h.symm)
  have h₃ : A.area 2 * A.area 2 ≠ A.area 0 * A.area 2 :=
    fun h => h₀₂ (mul_right_cancel₀ (A.pos 2).ne' h.symm)
  have hd : A.gram 0 1 = B.gram 0 1 := by
    simpa [block, observations, edges, -Multiset.cons_zero, ← ha, ← h₀₁, ← h₂₃, h₁, h₂]
      using block_eq ho (A.area 0 * A.area 0)
  obtain ⟨hu, hv⟩ := checkerboard (A := B) (by rw [← ha, h₀₁]) (by rw [← ha, h₂₃])
  have hm : (A.area 0 * A.area 2, A.gram 0 2) ∈ B.observations := by
    rw [← ho, observations, edges, Multiset.mem_cons, Multiset.mem_cons]
    exact Or.inr (Or.inl rfl)
  have hc : A.gram 0 2 = B.gram 0 2 ∨ A.gram 0 2 = B.gram 1 2 := by
    simpa [observations, edges, ← ha, ← h₀₁, ← h₂₃, h₁, h₃.symm, ← hu, hv, or_assoc,
      or_left_comm, or_comm] using hm
  rcases hc with h | h
  · exact matches_corner ha hd h
  · exact matches_right (matches_corner (swap_area ha h₀₁) (hd.trans (B.symm 0 1)) h)

/-- The three entries on the triangle formed by the first three faces. -/
private def triangle (A : FaceGram) : Multiset ℝ :=
  A.gram 0 1 ::ₘ A.gram 0 2 ::ₘ A.gram 1 2 ::ₘ 0

/-- After matching the first triangle edge, swapping its endpoints aligns the other two. -/
private theorem matches_first (ha : A.area = B.area) (h₀₁ : A.area 0 = A.area 1)
    (ht : A.triangle = B.triangle) (h : A.gram 0 1 = B.gram 0 1) : A.Matches B := by
  unfold triangle at ht
  rw [h] at ht
  rcases pair_orders ((Multiset.cons_inj_right _).mp ht) with ⟨k, -⟩ | ⟨k, -⟩
  · exact matches_corner ha h k
  · exact matches_right (matches_corner (swap_area ha h₀₁) (h.trans (B.symm 0 1)) k)

/-- Every permutation of the edges of an equal-area triangle lifts to its vertices. -/
private theorem matches_equal_triangle (ha : A.area = B.area)
    (h₀₁ : A.area 0 = A.area 1) (h₀₂ : A.area 0 = A.area 2)
    (ht : A.triangle = B.triangle) : A.Matches B := by
  have hm : A.gram 0 1 ∈ B.triangle := by
    rw [← ht]
    exact Multiset.mem_cons_self _ _
  simp [triangle] at hm
  rcases hm with h | h | h
  · exact matches_first ha h₀₁ ht h
  · refine matches_right (matches_first (swap_area ha (h₀₁.symm.trans h₀₂)) h₀₁ ?_ h)
    rw [ht]
    change B.triangle = B.gram 0 2 ::ₘ B.gram 0 1 ::ₘ B.gram 2 1 ::ₘ 0
    rw [B.symm 2 1]
    exact Multiset.cons_swap _ _ _
  · refine matches_right (matches_first (swap_area ha h₀₂) h₀₁ ?_ (h.trans (B.symm 1 2)))
    rw [ht]
    change B.triangle = B.gram 2 1 ::ₘ B.gram 2 0 ::ₘ B.gram 1 0 ::ₘ 0
    rw [B.symm 2 1, B.symm 2 0, B.symm 1 0]
    unfold triangle
    rw [Multiset.cons_swap (B.gram 0 2) (B.gram 1 2),
      Multiset.cons_swap (B.gram 0 1) (B.gram 1 2),
      Multiset.cons_swap (B.gram 0 1) (B.gram 0 2)]

/-- For four equal areas, opposite entries agree, so all six entries
give two copies of the triangle. -/
private theorem twice_triangle (h₀₁ : A.area 0 = A.area 1)
    (h₀₂ : A.area 0 = A.area 2) (h₀₃ : A.area 0 = A.area 3) :
    A.observations.map Prod.snd = A.triangle + A.triangle := by
  obtain ⟨hu, hv⟩ := checkerboard h₀₁ (h₀₂.symm.trans h₀₃)
  have hw : A.gram 0 1 = A.gram 2 3 := by
    obtain ⟨a, -, c, -⟩ := A.rows
    rw [h₀₂, hv] at a
    linarith only [a, c]
  apply Multiset.ext.mpr
  intro x
  rw [observations, map_edges]
  simp only [edges, triangle, ← hw, ← hu, hv, ← Multiset.singleton_add,
    Multiset.count_add, Multiset.count_zero]
  omega

/-- Three equal faces distinguish their triangle by its common area product,
unless all four areas coincide, in which case opposite entries agree. -/
private theorem matches_three (ha : A.area = B.area) (ho : A.observations = B.observations)
    (h₀₁ : A.area 0 = A.area 1) (h₀₂ : A.area 0 = A.area 2) : A.Matches B := by
  apply matches_equal_triangle ha h₀₁ h₀₂
  by_cases h₀₃ : A.area 0 = A.area 3
  · apply double_cancel
    rw [← twice_triangle h₀₁ h₀₂ h₀₃, ho]
    exact twice_triangle (by rw [← ha, h₀₁]) (by rw [← ha, h₀₂]) (by rw [← ha, h₀₃])
  have h : A.area 0 * A.area 3 ≠ A.area 0 * A.area 0 :=
    fun he => h₀₃ (mul_left_cancel₀ (A.pos 0).ne' he.symm)
  simpa [triangle, block, observations, edges, -Multiset.cons_zero, ← ha, ← h₀₁, ← h₀₂, h]
    using block_eq ho (A.area 0 * A.area 0)

/-- Once the first two areas coincide, distinguish the other faces by their multiplicities. -/
private theorem matches_repeated (ha : A.area = B.area) (ho : A.observations = B.observations)
    (h₀₁ : A.area 0 = A.area 1) : A.Matches B := by
  by_cases h₀₂ : A.area 0 = A.area 2
  · exact matches_three ha ho h₀₁ h₀₂
  by_cases h₀₃ : A.area 0 = A.area 3
  · let σ : Equiv.Perm Face := Equiv.swap 2 3
    apply Matches.unreindex (σ := σ) (τ := σ)
    exact matches_three (congrArg (fun a => a ∘ σ) ha)
      (by rw [observations_reindex, observations_reindex, ho]) h₀₁ h₀₃
  by_cases h₂₃ : A.area 2 = A.area 3
  · exact matches_two_pairs ha ho h₀₁ h₂₃ h₀₂
  exact matches_one_pair ha ho h₀₁ h₀₂ h₀₃ h₂₃

/-- In area order every repetition is witnessed by two consecutive faces. -/
private theorem matches_sorted (ha : A.area = B.area) (ho : A.observations = B.observations)
    (hm : Monotone A.area) : A.Matches B := by
  rcases (hm (show (0 : Face) ≤ 1 by decide)).eq_or_lt with h₀₁ | h₀₁
  · exact matches_repeated ha ho h₀₁
  rcases (hm (show (1 : Face) ≤ 2 by decide)).eq_or_lt with h₁₂ | h₁₂
  · let σ : Equiv.Perm Face := Equiv.swap 0 2
    apply Matches.unreindex (σ := σ) (τ := σ)
    exact matches_repeated (congrArg (fun a => a ∘ σ) ha)
      (by rw [observations_reindex, observations_reindex, ho]) h₁₂.symm
  rcases (hm (show (2 : Face) ≤ 3 by decide)).eq_or_lt with h₂₃ | h₂₃
  · let σ : Equiv.Perm Face := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    apply Matches.unreindex (σ := σ) (τ := σ)
    exact matches_repeated (congrArg (fun a => a ∘ σ) ha)
      (by rw [observations_reindex, observations_reindex, ho]) h₂₃
  exact matches_distinct ha ho h₀₁ h₁₂ h₂₃

/-- The total area and unordered area-product/inner-product observations
determine the areas and the balanced Gram matrix up to a common reindexing. -/
theorem matches_of_observations (hs : ∑ i, A.area i = ∑ i, B.area i)
    (ho : A.observations = B.observations) : A.Matches B := by
  have hp : pairProducts A.area = pairProducts B.area := by
    simpa only [observations, map_edges, pairProducts] using congrArg (Multiset.map Prod.fst) ho
  have ha := sorted_areas_eq (areas_eq_of_pairProducts A.pos B.pos hs hp)
  apply Matches.unreindex (σ := Tuple.sort A.area) (τ := Tuple.sort B.area)
  exact matches_sorted ha (by rw [observations_reindex, observations_reindex, ho])
    (Tuple.monotone_sort A.area)

/-!
## Five observations and a distinguished four-cycle

In the five-pair reconstruction lemma the four positions making up the
cycle are unique. The pairing on those positions need not be unique.
The two row sums on each side of the cycle recover the missing diagonal
without having to orient the cycle.
-/

end FaceGram
end HearingTetrahedra.TetraGram
