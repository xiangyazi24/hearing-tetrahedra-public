import HearingTetrahedra.BridgeGerm.OrderReversal
import HearingTetrahedra.LowContactFormula.BlockBox
import HearingTetrahedra.LowContactFormula.BlockFactor
import HearingTetrahedra.LowContactFormula.DiameterOrder
import HearingTetrahedra.LowContactFormula.OrderPlaced

/-!
# The four orders of two complementary pairs

Four labels with sum zero fall into the pairs `0, 1` and `2, 3`.  In four of the six
cyclic orders the pairs are not interlaced.  Cut between the pairs, each of these orders
puts the first pair before the second, and the four orders are the four choices of the
sequence inside the two pairs.  The companions of the four orders add up to a product of
two sums over the signed distances inside the pairs.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

/-- A signed distance with a given sign. -/
def signed (s : Bool) (n : ℕ) : ℤ := if s then n else -n

/-- The signed distances with a given sign, at most `K`; the distance zero has the sign plus. -/
def side (s : Bool) (K : ℕ) : Finset ℤ := if s then Icc 0 K else Icc (-K) (-1)

theorem mem_side {s : Bool} {K : ℕ} {x : ℤ} :
    x ∈ side s K ↔ signed s x.natAbs = x ∧ x.natAbs ≤ K ∧ (s = false → x.natAbs ≠ 0) := by
  cases s
  · change x ∈ Icc (-K : ℤ) (-1) ↔ -(x.natAbs : ℤ) = x ∧ x.natAbs ≤ K ∧
      (false = false → x.natAbs ≠ 0)
    rw [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 := h3 rfl
      constructor <;> omega
  · change x ∈ Icc (0 : ℤ) K ↔ (x.natAbs : ℤ) = x ∧ x.natAbs ≤ K ∧ (true = false → x.natAbs ≠ 0)
    rw [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega, fun h => absurd h (by decide)⟩
    · rintro ⟨h1, h2, -⟩
      constructor <;> omega

theorem natAbs_signed (s : Bool) (n : ℕ) : (signed s n).natAbs = n := by
  cases s <;> simp [signed]

/-- The two signs together give all distances. -/
theorem sum_side (K : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ side true K, f x + ∑ x ∈ side false K, f x = ∑ x ∈ Icc (-(K : ℤ)) K, f x := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [side, if_true, Bool.false_eq_true, if_false, mem_union, mem_Icc]
    omega
  · refine disjoint_left.mpr fun x h1 h2 => ?_
    simp only [side, if_true, Bool.false_eq_true, if_false, mem_Icc] at h1 h2
    omega

/-- An order which keeps the pairs together: the cut `k`, the other gap `f` between the pairs,
the gaps `l₁` and `l₂` inside the pairs and the signs of the two distances. -/
structure PairOrder (σ : Equiv.Perm (Fin 3)) (k f l₁ l₂ : Fin 4) (s₁ s₂ : Bool) : Prop where
  cut_ne : k ≠ f
  cases : ∀ l, l = k ∨ l = f ∨ l = l₁ ∨ l = l₂
  first_ne : l₁ ≠ k ∧ l₁ ≠ f ∧ l₁ ≠ l₂
  second_ne : l₂ ≠ k ∧ l₂ ≠ f
  admissible : ∀ c : Fin 4 → ℕ, c k ≠ 0 → c f ≠ 0 →
    (Admissible σ c ↔ (s₁ = false → c l₁ ≠ 0) ∧ (s₂ = false → c l₂ ≠ 0))
  first : ∀ (K : ℕ) (c : Fin 4 → ℕ),
    (place σ k K c 1 : ℤ) - place σ k K c 0 = signed s₁ (c l₁)
  second : ∀ (K : ℕ) (c : Fin 4 → ℕ),
    (place σ k K c 3 : ℤ) - place σ k K c 2 = signed s₂ (c l₂)
  separated : ∀ (K : ℕ) (c : Fin 4 → ℕ), place σ k K c 0 + c f ≤ place σ k K c 2 ∧
    place σ k K c 0 + c f ≤ place σ k K c 3 ∧ place σ k K c 1 + c f ≤ place σ k K c 2 ∧
      place σ k K c 1 + c f ≤ place σ k K c 3

/-- Gap vectors belonging to an order of four labels. -/
theorem admissible_three (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℕ) : Admissible σ c ↔
    (c 1 = 0 → σ 0 < σ 1) ∧ (c 2 = 0 → σ 1 < σ 2) ∧ c 3 ≠ 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 0 1 (by decide) fun l hl hl' => ?_,
      fun h => h1 1 2 (by decide) fun l hl hl' => ?_, ?_⟩
    · have : l = 1 := Fin.ext (by simp at hl hl' ⊢; omega)
      rwa [this]
    · have : l = 2 := Fin.ext (by simp at hl hl' ⊢; omega)
      rwa [this]
    · obtain ⟨l, hl, hl'⟩ := h2 2
      have : l = 3 := Fin.ext (by have := l.2; simp at hl ⊢; omega)
      rwa [this] at hl'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j hij h => ?_, fun j => ⟨3, by simp, h3⟩⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h1 (h 1 (by decide) (by decide))
      | exact h2 (h 2 (by decide) (by decide))
      | exact (h1 (h 1 (by decide) (by decide))).trans (h2 (h 2 (by decide) (by decide)))

private theorem place_eq (σ : Equiv.Perm (Fin 3)) (k : Fin 4) (K : ℕ) (c : Fin 4 → ℕ) (i : Fin 4)
    {T : Finset (Fin 4)} (h : cutSet k (rank σ i) = T) : place σ k K c i = K + ∑ l ∈ T, c l := by
  rw [place, h]

/-- The order `0, 1, 2, 3`. -/
theorem pairOrder_one : PairOrder 1 3 1 0 2 true true where
  cut_ne := by decide
  cases := by decide
  first_ne := by decide
  second_ne := by decide
  admissible c h1 h2 := by
    rw [admissible_three]
    simp [h1, h2]
  first K c := by
    rw [place_eq 1 3 K c 0 (T := ∅) (by decide), place_eq 1 3 K c 1 (T := {0}) (by decide)]
    simp [signed]
  second K c := by
    rw [place_eq 1 3 K c 2 (T := {0, 1}) (by decide),
      place_eq 1 3 K c 3 (T := {0, 1, 2}) (by decide)]
    simp [signed]
  separated K c := by
    rw [place_eq 1 3 K c 0 (T := ∅) (by decide), place_eq 1 3 K c 1 (T := {0}) (by decide),
      place_eq 1 3 K c 2 (T := {0, 1}) (by decide), place_eq 1 3 K c 3 (T := {0, 1, 2}) (by decide)]
    simp
    omega

/-- The order `0, 1, 3, 2`. -/
theorem pairOrder_swap : PairOrder (Equiv.swap 1 2) 3 1 0 2 true false where
  cut_ne := by decide
  cases := by decide
  first_ne := by decide
  second_ne := by decide
  admissible c h1 h2 := by
    rw [admissible_three]
    simp [h1, h2]
  first K c := by
    rw [place_eq _ 3 K c 0 (T := ∅) (by decide), place_eq _ 3 K c 1 (T := {0}) (by decide)]
    simp [signed]
  second K c := by
    rw [place_eq _ 3 K c 2 (T := {0, 1, 2}) (by decide),
      place_eq _ 3 K c 3 (T := {0, 1}) (by decide)]
    simp [signed]
  separated K c := by
    rw [place_eq _ 3 K c 0 (T := ∅) (by decide), place_eq _ 3 K c 1 (T := {0}) (by decide),
      place_eq _ 3 K c 2 (T := {0, 1, 2}) (by decide), place_eq _ 3 K c 3 (T := {0, 1}) (by decide)]
    simp
    omega

/-- The order `0, 3, 2, 1`. -/
theorem pairOrder_reversed_one : PairOrder (reversed 1) 2 0 3 1 false false where
  cut_ne := by decide
  cases := by decide
  first_ne := by decide
  second_ne := by decide
  admissible c h1 h2 := by
    rw [admissible_three]
    have h3 : ¬(reversed (1 : Equiv.Perm (Fin 3))) 0 < (reversed (1 : Equiv.Perm (Fin 3))) 1 := by
      decide
    simp [h1, h3, and_comm]
  first K c := by
    rw [place_eq _ 2 K c 0 (T := {3}) (by decide), place_eq _ 2 K c 1 (T := ∅) (by decide)]
    simp [signed]
  second K c := by
    rw [place_eq _ 2 K c 2 (T := {3, 0, 1}) (by decide),
      place_eq _ 2 K c 3 (T := {3, 0}) (by decide)]
    simp [signed]
  separated K c := by
    rw [place_eq _ 2 K c 0 (T := {3}) (by decide), place_eq _ 2 K c 1 (T := ∅) (by decide),
      place_eq _ 2 K c 2 (T := {3, 0, 1}) (by decide), place_eq _ 2 K c 3 (T := {3, 0}) (by decide)]
    simp
    omega

/-- The order `0, 2, 3, 1`. -/
theorem pairOrder_reversed_swap : PairOrder (reversed (Equiv.swap 1 2)) 2 0 3 1 false true where
  cut_ne := by decide
  cases := by decide
  first_ne := by decide
  second_ne := by decide
  admissible c h1 h2 := by
    rw [admissible_three]
    have h3 : (reversed (Equiv.swap (1 : Fin 3) 2)) 0 < (reversed (Equiv.swap (1 : Fin 3) 2)) 1 :=
        by
      decide
    simp [h1, h3]
  first K c := by
    rw [place_eq _ 2 K c 0 (T := {3}) (by decide), place_eq _ 2 K c 1 (T := ∅) (by decide)]
    simp [signed]
  second K c := by
    rw [place_eq _ 2 K c 2 (T := {3, 0}) (by decide),
      place_eq _ 2 K c 3 (T := {3, 0, 1}) (by decide)]
    simp [signed]
  separated K c := by
    rw [place_eq _ 2 K c 0 (T := {3}) (by decide), place_eq _ 2 K c 1 (T := ∅) (by decide),
      place_eq _ 2 K c 2 (T := {3, 0}) (by decide), place_eq _ 2 K c 3 (T := {3, 0, 1}) (by decide)]
    simp
    omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin 4 → V} {σ : Equiv.Perm (Fin 3)} {k f l₁ l₂ : Fin 4} {s₁ s₂ : Bool}

omit [FiniteDimensional ℝ V] in
/-- The configurations of an order are the pairs of signed distances with fixed signs. -/
theorem PairOrder.sum_configs (P : PairOrder σ k f l₁ l₂ s₁ s₂)
    (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (hB : ∀ l, 0 < B.weight l ↔ l = k ∨ l = f) (m : ℕ) (F : ℤ → ℤ → ℝ) :
    ∑ c ∈ configs B m, F (signed s₁ (c l₁)) (signed s₂ (c l₂)) =
      ∑ x ∈ side s₁ (m ^ 2), ∑ y ∈ side s₂ (m ^ 2), F x y := by
  rw [← sum_product']
  have h0 (l : Fin 4) (hl : ¬(l = k ∨ l = f)) : B.weight l = 0 := by
    by_contra h
    exact hl ((hB l).mp (B.weight_pos h))
  obtain ⟨n1, n2, n3⟩ := P.first_ne
  obtain ⟨n4, n5⟩ := P.second_ne
  have hmem (c : Fin 4 → ℕ) : c ∈ configs B m ↔ c k = m ^ 2 + 1 ∧ c f = m ^ 2 + 1 ∧
      (c l₁ ≤ m ^ 2 ∧ (s₁ = false → c l₁ ≠ 0)) ∧ c l₂ ≤ m ^ 2 ∧ (s₂ = false → c l₂ ≠ 0) := by
    rw [mem_configs]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ((h2 k).resolve_left fun h => ((hB k).mpr (Or.inl rfl)).ne' h.1).2
      have h4 := ((h2 f).resolve_left fun h => ((hB f).mpr (Or.inr rfl)).ne' h.1).2
      have h5 := (P.admissible c (by omega) (by omega)).mp h1
      exact ⟨h3, h4, ⟨((h2 l₁).resolve_right fun h => h.1.ne' (h0 _ (by tauto))).2, h5.1⟩,
        ((h2 l₂).resolve_right fun h => h.1.ne' (h0 _ (by tauto))).2, h5.2⟩
    · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩
      refine ⟨(P.admissible c (by omega) (by omega)).mpr ⟨h4, h6⟩, fun l => ?_⟩
      rcases P.cases l with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨(hB _).mpr (Or.inl rfl), h1⟩
      · exact Or.inr ⟨(hB _).mpr (Or.inr rfl), h2⟩
      · exact Or.inl ⟨h0 _ (by tauto), h3⟩
      · exact Or.inl ⟨h0 _ (by tauto), h5⟩
  refine sum_nbij' (fun c => (signed s₁ (c l₁), signed s₂ (c l₂)))
    (fun x l => if l = k ∨ l = f then m ^ 2 + 1 else if l = l₁ then x.1.natAbs else x.2.natAbs)
    (fun c hc => ?_) (fun x hx => ?_) (fun c hc => ?_) (fun x hx => ?_) fun c hc => rfl
  · obtain ⟨-, -, ⟨h3, h4⟩, h5, h6⟩ := (hmem c).mp hc
    refine mem_product.mpr ⟨mem_side.mpr ?_, mem_side.mpr ?_⟩
    · rw [natAbs_signed]
      exact ⟨rfl, h3, h4⟩
    · rw [natAbs_signed]
      exact ⟨rfl, h5, h6⟩
  · obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨-, h3, h4⟩ := mem_side.mp h1
    obtain ⟨-, h5, h6⟩ := mem_side.mp h2
    rw [hmem]
    simp only [n1, n2, n4, n5, n3.symm, true_or, or_true, or_self, if_true, if_false]
    exact ⟨trivial, trivial, ⟨h3, h4⟩, h5, h6⟩
  · obtain ⟨h1, h2, -⟩ := (hmem c).mp hc
    funext l
    rcases P.cases l with rfl | rfl | rfl | rfl
    · simp [h1]
    · simp [h2]
    · simp [n1, n2, natAbs_signed]
    · simp [n4, n5, n3.symm, natAbs_signed]
  · obtain ⟨h1, h2⟩ := mem_product.mp hx
    simp only [n1, n2, n4, n5, n3.symm, or_self, if_true, if_false]
    exact Prod.ext (mem_side.mp h1).1 (mem_side.mp h2).1

/-- The labels of the two pairs. -/
def pairEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 1] ![2, 3]
  invFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
  left_inv := by decide
  right_inv := by decide

/-- **The placed moment of an order is a product over the pairs.** -/
theorem PairOrder.placedMoment_eq (P : PairOrder σ k f l₁ l₂ s₁ s₂) {K : ℕ} {c : Fin 4 → ℕ}
    (hc : K + 1 ≤ c f) {w : V} (h₁ : subsetExponent ![a 0, a 1] (w + (a 2 + a 3)) univ = 0)
    (h₂ : subsetExponent ![a 2, a 3] w univ = 0) :
    (placedMoment K a w (place σ k K c)).toReal =
      blockTerm K ![a 0, a 1] (w + (a 2 + a 3)) ![0, signed s₁ (c l₁)] *
        blockTerm K ![a 2, a 3] w ![0, signed s₂ (c l₂)] := by
  have hS (i : Fin 4) : K ≤ place σ k K c i := Nat.le_add_right _ _
  obtain ⟨g1, g2, g3, g4⟩ := P.separated K c
  rw [← placedMoment_comp pairEquiv, placedMoment_sum _ _ (fun i => hS _) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [pairEquiv] <;> omega), ENNReal.toReal_mul]
  have hs : ∑ j, a (pairEquiv (.inr j)) = a 2 + a 3 := by simp [Fin.sum_univ_two, pairEquiv]
  have e1 : (fun i => a (pairEquiv (.inl i))) = ![a 0, a 1] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => a (pairEquiv (.inr i))) = ![a 2, a 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hs, e1, e2, blockTerm_eq_toReal, blockTerm_eq_toReal]
  congr 2
  · refine placedMoment_congr h₁ (fun i => hS _) (le_anchors _ _) fun i j => ?_
    have h3 := P.first K c
    rw [anchors_cast, anchors_cast]
    fin_cases i <;> fin_cases j <;> simp [pairEquiv] <;> linarith
  · refine placedMoment_congr h₂ (fun i => hS _) (le_anchors _ _) fun i j => ?_
    have h3 := P.second K c
    rw [anchors_cast, anchors_cast]
    fin_cases i <;> fin_cases j <;> simp [pairEquiv] <;> linarith

/-- **The companion of one order.** -/
theorem PairOrder.orderCompanion_eq (P : PairOrder σ k f l₁ l₂ s₁ s₂) (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (hB : ∀ l, 0 < B.weight l ↔ l = k ∨ l = f) (m : ℕ) {ξ : V}
    (hξ : ⟪cutDirection a σ k f, ξ⟫ = 0)
    (h₁ : subsetExponent ![a 0, a 1] (cutDrift B k + ξ + (a 2 + a 3)) univ = 0)
    (h₂ : subsetExponent ![a 2, a 3] (cutDrift B k + ξ) univ = 0) :
    orderCompanion B k (configs B) m ξ = ∑ x ∈ side s₁ (m ^ 2), ∑ y ∈ side s₂ (m ^ 2),
      blockTerm (m ^ 2) ![a 0, a 1] (cutDrift B k + ξ + (a 2 + a 3)) ![0, x] *
        blockTerm (m ^ 2) ![a 2, a 3] (cutDrift B k + ξ) ![0, y] := by
  have hk : 0 < B.weight k := (hB k).mpr (Or.inl rfl)
  rw [LowContactFormula.orderCompanion_eq ha B hk (configs B) m fun l hl => ?_,
    ← P.sum_configs B hB m fun x y => blockTerm (m ^ 2) ![a 0, a 1] (cutDrift B k + ξ + (a 2 + a
        3)) ![0, x] *
      blockTerm (m ^ 2) ![a 2, a 3] (cutDrift B k + ξ) ![0, y]]
  · refine sum_congr rfl fun c hc => P.placedMoment_eq ?_ h₁ h₂
    exact (((mem_configs.mp hc).2 f).resolve_left fun h =>
      ((hB f).mpr (Or.inr rfl)).ne' h.1).2.ge
  · rcases (hB l).mp hl with rfl | rfl
    · rw [cutDirection, sub_self, inner_zero_left]
    · exact hξ

end HearingTetrahedra.LowContactFormula
