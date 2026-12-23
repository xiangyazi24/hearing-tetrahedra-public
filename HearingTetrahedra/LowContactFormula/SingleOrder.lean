import HearingTetrahedra.LowContactFormula.PairOrder
import HearingTetrahedra.LowContactFormula.SingleLimit
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The six orders of a singleton and three labels

Four labels with sum zero are divided into the label `0` and the three others.  Every cyclic order
is cut before the label `0`.  The six orders are the six sequences of the other three labels, and
their configurations are exactly the relative places of the three labels whose neighbouring
distances are at most the window.  The companions of the six orders add up to the product of the
moment of the label `0` and one sum over the relative places of the three labels.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

/-- The places of the three labels, counted from the first of them. -/
def offsets (c : Fin 4 → ℕ) : Fin 3 → ℕ := ![0, c 1, c 1 + c 2]

/-- The singleton has the first place after the window. -/
theorem place_front (σ : Equiv.Perm (Fin 3)) (K : ℕ) (c : Fin 4 → ℕ) : place σ 3 K c 0 = K := by
  have h : cutSet (3 : Fin 4) (rank σ 0) = ∅ := by
    rw [show rank σ 0 = 0 from rfl]
    decide
  rw [place, h, sum_empty, add_zero]

/-- The places of the three other labels follow the first gap by their offsets. -/
theorem place_back (σ : Equiv.Perm (Fin 3)) (K : ℕ) (c : Fin 4 → ℕ) (j : Fin 3) :
    place σ 3 K c (σ j).succ = K + c 0 + offsets c j := by
  have h : rank σ (σ j).succ = (j : ℕ) + 1 := by
    change ((σ.symm (σ j) : Fin 3) : ℕ) + 1 = _
    rw [σ.symm_apply_apply]
  rw [place, h]
  have h1 : cutSet (3 : Fin 4) 1 = {0} := by decide
  have h2 : cutSet (3 : Fin 4) 2 = {0, 1} := by decide
  have h3 : cutSet (3 : Fin 4) 3 = {0, 1, 2} := by decide
  fin_cases j
  · change K + ∑ l ∈ cutSet (3 : Fin 4) 1, c l = K + c 0 + 0
    rw [h1, sum_singleton, add_zero]
  · change K + ∑ l ∈ cutSet (3 : Fin 4) 2, c l = K + c 0 + c 1
    rw [h2, sum_pair (by decide), add_assoc]
  · change K + ∑ l ∈ cutSet (3 : Fin 4) 3, c l = K + c 0 + (c 1 + c 2)
    rw [h3, sum_insert (by decide), sum_pair (by decide), add_assoc]

/-- The relative places of the three labels. -/
def relative (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℕ) : Pinned (0 : Fin 3) :=
  ⟨fun i => (offsets c (σ.symm i) : ℤ) - offsets c (σ.symm 0), sub_self _⟩

/-- The relative places of the three labels are the differences of their offsets. -/
theorem relative_apply (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℕ) (j : Fin 3) :
    (relative σ c).1 (σ j) = (offsets c j : ℤ) - offsets c (σ.symm 0) := by
  change (offsets c (σ.symm (σ j)) : ℤ) - _ = _
  rw [σ.symm_apply_apply]

/-- The offsets of the three labels are increasing. -/
theorem monotone_offsets (c : Fin 4 → ℕ) : Monotone (offsets c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [offsets] at h ⊢

/-- The order is determined by the relative places. -/
theorem sort_relative {σ : Equiv.Perm (Fin 3)} {c : Fin 4 → ℕ} (h : Admissible σ c) :
    σ = Tuple.sort (relative σ c).1 := by
  obtain ⟨h1, h2, -⟩ := (admissible_three σ c).mp h
  refine Tuple.eq_sort_iff.mpr ⟨fun i j hij => ?_, fun i j hij he => ?_⟩
  · change (relative σ c).1 (σ i) ≤ (relative σ c).1 (σ j)
    rw [relative_apply, relative_apply]
    have := monotone_offsets c hij
    omega
  · rw [relative_apply, relative_apply] at he
    have he' : offsets c i = offsets c j := by omega
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · have h3 : 0 = c 1 := he'
      exact h1 h3.symm
    · have h3 : 0 = c 1 + c 2 := he'
      exact (h1 (by omega)).trans (h2 (by omega))
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · have h3 : c 1 = c 1 + c 2 := he'
      exact h2 (by omega)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin 4 → V}

omit [FiniteDimensional ℝ V] in
/-- The configurations of an order with a singleton diameter: the two gaps of the diameter are long,
and the two gaps inside the block are at most `m ^ 2`. -/
theorem mem_single_configs {σ : Equiv.Perm (Fin 3)}
    {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k}
    (hB : ∀ l, 0 < B.weight l ↔ l = 3 ∨ l = 0) {m : ℕ} {c : Fin 4 → ℕ} : c ∈ configs B m ↔
      Admissible σ c ∧ c 0 = m ^ 2 + 1 ∧ c 1 ≤ m ^ 2 ∧ c 2 ≤ m ^ 2 ∧ c 3 = m ^ 2 + 1 := by
  have h0 (l : Fin 4) (hl : ¬(l = 3 ∨ l = 0)) : B.weight l = 0 := by
    by_contra h
    exact hl ((hB l).mp (B.weight_pos h))
  have w0 : 0 < B.weight 0 := (hB 0).mpr (Or.inr rfl)
  have w3 : 0 < B.weight 3 := (hB 3).mpr (Or.inl rfl)
  rw [mem_configs]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ l => ?_⟩
  · exact ((h 0).resolve_left fun h => w0.ne' h.1).2
  · exact ((h 1).resolve_right fun h => h.1.ne' (h0 1 (by decide))).2
  · exact ((h 2).resolve_right fun h => h.1.ne' (h0 2 (by decide))).2
  · exact ((h 3).resolve_left fun h => w3.ne' h.1).2
  · fin_cases l
    · exact Or.inr ⟨w0, h1⟩
    · exact Or.inl ⟨h0 1 (by decide), h2⟩
    · exact Or.inl ⟨h0 2 (by decide), h3⟩
    · exact Or.inr ⟨w3, h4⟩

omit [FiniteDimensional ℝ V] in
/-- **The configurations of the six orders are the relative places in a box.** -/
theorem exists_single_box (B : ∀ σ : Equiv.Perm (Fin 3),
      EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (hB : ∀ σ l, 0 < (B σ).weight l ↔ l = 3 ∨ l = 0) (m : ℕ) :
    ∃ G : Finset (Pinned (0 : Fin 3)), (∀ g : Pinned (0 : Fin 3),
      (∀ i, |g.1 i| ≤ ((m ^ 2 : ℕ) : ℤ)) → g ∈ G) ∧ ∀ F : Pinned (0 : Fin 3) → ℝ,
        ∑ σ, ∑ c ∈ configs (B σ) m, F (relative σ c) = ∑ g ∈ G, F g := by
  classical
  let T : Finset ((_ : Equiv.Perm (Fin 3)) × (Fin 4 → ℕ)) :=
    univ.sigma fun σ => configs (B σ) m
  let f : ((_ : Equiv.Perm (Fin 3)) × (Fin 4 → ℕ)) → Pinned (0 : Fin 3) :=
    fun t => relative t.1 t.2
  have hinj : Set.InjOn f T := by
    rintro ⟨σ, c⟩ hc ⟨τ, d⟩ hd h
    obtain ⟨a1, c0, -, -, c3⟩ := (mem_single_configs (hB σ)).mp (mem_sigma.mp hc).2
    obtain ⟨a2, d0, -, -, d3⟩ := (mem_single_configs (hB τ)).mp (mem_sigma.mp hd).2
    have h' : relative σ c = relative τ d := h
    have h1 : σ = τ := by rw [sort_relative a1, sort_relative a2, h']
    subst h1
    have h2 (j : Fin 3) : (offsets c j : ℤ) - offsets c (σ.symm 0) =
        offsets d j - offsets d (σ.symm 0) := by
      rw [← relative_apply, ← relative_apply, h']
    have e0 : (0 : ℤ) - offsets c (σ.symm 0) = 0 - offsets d (σ.symm 0) := h2 0
    have e1 : (c 1 : ℤ) - offsets c (σ.symm 0) = d 1 - offsets d (σ.symm 0) := h2 1
    have e2 : ((c 1 + c 2 : ℕ) : ℤ) - offsets c (σ.symm 0) =
        ((d 1 + d 2 : ℕ) : ℤ) - offsets d (σ.symm 0) := h2 2
    have hcd : c = d := by
      funext l
      fin_cases l
      · exact c0.trans d0.symm
      · change c 1 = d 1
        omega
      · change c 2 = d 2
        omega
      · exact c3.trans d3.symm
    rw [hcd]
  refine ⟨T.image f, fun g hg => ?_, fun F => ?_⟩
  · set σ := Tuple.sort g.1 with hσ
    obtain ⟨h1, h2⟩ := Tuple.eq_sort_iff.mp hσ
    have m1 : g.1 (σ 0) ≤ g.1 (σ 1) := h1 (by decide)
    have m2 : g.1 (σ 1) ≤ g.1 (σ 2) := h1 (by decide)
    let c : Fin 4 → ℕ := ![m ^ 2 + 1, (g.1 (σ 1) - g.1 (σ 0)).toNat,
      (g.1 (σ 2) - g.1 (σ 1)).toNat, m ^ 2 + 1]
    have c1 : (c 1 : ℤ) = g.1 (σ 1) - g.1 (σ 0) := Int.toNat_of_nonneg (by omega)
    have c2 : (c 2 : ℤ) = g.1 (σ 2) - g.1 (σ 1) := Int.toNat_of_nonneg (by omega)
    have hoff (j : Fin 3) : (offsets c j : ℤ) = g.1 (σ j) - g.1 (σ 0) := by
      fin_cases j
      · exact (sub_self _).symm
      · exact c1
      · change ((c 1 + c 2 : ℕ) : ℤ) = _
        push_cast
        rw [c1, c2]
        exact sub_add_sub_cancel' _ _ _
    -- one of the three values is zero
    obtain ⟨j, hj⟩ := σ.surjective 0
    have hz : g.1 (σ j) = 0 := by rw [hj]; exact g.2
    have b0 := abs_le.mp (hg (σ 0))
    have b1 := abs_le.mp (hg (σ 1))
    have b2 := abs_le.mp (hg (σ 2))
    have hsmall : g.1 (σ 1) - g.1 (σ 0) ≤ ((m ^ 2 : ℕ) : ℤ) ∧
        g.1 (σ 2) - g.1 (σ 1) ≤ ((m ^ 2 : ℕ) : ℤ) := by
      have hj' : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases hj' j with rfl | rfl | rfl <;> constructor <;> omega
    refine mem_image.mpr ⟨⟨σ, c⟩, mem_sigma.mpr ⟨mem_univ _, (mem_single_configs (hB σ)).mpr
      ⟨(admissible_three σ c).mpr ⟨fun h => h2 0 1 (by decide) (by omega),
        fun h => h2 1 2 (by decide) (by omega), Nat.succ_ne_zero _⟩, rfl, (by omega : c 1 ≤ m ^ 2),
          (by omega : c 2 ≤ m ^ 2), rfl⟩⟩, Subtype.ext (funext fun i => ?_)⟩
    change (offsets c (σ.symm i) : ℤ) - offsets c (σ.symm 0) = g.1 i
    rw [hoff, hoff, σ.apply_symm_apply, σ.apply_symm_apply, g.2]
    ring
  · rw [sum_image hinj, sum_sigma]

/-- The label `0` before the three others. -/
def frontEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4 where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := ![.inl 0, .inr 0, .inr 1, .inr 2]
  left_inv := by decide
  right_inv := by decide

/-- **The placed moment of an order splits off the label `0`.** -/
theorem placedMoment_front {σ : Equiv.Perm (Fin 3)} {K : ℕ} {c : Fin 4 → ℕ} (hc : K + 1 ≤ c 0)
    {w : V} (h₁ : 2 * ⟪w + ∑ j : Fin 3, a j.succ, a 0⟫ + ‖a 0‖ ^ 2 = 0)
    (h₂ : subsetExponent (fun j : Fin 3 => a j.succ) w univ = 0) :
    (placedMoment K a w (place σ 3 K c)).toReal =
      singleTerm K (a 0) (w + ∑ j : Fin 3, a j.succ) *
        blockTerm K (fun j : Fin 3 => a j.succ) w (relative σ c).1 := by
  have hS (i : Fin 4) : K ≤ place σ 3 K c i := Nat.le_add_right _ _
  have hback (j : Fin 3) : place σ 3 K c j.succ = K + c 0 + offsets c (σ.symm j) := by
    have := place_back σ K c (σ.symm j)
    rwa [σ.apply_symm_apply] at this
  rw [← placedMoment_comp frontEquiv, placedMoment_sum _ _ (fun i => hS _) (fun i j => by
    change place σ 3 K c 0 + K + 1 ≤ place σ 3 K c j.succ
    rw [place_front, hback]
    omega), ENNReal.toReal_mul]
  have e1 : (fun i : Fin 1 => a (frontEquiv (.inl i))) = fun _ => a 0 := rfl
  have e2 : (fun j : Fin 3 => a (frontEquiv (.inr j))) = fun j => a j.succ := rfl
  rw [e1, e2, singleTerm, blockTerm_eq_toReal, blockTerm_eq_toReal]
  congr 2
  · refine placedMoment_congr ((subsetExponent_single _ _).trans h₁) (fun i => hS _)
      (le_anchors _ _) fun i j => ?_
    rw [Subsingleton.elim i j, sub_self, sub_self]
  · refine placedMoment_congr h₂ (fun i => hS _) (le_anchors _ _) fun i j => ?_
    change (place σ 3 K c i.succ : ℤ) - place σ 3 K c j.succ = _
    rw [anchors_cast, anchors_cast, hback, hback]
    change _ = (offsets c (σ.symm i) : ℤ) - offsets c (σ.symm 0) + _ + _ -
      ((offsets c (σ.symm j) : ℤ) - offsets c (σ.symm 0) + _ + _)
    push_cast
    ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The cumulative points of an order of four labels. -/
theorem orderPoint_values_of (a : Fin 4 → V) (σ : Equiv.Perm (Fin 3)) :
    orderPoint a σ ((0 : Fin 4) : ℕ) = a 0 ∧ orderPoint a σ ((1 : Fin 4) : ℕ) = a 0 + a (σ 0).succ ∧
      orderPoint a σ ((2 : Fin 4) : ℕ) = a 0 + a (σ 0).succ + a (σ 1).succ ∧
        orderPoint a σ ((3 : Fin 4) : ℕ) = a 0 + a (σ 0).succ + a (σ 1).succ + a (σ 2).succ := by
  have h0 : orderPoint a σ 0 = a 0 := by simp [orderPoint]
  have h1 := orderPoint_succ a σ (k := 0) (by decide)
  have h2 := orderPoint_succ a σ (k := 1) (by decide)
  have h3 := orderPoint_succ a σ (k := 2) (by decide)
  rw [h0] at h1
  rw [h1] at h2
  rw [h2] at h3
  exact ⟨h0, h1, h2, h3⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The displacement direction of the first gap is the singleton step. -/
theorem cutDirection_front (ha : ∑ i, a i = 0) (σ : Equiv.Perm (Fin 3)) :
    cutDirection a σ (3 : Fin 4) 0 = a 0 := by
  obtain ⟨p0, -, -, p3⟩ := orderPoint_values_of a σ
  have h : a 0 + a (σ 0).succ + a (σ 1).succ + a (σ 2).succ = 0 := by
    have h1 := Equiv.sum_comp σ fun j : Fin 3 => a j.succ
    rw [Fin.sum_univ_three] at h1
    rw [← ha, Fin.sum_univ_succ, ← h1]
    abel
  rw [cutDirection, p0, p3, h, sub_zero]

/-- **The companions of the six orders.** -/
theorem sum_single_companions (ha : ∑ i, a i = 0) (B : ∀ σ : Equiv.Perm (Fin 3),
      EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (hB : ∀ σ l, 0 < (B σ).weight l ↔ l = 3 ∨ l = 0)
    (hd : ∀ σ, cutDrift (B σ) 3 = (1 / 2 : ℝ) • a 0) (m : ℕ) :
    ∃ G : Finset (Pinned (0 : Fin 3)), (∀ g : Pinned (0 : Fin 3),
      (∀ i, |g.1 i| ≤ ((m ^ 2 : ℕ) : ℤ)) → g ∈ G) ∧ ∀ ξ : V, ⟪ξ, a 0⟫ = 0 →
        ∑ σ, orderCompanion (B σ) 3 (configs (B σ)) m ξ =
          singleTerm (m ^ 2) (a 0) (-((1 / 2 : ℝ) • a 0) + ξ) *
            ∑ g ∈ G, blockTerm (m ^ 2) (fun j : Fin 3 => a j.succ) ((1 / 2 : ℝ) • a 0 + ξ) g.1 := by
  obtain ⟨G, hG, hsum⟩ := exists_single_box B hB m
  refine ⟨G, hG, fun ξ hξ => ?_⟩
  have hs : ∑ j : Fin 3, a j.succ = -a 0 := by
    rw [Fin.sum_univ_succ] at ha
    exact eq_neg_of_add_eq_zero_right ha
  have hw : (1 / 2 : ℝ) • a 0 + ξ + ∑ j : Fin 3, a j.succ = -((1 / 2 : ℝ) • a 0) + ξ := by
    rw [hs]
    module
  have h₁ : 2 * ⟪(1 / 2 : ℝ) • a 0 + ξ + ∑ j : Fin 3, a j.succ, a 0⟫ + ‖a 0‖ ^ 2 = 0 := by
    rw [hw, inner_add_left, inner_neg_left, real_inner_smul_left, hξ, real_inner_self_eq_norm_sq]
    ring
  have h₂ : subsetExponent (fun j : Fin 3 => a j.succ) ((1 / 2 : ℝ) • a 0 + ξ) univ = 0 := by
    change 2 * ⟪(1 / 2 : ℝ) • a 0 + ξ, ∑ j : Fin 3, a j.succ⟫ + ‖∑ j : Fin 3, a j.succ‖ ^ 2 = 0
    rw [hs, norm_neg, inner_neg_right, inner_add_left, real_inner_smul_left, hξ,
      real_inner_self_eq_norm_sq]
    ring
  rw [← hsum fun g => blockTerm (m ^ 2) (fun j : Fin 3 => a j.succ) ((1 / 2 : ℝ) • a 0 + ξ) g.1,
    mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [LowContactFormula.orderCompanion_eq ha (B σ) ((hB σ 3).mpr (Or.inl rfl)) (configs (B σ)) m
    fun l hl => ?_, mul_sum]
  · refine sum_congr rfl fun c hc => ?_
    rw [hd, ← hw]
    exact placedMoment_front ((mem_single_configs (hB σ)).mp hc).2.1.ge h₁ h₂
  · rcases (hB σ l).mp hl with rfl | rfl
    · rw [cutDirection, sub_self, inner_zero_left]
    · rw [cutDirection_front ha, real_inner_comm, hξ]

end HearingTetrahedra.LowContactFormula
