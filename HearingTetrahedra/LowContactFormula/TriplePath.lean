import HearingTetrahedra.LowContactFormula.LongConfigs
import HearingTetrahedra.LowContactFormula.PairPath
import HearingTetrahedra.LowContactFormula.SingleLimit

/-!
# Orders with one merged pair and two single steps

In the four orders which keep the pair of the labels `0, 1` together, the third contact lies between
the labels `2` and `3`.  If the three gaps at the contacts are long, the moment is a product of the
block of the pair and of two blocks with one label, for a cut on either side of the pair.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm TetraGram

/-- Relative places of an order: the distance inside the pair, the pair before or after the two
single labels, and the sequence of the single labels. -/
structure TriplePlaces (S : Fin 4 → ℕ) (K : ℕ) (x : ℤ) (late s : Bool) : Prop where
  distance : (S 1 : ℤ) - S 0 = x
  early : late = false → S 0 + K + 1 ≤ S 2 ∧ S 0 + K + 1 ≤ S 3 ∧ S 1 + K + 1 ≤ S 2 ∧
    S 1 + K + 1 ≤ S 3
  after : late = true → S 2 + K + 1 ≤ S 0 ∧ S 2 + K + 1 ≤ S 1 ∧ S 3 + K + 1 ≤ S 0 ∧
    S 3 + K + 1 ≤ S 1
  forward : s = true → S 2 + K + 1 ≤ S 3
  backward : s = false → S 3 + K + 1 ≤ S 2

/-- The places of an order with long gaps, for the two cuts next to the pair. -/
structure TripleOrder (σ : Equiv.Perm (Fin 3)) (k f l₁ l₂ : Fin 4) (s₁ s₂ : Bool) : Prop where
  order : PairOrder σ k f l₁ l₂ s₁ s₂
  before : ∀ (K : ℕ) (c : Fin 4 → ℕ), K + 1 ≤ c k → K + 1 ≤ c f → K + 1 ≤ c l₂ →
    TriplePlaces (place σ k K c) K (signed s₁ (c l₁)) false s₂
  between : ∀ (K : ℕ) (c : Fin 4 → ℕ), K + 1 ≤ c k → K + 1 ≤ c f → K + 1 ≤ c l₂ →
    TriplePlaces (place σ f K c) K (signed s₁ (c l₁)) true s₂

/-- The place of a label is the window plus the sum of the gaps before it. -/
private theorem place_eq (σ : Equiv.Perm (Fin 3)) (k : Fin 4) (K : ℕ) (c : Fin 4 → ℕ) (i : Fin 4)
    {T : Finset (Fin 4)} (h : cutSet k (rank σ i) = T) : place σ k K c i = K + ∑ l ∈ T, c l := by
  rw [place, h]

/-- The places for the cut before the pair. -/
private theorem PairOrder.before {σ : Equiv.Perm (Fin 3)} {k f l₁ l₂ : Fin 4} {s₁ s₂ : Bool}
    (P : PairOrder σ k f l₁ l₂ s₁ s₂) (K : ℕ) (c : Fin 4 → ℕ) (hf : K + 1 ≤ c f)
    (h₂ : K + 1 ≤ c l₂) : TriplePlaces (place σ k K c) K (signed s₁ (c l₁)) false s₂ := by
  obtain ⟨g1, g2, g3, g4⟩ := P.separated K c
  have h := P.second K c
  refine ⟨P.first K c, fun _ => ⟨by omega, by omega, by omega, by omega⟩,
    fun h => absurd h (by decide), fun hs => ?_, fun hs => ?_⟩
  · subst hs
    simp only [signed, if_true] at h
    omega
  · subst hs
    simp only [signed, Bool.false_eq_true, if_false] at h
    omega

/-- The order `0, 1, 2, 3`. -/
theorem tripleOrder_one : TripleOrder 1 3 1 0 2 true true where
  order := pairOrder_one
  before K c _ hf h₂ := pairOrder_one.before K c hf h₂
  between K c hk _ h₂ := by
    have e0 := place_eq 1 1 K c 0 (T := {2, 3}) (by decide)
    have e1 := place_eq 1 1 K c 1 (T := {2, 3, 0}) (by decide)
    have e2 := place_eq 1 1 K c 2 (T := ∅) (by decide)
    have e3 := place_eq 1 1 K c 3 (T := {2}) (by decide)
    simp at e0 e1 e2 e3
    refine ⟨?_, fun h => absurd h (by decide), fun _ => ?_, fun _ => ?_, fun h => absurd h (by
        decide)⟩
    · simp only [signed, if_true]
      omega
    · omega
    · omega

/-- The order `0, 1, 3, 2`. -/
theorem tripleOrder_swap : TripleOrder (Equiv.swap 1 2) 3 1 0 2 true false where
  order := pairOrder_swap
  before K c _ hf h₂ := pairOrder_swap.before K c hf h₂
  between K c hk _ h₂ := by
    have e0 := place_eq (Equiv.swap 1 2) 1 K c 0 (T := {2, 3}) (by decide)
    have e1 := place_eq (Equiv.swap 1 2) 1 K c 1 (T := {2, 3, 0}) (by decide)
    have e2 := place_eq (Equiv.swap 1 2) 1 K c 2 (T := {2}) (by decide)
    have e3 := place_eq (Equiv.swap 1 2) 1 K c 3 (T := ∅) (by decide)
    simp at e0 e1 e2 e3
    refine ⟨?_, fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), fun _ =>
        ?_⟩
    · simp only [signed, if_true]
      omega
    · omega
    · omega

/-- The order `0, 3, 2, 1`. -/
theorem tripleOrder_reversed_one : TripleOrder (reversed 1) 2 0 3 1 false false where
  order := pairOrder_reversed_one
  before K c _ hf h₂ := pairOrder_reversed_one.before K c hf h₂
  between K c hk _ h₂ := by
    have e0 := place_eq (reversed 1) 0 K c 0 (T := {1, 2, 3}) (by decide)
    have e1 := place_eq (reversed 1) 0 K c 1 (T := {1, 2}) (by decide)
    have e2 := place_eq (reversed 1) 0 K c 2 (T := {1}) (by decide)
    have e3 := place_eq (reversed 1) 0 K c 3 (T := ∅) (by decide)
    simp at e0 e1 e2 e3
    refine ⟨?_, fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), fun _ =>
        ?_⟩
    · simp only [signed, Bool.false_eq_true, if_false]
      omega
    · omega
    · omega

/-- The order `0, 2, 3, 1`. -/
theorem tripleOrder_reversed_swap :
    TripleOrder (reversed (Equiv.swap 1 2)) 2 0 3 1 false true where
  order := pairOrder_reversed_swap
  before K c _ hf h₂ := pairOrder_reversed_swap.before K c hf h₂
  between K c hk _ h₂ := by
    have e0 := place_eq (reversed (Equiv.swap 1 2)) 0 K c 0 (T := {1, 2, 3}) (by decide)
    have e1 := place_eq (reversed (Equiv.swap 1 2)) 0 K c 1 (T := {1, 2}) (by decide)
    have e2 := place_eq (reversed (Equiv.swap 1 2)) 0 K c 2 (T := ∅) (by decide)
    have e3 := place_eq (reversed (Equiv.swap 1 2)) 0 K c 3 (T := {1}) (by decide)
    simp at e0 e1 e2 e3
    refine ⟨?_, fun h => absurd h (by decide), fun _ => ?_, fun _ => ?_, fun h => absurd h (by
        decide)⟩
    · simp only [signed, Bool.false_eq_true, if_false]
      omega
    · omega
    · omega

/-! ### The placed moment -/

section Moment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Fin 4 → V}

/-- The labels with the pair last. -/
private def lateEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![2, 3] ![0, 1]
  invFun := ![.inr 0, .inr 1, .inl 0, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- **The placed moment with three long gaps.**  Here `W` is the drift of the last block, `w₁` the
drift of the pair and `w₂` the drift of the single labels. -/
theorem TriplePlaces.placedMoment_eq {S : Fin 4 → ℕ} {K : ℕ} {x : ℤ} {late s : Bool}
    (P : TriplePlaces S K x late s) (hS : ∀ i, K ≤ S i) {W w₁ w₂ : V}
    (h₁ : late = false → w₂ = W ∧ w₁ = W + (a 2 + a 3))
    (h₂ : late = true → w₁ = W ∧ w₂ = W + (a 0 + a 1))
    (c₁ : subsetExponent ![a 0, a 1] w₁ univ = 0)
    (c₂ : s = true → 2 * ⟪w₂ + a 3, a 2⟫ + ‖a 2‖ ^ 2 = 0 ∧ 2 * ⟪w₂, a 3⟫ + ‖a 3‖ ^ 2 = 0)
    (c₃ : s = false → 2 * ⟪w₂, a 2⟫ + ‖a 2‖ ^ 2 = 0 ∧ 2 * ⟪w₂ + a 2, a 3⟫ + ‖a 3‖ ^ 2 = 0) :
    (placedMoment K a W S).toReal =
      outerTerm K (a 2) (a 3) w₂ s * blockTerm K ![a 0, a 1] w₁ ![0, x] := by
  have key (T : Fin 2 → ℕ) (h0 : T 0 = S 0) (h1 : T 1 = S 1) :
      (placedMoment K ![a 0, a 1] w₁ T).toReal = blockTerm K ![a 0, a 1] w₁ ![0, x] := by
    rw [blockTerm_eq_toReal]
    congr 1
    refine placedMoment_congr c₁ (fun i => ?_) (le_anchors _ _) fun i j => ?_
    · fin_cases i
      · exact h0 ▸ hS 0
      · exact h1 ▸ hS 1
    · have h3 := P.distance
      rw [anchors_cast, anchors_cast]
      fin_cases i <;> fin_cases j <;> simp [h0, h1] <;> linarith
  have key₂ (T : Fin 2 → ℕ) (h0 : T 0 = S 2) (h1 : T 1 = S 3) :
      (placedMoment K ![a 2, a 3] w₂ T).toReal = outerTerm K (a 2) (a 3) w₂ s := by
    refine placedMoment_outer (fun i => ?_) (fun hs => ⟨?_, c₂ hs⟩) fun hs => ⟨?_, c₃ hs⟩
    · fin_cases i
      · exact h0 ▸ hS 2
      · exact h1 ▸ hS 3
    · rw [h0, h1]
      exact P.forward hs
    · rw [h0, h1]
      exact P.backward hs
  cases late
  · obtain ⟨e1, e2⟩ := h₁ rfl
    obtain ⟨g1, g2, g3, g4⟩ := P.early rfl
    rw [← placedMoment_comp pairEquiv, placedMoment_sum _ _ (fun i => hS _) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [pairEquiv] <;> omega), ENNReal.toReal_mul]
    have hs : W + ∑ j, a (pairEquiv (.inr j)) = w₁ := by
      rw [e2, Fin.sum_univ_two]
      rfl
    have t1 : (fun i => a (pairEquiv (.inl i))) = ![a 0, a 1] := by
      funext i
      fin_cases i <;> rfl
    have t2 : (fun i => a (pairEquiv (.inr i))) = ![a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hs, t1, t2, ← e1, key _ rfl rfl, key₂ _ rfl rfl, mul_comm]
  · obtain ⟨e1, e2⟩ := h₂ rfl
    obtain ⟨g1, g2, g3, g4⟩ := P.after rfl
    rw [← placedMoment_comp lateEquiv, placedMoment_sum _ _ (fun i => hS _) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [lateEquiv] <;> omega), ENNReal.toReal_mul]
    have hs : W + ∑ j, a (lateEquiv (.inr j)) = w₂ := by
      rw [e2, Fin.sum_univ_two]
      rfl
    have t1 : (fun i => a (lateEquiv (.inl i))) = ![a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    have t2 : (fun i => a (lateEquiv (.inr i))) = ![a 0, a 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hs, t1, t2, ← e1, key _ rfl rfl, key₂ _ rfl rfl]

end Moment

/-! ### Directions -/

/-- The geometry of an order: the sums from the cut before the pair to the other gaps. -/
structure TriplePath (a : Fin 4 → Point) (σ : Equiv.Perm (Fin 3)) (l₁ l₂ : Fin 4)
    (s₁ s₂ : Bool) : Prop where
  order : TripleOrder σ (pairCut σ) (pairGap σ) l₁ l₂ s₁ s₂
  direction : cutDirection a σ (pairCut σ) (pairGap σ) = a 0 + a 1
  inside : cutDirection a σ (pairCut σ) l₁ = if s₁ then a 0 else a 1
  outside : cutDirection a σ (pairCut σ) l₂ = -(if s₂ then a 3 else a 2)

variable {a : Fin 4 → Point}

/-- The geometry of the order `0, 1, 2, 3`. -/
theorem triplePath_one (ha : a 0 + a 1 + a 2 + a 3 = 0) : TriplePath a 1 0 2 true true := by
  have h1 : pairCut 1 = 3 := by decide
  have h2 : pairGap 1 = 1 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a 1
  have e0 : ((1 : Equiv.Perm (Fin 3)) 0).succ = (1 : Fin 4) := by decide
  have e1 : ((1 : Equiv.Perm (Fin 3)) 1).succ = (2 : Fin 4) := by decide
  have e2 : ((1 : Equiv.Perm (Fin 3)) 2).succ = (3 : Fin 4) := by decide
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha] at p3
  refine ⟨by rw [h1, h2]; exact tripleOrder_one, (path_one ha).direction, ?_, ?_⟩
  · rw [h1, cutDirection, p0, p3, sub_zero, if_pos rfl]
  · rw [h1, cutDirection, p2, p3, sub_zero, if_pos rfl, eq_neg_of_add_eq_zero_left ha]

/-- The geometry of the order `0, 1, 3, 2`. -/
theorem triplePath_swap (ha : a 0 + a 1 + a 2 + a 3 = 0) :
    TriplePath a (Equiv.swap 1 2) 0 2 true false := by
  have h1 : pairCut (Equiv.swap 1 2) = 3 := by decide
  have h2 : pairGap (Equiv.swap 1 2) = 1 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a (Equiv.swap 1 2)
  have e0 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0).succ = (1 : Fin 4) := by decide
  have e1 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1).succ = (3 : Fin 4) := by decide
  have e2 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2).succ = (2 : Fin 4) := by decide
  have ha' : a 0 + a 1 + a 3 + a 2 = 0 := by rw [← ha]; abel
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha'] at p3
  refine ⟨by rw [h1, h2]; exact tripleOrder_swap, (path_swap ha).direction, ?_, ?_⟩
  · rw [h1, cutDirection, p0, p3, sub_zero, if_pos rfl]
  · rw [h1, cutDirection, p2, p3, sub_zero, if_neg Bool.false_ne_true,
      eq_neg_of_add_eq_zero_left ha']

/-- The geometry of the order `0, 3, 2, 1`. -/
theorem triplePath_reversed_one (ha : a 0 + a 1 + a 2 + a 3 = 0) :
    TriplePath a (reversed 1) 3 1 false false := by
  have h1 : pairCut (reversed 1) = 2 := by decide
  have h2 : pairGap (reversed 1) = 0 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a (reversed 1)
  have e0 : ((reversed 1 : Equiv.Perm (Fin 3)) 0).succ = (3 : Fin 4) := by decide
  have e1 : ((reversed 1 : Equiv.Perm (Fin 3)) 1).succ = (2 : Fin 4) := by decide
  have e2 : ((reversed 1 : Equiv.Perm (Fin 3)) 2).succ = (1 : Fin 4) := by decide
  have ha' : a 0 + a 3 + a 2 + a 1 = 0 := by rw [← ha]; abel
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha'] at p3
  refine ⟨by rw [h1, h2]; exact tripleOrder_reversed_one, (path_reversed_one ha).direction, ?_, ?_⟩
  · rw [h1, cutDirection, p3, p2, if_neg Bool.false_ne_true, zero_sub,
      eq_neg_of_add_eq_zero_left ha', neg_neg]
  · rw [h1, cutDirection, p1, p2, if_neg Bool.false_ne_true, sub_add_cancel_left]

/-- The geometry of the order `0, 2, 3, 1`. -/
theorem triplePath_reversed_swap (ha : a 0 + a 1 + a 2 + a 3 = 0) :
    TriplePath a (reversed (Equiv.swap 1 2)) 3 1 false true := by
  have h1 : pairCut (reversed (Equiv.swap 1 2)) = 2 := by decide
  have h2 : pairGap (reversed (Equiv.swap 1 2)) = 0 := by decide
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a (reversed (Equiv.swap 1 2))
  have e0 : ((reversed (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0).succ = (2 : Fin 4) := by decide
  have e1 : ((reversed (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 1).succ = (3 : Fin 4) := by decide
  have e2 : ((reversed (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 2).succ = (1 : Fin 4) := by decide
  have ha' : a 0 + a 2 + a 3 + a 1 = 0 := by rw [← ha]; abel
  rw [e0] at p1
  rw [e0, e1] at p2
  rw [e0, e1, e2, ha'] at p3
  refine ⟨by rw [h1, h2]; exact tripleOrder_reversed_swap, (path_reversed_swap ha).direction,
    ?_, ?_⟩
  · rw [h1, cutDirection, p3, p2, if_neg Bool.false_ne_true, zero_sub,
      eq_neg_of_add_eq_zero_left ha', neg_neg]
  · rw [h1, cutDirection, p1, p2, if_pos rfl, sub_add_cancel_left]

/-- **Configurations with three long gaps** are the distances inside the pair with a fixed sign. -/
theorem PairOrder.sum_longConfigs {σ : Equiv.Perm (Fin 3)} {k f l₁ l₂ : Fin 4} {s₁ s₂ : Bool}
    (P : PairOrder σ k f l₁ l₂ s₁ s₂) (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    {g : Fin 4} (hB : ∀ l, (0 < B.weight l ∨ l = g) ↔ l ≠ l₁) (m : ℕ)
    (Q : (Fin 4 → ℕ) → ℝ) (F : ℤ → ℝ) (hQ : ∀ c : Fin 4 → ℕ, c k = m ^ 2 + 1 → c f = m ^ 2 + 1 →
      c l₂ = m ^ 2 + 1 → Q c = F (signed s₁ (c l₁))) :
    ∑ c ∈ longConfigs B g m, Q c = ∑ x ∈ side s₁ (m ^ 2), F x := by
  obtain ⟨n1, n2, n3⟩ := P.first_ne
  have hmem (c : Fin 4 → ℕ) : c ∈ longConfigs B g m ↔ (∀ l, l ≠ l₁ → c l = m ^ 2 + 1) ∧
      c l₁ ≤ m ^ 2 ∧ (s₁ = false → c l₁ ≠ 0) := by
    rw [mem_longConfigs]
    have hl (l) : (B.weight l = 0 ∧ l ≠ g) ↔ l = l₁ := by
      rw [← not_iff_not, ← ne_eq l l₁, ← hB l]
      constructor
      · intro h
        by_cases h1 : B.weight l = 0
        · exact Or.inr (not_not.mp fun h2 => h ⟨h1, h2⟩)
        · exact Or.inl (B.weight_pos h1)
      · rintro (h | h) h'
        · exact h.ne' h'.1
        · exact h'.2 h
    constructor
    · rintro ⟨h1, h2⟩
      have h3 (l) (h : l ≠ l₁) : c l = m ^ 2 + 1 :=
        ((h2 l).resolve_left fun h' => h ((hl l).mp h'.1)).2
      refine ⟨h3, ((h2 l₁).resolve_right fun h' => (hB l₁).mp h'.1 rfl).2, ?_⟩
      exact ((P.admissible c (by rw [h3 k n1.symm]; omega)
        (by rw [h3 f n2.symm]; omega)).mp h1).1
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(P.admissible c (by rw [h1 k n1.symm]; omega) (by rw [h1 f n2.symm]; omega)).mpr
        ⟨h3, fun _ => by rw [h1 l₂ n3.symm]; omega⟩, fun l => ?_⟩
      by_cases h : l = l₁
      · exact Or.inl ⟨(hl l).mpr h, h ▸ h2⟩
      · exact Or.inr ⟨(hB l).mpr h, h1 l h⟩
  refine sum_nbij' (fun c => signed s₁ (c l₁))
    (fun x l => if l = l₁ then x.natAbs else m ^ 2 + 1)
    (fun c hc => ?_) (fun x hx => ?_) (fun c hc => ?_) (fun x hx => ?_) fun c hc => ?_
  · obtain ⟨-, h3, h4⟩ := (hmem c).mp hc
    refine mem_side.mpr ?_
    rw [natAbs_signed]
    exact ⟨rfl, h3, h4⟩
  · obtain ⟨-, h3, h4⟩ := mem_side.mp hx
    rw [hmem, if_pos rfl]
    exact ⟨fun l hl => if_neg hl, h3, h4⟩
  · obtain ⟨h1, -⟩ := (hmem c).mp hc
    funext l
    by_cases h : l = l₁
    · subst h
      simp [natAbs_signed]
    · simp only [if_neg h, h1 l h]
  · beta_reduce
    rw [if_pos rfl]
    exact (mem_side.mp hx).1
  · obtain ⟨h1, -⟩ := (hmem c).mp hc
    exact hQ c (h1 k n1.symm) (h1 f n2.symm) (h1 l₂ n3.symm)

end HearingTetrahedra.LowContactFormula
