import HearingTetrahedra.InsertionGerm.CutOrder
import HearingTetrahedra.InsertionGerm.PairTerm

/-!
# The drift sum of an order as a half-line of pair terms

In an order with a single exceptional gap, the two labels next to the exceptional gap form a pair,
and the other labels are single.  The drift sum is the product of the single records times a
half-line of terms of the pair.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The drift of the pair next to the exceptional gap. -/
def pairDrift (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (l₀ : Fin (n + 1)) : V :=
  B.center - orderPoint a σ (l₀ + 1)

/-- The product of the records of the single labels. -/
def singleProduct (a : Fin (n + 1) → V) (K : ℕ) (p q : Fin (n + 1)) : ℝ :=
  ∏ i ∈ (univ.erase p).erase q, (windowConst K (a i)).toReal

omit [FiniteDimensional ℝ V] in
/-- The drift at the cut is the center seen from the point of the cut. -/
theorem cutDrift_eq_center (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) : cutDrift B k = B.center - orderPoint a σ k := by
  simp only [cutDrift, cutDirection, smul_sub, sum_sub_distrib, ← sum_smul, B.weight_sum, one_smul]
  rfl

omit [FiniteDimensional ℝ V] in
/-- Points without slack have the distance of the radius from the center. -/
theorem norm_center_sub (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    {l : Fin (n + 1)} (hl : B.slack l = 0) : ‖B.center - orderPoint a σ l‖ = B.radius := by
  rw [norm_sub_rev]
  exact (sq_eq_sq₀ (norm_nonneg _) B.radius_nonneg).mp (sub_eq_zero.mp hl).symm

/-- A slice is admissible if its exceptional gap is positive, or if it is zero and the labels of
the pair are in increasing order. -/
theorem admissible_slice_iff {l₀ p q : Fin (n + 1)} (h : IsNeighbour σ l₀ p q) (m g : ℕ) :
    Admissible σ (slice l₀ m g) ↔ g ≠ 0 ∨ p < q := by
  have hq := rank_le σ q
  rw [h.after] at hq
  have hz (l : Fin (n + 1)) : slice l₀ m g l = 0 ↔ l = l₀ ∧ g = 0 := by
    by_cases hl : l = l₀
    · rw [hl, slice_self]
      simp
    · rw [slice_of_ne hl]
      simp [hl]
  have hsecond (j : Fin n) : ∃ l : Fin (n + 1), (j : ℕ) < l ∧ slice l₀ m g l ≠ 0 := by
    refine ⟨Fin.last n, by simp, fun h1 => ?_⟩
    have h2 := congrArg Fin.val ((hz _).mp h1).1
    rw [Fin.val_last] at h2
    omega
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    obtain ⟨h2, h3⟩ := h2
    have hp0 : p ≠ 0 := by
      rintro rfl
      have h4 : q = 0 := le_antisymm h3 (Fin.zero_le _)
      exact h.ne h4.symm
    have hq0 : q ≠ 0 := by
      rintro rfl
      have := h.after
      simp [rank] at this
    obtain ⟨p', rfl⟩ := Fin.exists_succ_eq.mpr hp0
    obtain ⟨q', rfl⟩ := Fin.exists_succ_eq.mpr hq0
    have h4 : (σ.symm p' : ℕ) + 1 = l₀ := h.before
    have h5 : (σ.symm q' : ℕ) + 1 = l₀ + 1 := h.after
    have h6 := h1.1 (σ.symm p') (σ.symm q') (Fin.lt_def.mpr (by omega)) fun l hl hl' =>
      (hz l).mpr ⟨Fin.ext (by omega), h2⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h6
    exact absurd (Fin.succ_le_succ_iff.mp h3) (not_le.mpr h6)
  · intro h1
    refine ⟨fun i j hij h2 => ?_, hsecond⟩
    have h3 (l : Fin (n + 1)) (hl : (i : ℕ) < l) (hl' : (l : ℕ) ≤ j) : l = l₀ ∧ g = 0 :=
      (hz l).mp (h2 l hl hl')
    have hij' := Fin.lt_def.mp hij
    have h4 := h3 i.succ (by simp) (by simpa using hij')
    have h5 := h3 ⟨j, by omega⟩ hij' le_rfl
    have h6 : (i : ℕ) + 1 = l₀ := by simpa using congrArg Fin.val h4.1
    have h7 : (j : ℕ) = l₀ := congrArg Fin.val h5.1
    have hp : p = (σ i).succ := rank_injective σ (by
      rw [h.before, ← h6]
      simp [rank])
    have hq' : q = (σ j).succ := rank_injective σ (by
      rw [h.after, ← h7]
      simp [rank])
    have h8 := h1.resolve_left fun h9 => h9 h4.2
    rw [hp, hq'] at h8
    exact Fin.succ_lt_succ_iff.mp h8

omit [FiniteDimensional ℝ V] in
/-- The exponents of the labels at a drift seen from the cumulative point after the label. -/
theorem stepExponent_eq (O X x : V) : stepExponent x (O - X) = ‖O - (X - x)‖ ^ 2 - ‖O - X‖ ^ 2 := by
  rw [stepExponent, show O - (X - x) = O - X + x by abel, norm_add_sq_real]
  ring

namespace NormalFrame

variable {k l₀ p q : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

omit [FiniteDimensional ℝ V] in
/-- The cumulative points of the full gaps have the same normal coordinate. -/
theorem inner_orderPoint {l : Fin (n + 1)} (hl : l ≠ l₀) :
    ⟪orderPoint a σ l, F.normal⟫ = ⟪orderPoint a σ k, F.normal⟫ := by
  by_cases hk : l = k
  · rw [hk]
  · have hmem : l ∈ fullGaps k l₀ := by simp [fullGaps, hl, hk]
    have h := F.inner_normal (F.gap.symm ⟨l, hmem⟩)
    rw [Equiv.apply_symm_apply, cutDirection, inner_sub_left, sub_eq_zero] at h
    exact h

omit [FiniteDimensional ℝ V] in
/-- The normal coordinate of the exceptional point. -/
theorem inner_orderPoint_gap : ⟪orderPoint a σ l₀, F.normal⟫ =
    ⟪orderPoint a σ k, F.normal⟫ + F.height := by
  rw [height, cutDirection, inner_sub_left]
  ring

omit [FiniteDimensional ℝ V] in
/-- **The two labels of the pair have opposite normal coordinates**, and the single labels are
orthogonal to the normal. -/
theorem inner_label (ha : ∑ i, a i = 0) (h : IsNeighbour σ l₀ p q) :
    ⟪a p, F.normal⟫ = F.height ∧ ⟪a q, F.normal⟫ = -F.height ∧
      ∀ i, i ≠ p → i ≠ q → ⟪a i, F.normal⟫ = 0 := by
  have hq := rank_le σ q
  rw [h.after] at hq
  have hdiff (i : Fin (n + 1)) (l : Fin (n + 1)) (hl : orderPoint a σ l =
      orderPoint a σ (rank σ i) - a i) : ⟪a i, F.normal⟫ =
        ⟪orderPoint a σ (rank σ i), F.normal⟫ - ⟪orderPoint a σ l, F.normal⟫ := by
    rw [hl, inner_sub_left]
    ring
  have hrank (i : Fin (n + 1)) (hi : i ≠ p) : ⟪orderPoint a σ (rank σ i), F.normal⟫ =
      ⟪orderPoint a σ k, F.normal⟫ :=
    F.inner_orderPoint (l := ⟨rank σ i, Nat.lt_succ_iff.mpr (rank_le σ i)⟩) fun h1 =>
      h.rank_ne hi (congrArg Fin.val h1)
  refine ⟨?_, ?_, fun i hip hiq => ?_⟩
  · obtain ⟨l, h1, h2, -⟩ := exists_previous (σ := σ) ha (by omega) p
    rw [hdiff p l h1, F.inner_orderPoint fun h3 => h2 (by rw [h3, h.before]), h.before,
      F.inner_orderPoint_gap]
    ring
  · obtain ⟨l, h1, h2, h3⟩ := exists_previous (σ := σ) ha (by omega) q
    have h4 : orderPoint a σ l = orderPoint a σ l₀ := by
      rw [h1, h.after, orderPoint_eq_sum_rank, orderPoint_eq_sum_rank, ← Finset.sum_erase_add _ _
        (mem_univ q), if_pos h.after.le, add_sub_cancel_right,
        ← Finset.sum_erase_add univ (fun i => if rank σ i ≤ (l₀ : ℕ) then a i else 0) (mem_univ q),
        if_neg (by rw [h.after]; omega), add_zero]
      refine sum_congr rfl fun i hi => ?_
      have h5 := h.rank_ne' (mem_erase.mp hi).1
      refine if_congr ⟨fun h6 => by omega, fun h6 => by omega⟩ rfl rfl
    rw [hdiff q l h1, h4, hrank q h.ne.symm, F.inner_orderPoint_gap]
    ring
  · obtain ⟨l, h1, -, h3⟩ := exists_previous (σ := σ) ha (by omega) i
    rw [hdiff i l h1, hrank i hip, F.inner_orderPoint fun h4 =>
      h.rank_ne' hiq (h3 l₀ (by omega) (congrArg Fin.val h4)), sub_self]

omit [FiniteDimensional ℝ V] in
/-- **The exponents of the pair.** -/
theorem stepExponent_pair (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (hw : ∀ l ≠ l₀, B.slack l = 0)
    (h : IsNeighbour σ l₀ p q) (l : ℝ) :
    stepExponent (a q) (pairDrift B l₀ + l • F.normal) = -(B.slack l₀ + 2 * l * F.height) ∧
      2 * ⟪pairDrift B l₀ + l • F.normal, a p + a q⟫ + ‖a p + a q‖ ^ 2 = 0 := by
  have hq := rank_le σ q
  rw [h.after] at hq
  obtain ⟨hpF, hqF, -⟩ := F.inner_label ha h
  let l₁ : Fin (n + 1) := ⟨l₀ + 1, by omega⟩
  have hl₁ : ‖pairDrift B l₀‖ = B.radius :=
    norm_center_sub B (l := l₁) (hw l₁ fun h1 => by
      have := congrArg Fin.val h1
      simp only [l₁] at this
      omega)
  have hsucc : orderPoint a σ (l₀ + 1) - a q = orderPoint a σ l₀ := by
    have h1 := orderPoint_eq_sum_rank a σ (l₀ + 1)
    have h2 := orderPoint_eq_sum_rank a σ l₀
    rw [← Finset.sum_erase_add _ _ (mem_univ q), if_pos h.after.le] at h1
    rw [← Finset.sum_erase_add _ _ (mem_univ q), if_neg (by rw [h.after]; omega), add_zero] at h2
    rw [h1, h2, add_sub_cancel_right]
    refine sum_congr rfl fun i hi => ?_
    have h5 := h.rank_ne' (mem_erase.mp hi).1
    exact if_congr ⟨fun h6 => by omega, fun h6 => by omega⟩ rfl rfl
  constructor
  · have h1 := stepExponent_eq B.center (orderPoint a σ (l₀ + 1)) (a q)
    rw [hsucc] at h1
    change stepExponent (a q) (pairDrift B l₀) = _ - ‖pairDrift B l₀‖ ^ 2 at h1
    have h2 : B.slack l₀ = B.radius ^ 2 - ‖B.center - orderPoint a σ l₀‖ ^ 2 := by
      rw [norm_sub_rev]
      rfl
    rw [stepExponent] at h1 ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (a q) F.normal, hqF, h2]
    rw [hl₁] at h1
    linarith
  · obtain ⟨l₂, h1, h2, h3⟩ := exists_previous (σ := σ) ha (by omega) p
    have h4 : B.slack l₂ = 0 := hw l₂ fun h5 => h2 (by rw [h5, h.before])
    have h5 : orderPoint a σ (l₀ + 1) - (a p + a q) = orderPoint a σ l₂ := by
      rw [h1, h.before, ← hsucc]
      abel
    have h6 := stepExponent_eq B.center (orderPoint a σ (l₀ + 1)) (a p + a q)
    rw [h5, norm_center_sub B h4] at h6
    change stepExponent _ (pairDrift B l₀) = _ - ‖pairDrift B l₀‖ ^ 2 at h6
    rw [hl₁, sub_self, stepExponent] at h6
    rw [inner_add_left, real_inner_smul_left, inner_add_right F.normal,
      real_inner_comm (a p) F.normal, real_inner_comm (a q) F.normal, hpF, hqF]
    linarith

/-- **The mean record of a slice.** -/
theorem sliceRecord_eq (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (hw : ∀ l ≠ l₀, B.slack l = 0)
    (hk : k ≠ l₀) (h : IsNeighbour σ l₀ p q) (m g : ℕ) (l : ℝ) :
    F.sliceRecord B m g l = pairRecord (m ^ 2) (a p) (a q) (pairDrift B l₀ + l • F.normal) g *
      singleProduct a (m ^ 2) p q := by
  have hq := rank_le σ q
  rw [h.after] at hq
  obtain ⟨-, -, hF⟩ := F.inner_label ha h
  set S := place σ k (m ^ 2) (slice l₀ m g) with hS
  have hSK (i) : m ^ 2 ≤ S i := Nat.le_add_right _ _
  have hsum (i : Fin (n + 1)) (hip : i ≠ p) :
      ∑ j, (if S i < S j then a j else 0) = orderPoint a σ k - orderPoint a σ (rank σ i) := by
    rw [← sum_later ha k i]
    refine sum_congr rfl fun j _ => ?_
    by_cases hqp : i = q ∧ j = p
    · obtain ⟨rfl, rfl⟩ := hqp
      rw [if_neg, if_neg]
      · rw [h.cutRank_after hk]
        omega
      · rw [hS, h.place_after hk]
        omega
    · exact if_congr (h.place_lt_iff hk m g (fun h1 => hip h1.1) hqp) rfl rfl
  have hQ : ∑ j, (if (j ≠ p ∧ j ≠ q) ∧ S q < S j then a j else 0) =
      orderPoint a σ k - orderPoint a σ (l₀ + 1) := by
    rw [← h.after, ← hsum q h.ne.symm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = p
    · rw [if_neg fun h4 => h4.1.1 hj, if_neg]
      rw [hj, hS, h.place_after hk]
      omega
    · by_cases hj' : j = q
      · rw [if_neg fun h4 => h4.1.2 hj', if_neg]
        rw [hj']
        exact lt_irrefl _
      · exact if_congr ⟨fun h4 => h4.2, fun h4 => ⟨⟨hj, hj'⟩, h4⟩⟩ rfl rfl
  have hP : ∑ j, (if (j ≠ p ∧ j ≠ q) ∧ S p < S j then a j else 0) =
      orderPoint a σ k - orderPoint a σ (l₀ + 1) := by
    rw [← h.after, ← sum_later (σ := σ) ha k q]
    refine sum_congr rfl fun j _ => ?_
    have h3 := h.cutRank_after hk
    by_cases hj : j = p
    · rw [if_neg fun h4 => h4.1.1 hj, if_neg]
      rw [hj, h3]
      omega
    · by_cases hj' : j = q
      · rw [if_neg fun h4 => h4.1.2 hj', if_neg]
        rw [hj']
        exact lt_irrefl _
      · have h4 := h.place_lt_iff hk m g (i := p) (j := j) (fun h5 => hj' h5.2)
          fun h5 => hj h5.2
        have h5 := cutRank_ne (n := n) (Nat.lt_succ_iff.mp k.2) (rank_le σ j) (rank_le σ q)
          fun h6 => hj' (rank_injective σ h6)
        refine if_congr ⟨fun h6 => ?_, fun h6 => ⟨⟨hj, hj'⟩, h4.mpr ?_⟩⟩ rfl rfl
        · have := h4.mp h6.2
          omega
        · omega
  have hmain := recordMean_pair a hSK h.ne (fun i j hij h1 h2 => h.place_separated hk m g hij h1 h2)
    (cutDrift B k + l • F.normal) (pairDrift B l₀ + l • F.normal) (fun i hi => ?_)
    (fun i hip hiq => ?_)
  · have h5 : S q = S p + g := h.place_after hk m g
    change recordMean (m ^ 2) a S _ = _
    rw [hmain, h5, recordMean_pair_eq _ _ _ (hSK p)]
    rfl
  · have h1 : ∑ j, (if (j ≠ p ∧ j ≠ q) ∧ S i < S j then a j else 0) =
        orderPoint a σ k - orderPoint a σ (l₀ + 1) := by
      rcases hi with hi | hi
      · rw [hi]
        exact hP
      · rw [hi]
        exact hQ
    rw [h1, cutDrift_eq_center, pairDrift]
    abel
  · obtain ⟨l₂, h1, -, h3⟩ := exists_previous (σ := σ) ha (by omega) i
    have h4 : B.slack l₂ = 0 := hw l₂ fun h5 =>
      h.rank_ne' hiq (h3 l₀ (by omega) (congrArg Fin.val h5))
    let l₃ : Fin (n + 1) := ⟨rank σ i, Nat.lt_succ_iff.mpr (rank_le σ i)⟩
    have h5 : ‖B.center - orderPoint a σ (rank σ i)‖ = B.radius :=
      norm_center_sub B (l := l₃) (hw l₃ fun h5 => h.rank_ne hip (congrArg Fin.val h5))
    have h6 := stepExponent_eq B.center (orderPoint a σ (rank σ i)) (a i)
    rw [← h1, norm_center_sub B h4, h5, sub_self, stepExponent] at h6
    have h7 : cutDrift B k + l • F.normal + ∑ j, (if S i < S j then a j else 0) =
        B.center - orderPoint a σ (rank σ i) + l • F.normal := by
      rw [hsum i hip, cutDrift_eq_center]
      abel
    rw [h7, inner_add_left, real_inner_smul_left, real_inner_comm (a i) F.normal,
      hF i hip hiq]
    linarith

open Classical in
/-- **The drift sum of an order as a half-line of pair terms.** -/
theorem driftSum_pair (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (hw : ∀ l ≠ l₀, B.slack l = 0)
    (hk : k ≠ l₀) (h : IsNeighbour σ l₀ p q) (m : ℕ) {l : ℝ} (hl : B.slack l₀ = 0 → 0 < l) :
    F.driftSum B m l = singleProduct a (m ^ 2) p q *
      ((if p < q then forwardTerm (m ^ 2) (a p) (a q) (pairDrift B l₀ + l • F.normal) 0 else 0) +
        ∑ g ∈ range (m ^ 2),
          forwardTerm (m ^ 2) (a p) (a q) (pairDrift B l₀ + l • F.normal) (g + 1) +
        if B.slack l₀ = 0 then
          (1 - Real.exp (stepExponent (a q) (pairDrift B l₀ + l • F.normal)))⁻¹ *
            forwardTerm (m ^ 2) (a p) (a q) (pairDrift B l₀ + l • F.normal) (m ^ 2 + 1)
        else 0) := by
  obtain ⟨h1, -⟩ := F.stepExponent_pair ha B hw h l
  rw [F.driftSum_eq B m hl, sum_range_succ']
  have h2 (g : ℕ) : Real.exp (-(g * (B.slack l₀ + 2 * l * F.height))) * F.sliceRecord B m g l =
      singleProduct a (m ^ 2) p q *
        forwardTerm (m ^ 2) (a p) (a q) (pairDrift B l₀ + l • F.normal) g := by
    rw [F.sliceRecord_eq ha B hw hk h, forwardTerm, h1]
    ring_nf
  simp only [admissible_slice_iff h, h2]
  simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_or, if_true, not_true_eq_false,
    false_or, mul_add, mul_sum, mul_ite, mul_zero]
  have h3 : B.slack l₀ = 0 → Real.exp (-((m ^ 2 + 1 : ℕ) * (2 * l * F.height))) *
      (1 - Real.exp (-(2 * l * F.height)))⁻¹ * F.sliceRecord B m (m ^ 2 + 1) l =
        singleProduct a (m ^ 2) p q *
          ((1 - Real.exp (stepExponent (a q) (pairDrift B l₀ + l • F.normal)))⁻¹ *
            forwardTerm (m ^ 2) (a p) (a q) (pairDrift B l₀ + l • F.normal) (m ^ 2 + 1)) := by
    intro h0
    have h4 := h2 (m ^ 2 + 1)
    rw [h0, zero_add] at h4
    rw [h1, h0, zero_add]
    linear_combination (1 - Real.exp (-(2 * l * F.height)))⁻¹ * h4
  split_ifs with h4 h5 h5
  · rw [h3 h5]
    ring
  · ring
  · rw [h3 h5]
    ring
  · ring

end NormalFrame

end HearingTetrahedra.InsertionGerm
