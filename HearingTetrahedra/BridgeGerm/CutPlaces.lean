import HearingTetrahedra.BridgeGerm.ConfigExpansion
import HearingTetrahedra.BridgeGerm.CyclicMoment
import HearingTetrahedra.BridgeGerm.ScheduleExponent

/-!
# Places on the circle cut at a long gap

An order of the anchors on the circle and the gaps between consecutive anchors determine the anchors up to
a turn.  Cutting the circle inside a long gap puts all anchors on a line, with their windows.  The
places on the line depend linearly on the other gaps, and truncating the gaps keeps all short
distances.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {n : ℕ}

/-- The position of an anchor in the order that starts with the first anchor. -/
def rank (σ : Equiv.Perm (Fin n)) : Fin (n + 1) → ℕ := Fin.cons 0 fun j => (σ.symm j : ℕ) + 1

/-- Positions are at most the number of the other anchors. -/
theorem rank_le (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : rank σ i ≤ n := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Nat.zero_le n
  · exact (σ.symm j).2

/-- The anchors with given gaps, starting at zero. -/
def gapPlaces (σ : Equiv.Perm (Fin n)) (g : Fin (n + 1) → ℕ) (j : Fin n) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) ≤ σ.symm j), g l

/-- The anchors with given gaps are the sums of the preceding gaps. -/
theorem cons_gapPlaces (σ : Equiv.Perm (Fin n)) (g : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (Fin.cons 0 (gapPlaces σ g) : Fin (n + 1) → ℕ) i =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < rank σ i), g l := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [rank]
  · simp only [Fin.cons_succ, gapPlaces, rank, Nat.lt_succ_iff]

/-- The gaps between the cut and an anchor at a given position. -/
def cutSet (k : Fin (n + 1)) (r : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun l => if (k : ℕ) < r then k < l ∧ (l : ℕ) < r else k < l ∨ (l : ℕ) < r

/-- Membership in the set of gaps between the cut and an anchor. -/
theorem mem_cutSet {k l : Fin (n + 1)} {r : ℕ} : l ∈ cutSet k r ↔
    if (k : ℕ) < r then (k : ℕ) < l ∧ (l : ℕ) < r else (k : ℕ) < l ∨ (l : ℕ) < r := by
  rw [cutSet, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact Iff.rfl

/-- The cut gap does not lie between the cut and an anchor. -/
theorem notMem_cutSet (k : Fin (n + 1)) (r : ℕ) : k ∉ cutSet k r := by
  rw [mem_cutSet]
  split_ifs with h <;> omega

/-- The sets of gaps are nested. -/
theorem cutSet_subset_or (k : Fin (n + 1)) (r s : ℕ) :
    cutSet k r ⊆ cutSet k s ∨ cutSet k s ⊆ cutSet k r := by
  by_cases h : ((k : ℕ) < r ∧ (k : ℕ) < s ∨ ¬(k : ℕ) < r ∧ ¬(k : ℕ) < s)
  · rcases le_total r s with hrs | hrs
    · refine Or.inl fun l hl => ?_
      rw [mem_cutSet] at hl ⊢
      split_ifs at hl ⊢ <;> omega
    · refine Or.inr fun l hl => ?_
      rw [mem_cutSet] at hl ⊢
      split_ifs at hl ⊢ <;> omega
  · by_cases hr : (k : ℕ) < r
    · refine Or.inl fun l hl => ?_
      rw [mem_cutSet] at hl ⊢
      split_ifs at hl ⊢ <;> omega
    · refine Or.inr fun l hl => ?_
      rw [mem_cutSet] at hl ⊢
      split_ifs at hl ⊢ <;> omega

/-- The places on the line after cutting the circle in the gap `k`, with room for a window. -/
def place (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (K : ℕ) (g : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : ℕ := K + ∑ l ∈ cutSet k (rank σ i), g l

/-- Gaps truncated above the window length. -/
def truncate (K : ℕ) (g : Fin (n + 1) → ℕ) (l : Fin (n + 1)) : ℕ := min (g l) (K + 1)

/-- **Truncated gaps give the same short distances.** -/
theorem sameWindows_truncate (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (K : ℕ)
    (g : Fin (n + 1) → ℕ) : SameWindows K (place σ k K g) (place σ k K (truncate K g)) := by
  have key (A B : Finset (Fin (n + 1))) (hAB : A ⊆ B) :
      ∑ l ∈ A, g l + ∑ l ∈ B, truncate K g l = ∑ l ∈ B, g l + ∑ l ∈ A, truncate K g l ∨
        ∑ l ∈ A, g l + K + 1 ≤ ∑ l ∈ B, g l ∧
          ∑ l ∈ A, truncate K g l + K + 1 ≤ ∑ l ∈ B, truncate K g l := by
    have h1 := Finset.sum_sdiff hAB (f := g)
    have h2 := Finset.sum_sdiff hAB (f := truncate K g)
    by_cases h : ∃ l ∈ B \ A, K + 1 ≤ g l
    · obtain ⟨l, hl, hgl⟩ := h
      have h3 := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hl
      have h4 := Finset.single_le_sum (f := truncate K g) (fun _ _ => Nat.zero_le _) hl
      have h5 : truncate K g l = K + 1 := min_eq_right hgl
      right
      omega
    · push Not at h
      have h3 : ∑ l ∈ B \ A, truncate K g l = ∑ l ∈ B \ A, g l :=
        Finset.sum_congr rfl fun l hl => min_eq_left (h l hl).le
      left
      omega
  intro i j
  simp only [place]
  rcases cutSet_subset_or k (rank σ i) (rank σ j) with h | h
  · rcases key _ _ h with h1 | h1
    · left
      omega
    · right
      left
      omega
  · rcases key _ _ h with h1 | h1
    · left
      omega
    · right
      right
      omega

/-- Places are bounded by the sum of the gaps other than the cut one. -/
theorem place_add_le (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (K : ℕ) (g : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : place σ k K g i + g k ≤ K + ∑ l, g l := by
  have h1 : cutSet k (rank σ i) ⊆ Finset.univ.erase k := fun l hl =>
    Finset.mem_erase.mpr ⟨fun h => notMem_cutSet k _ (h ▸ hl), Finset.mem_univ l⟩
  have h2 := Finset.sum_le_sum_of_subset (f := g) h1
  have h3 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)
  rw [place]
  omega

/-- The length of the short path. -/
def shortLength (n K : ℕ) : ℕ := (n + 1) * (K + 1)

/-- Places with truncated gaps lie in the short path. -/
theorem place_truncate_lt (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (K : ℕ)
    (g : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    place σ k K (truncate K g) i < shortLength n K := by
  have h1 : cutSet k (rank σ i) ⊆ Finset.univ.erase k := fun l hl =>
    Finset.mem_erase.mpr ⟨fun h => notMem_cutSet k _ (h ▸ hl), Finset.mem_univ l⟩
  have h2 : ∑ l ∈ cutSet k (rank σ i), truncate K g l ≤ n * (K + 1) := by
    refine (Finset.sum_le_sum_of_subset h1).trans ((Finset.sum_le_card_nsmul _ _ (K + 1)
      fun l _ => min_le_right _ _).trans (le_of_eq ?_))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, smul_eq_mul]
  rw [place, shortLength, add_mul, one_mul]
  omega

/-- **The places on the line are the turned anchors.** -/
theorem place_eq_turned (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) {K N : ℕ}
    {g : Fin (n + 1) → ℕ} (hg : ∑ l, g l = N) (hk : K + 1 ≤ g k) :
    ∃ s < N, place σ k K g = fun i => (s + (Fin.cons 0 (gapPlaces σ g) : Fin (n + 1) → ℕ) i) % N := by
  let after : Finset (Fin (n + 1)) := Finset.univ.filter fun l => k < l
  have hs : K + ∑ l ∈ after, g l < N := by
    have h1 : after ⊆ Finset.univ.erase k := fun l hl =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hl).2.ne', Finset.mem_univ l⟩
    have h2 := Finset.sum_le_sum_of_subset (f := g) h1
    have h3 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)
    omega
  refine ⟨K + ∑ l ∈ after, g l, hs, funext fun i => ?_⟩
  have hlt : place σ k K g i < N := by
    have := place_add_le σ k K g i
    omega
  rw [cons_gapPlaces]
  let before := Finset.univ.filter fun l : Fin (n + 1) => (l : ℕ) < rank σ i
  have hunion := Finset.sum_union_inter (s₁ := after) (s₂ := before) (f := g)
  have hafter (l) : l ∈ after ↔ (k : ℕ) < l := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact Iff.rfl
  have hbefore (l) : l ∈ before ↔ (l : ℕ) < rank σ i := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change _ = (K + ∑ l ∈ after, g l + ∑ l ∈ before, g l) % N
  by_cases h : (k : ℕ) < rank σ i
  · have h1 : after ∪ before = Finset.univ := by
      ext l
      rw [Finset.mem_union, hafter, hbefore]
      refine iff_of_true ?_ (Finset.mem_univ l)
      omega
    have h2 : after ∩ before = cutSet k (rank σ i) := by
      ext l
      rw [mem_cutSet, if_pos h, Finset.mem_inter, hafter, hbefore]
    rw [h1, h2, hg] at hunion
    rw [show K + ∑ l ∈ after, g l + ∑ l ∈ before, g l = place σ k K g i + N by
      rw [place]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have h1 : after ∪ before = cutSet k (rank σ i) := by
      ext l
      rw [mem_cutSet, if_neg h, Finset.mem_union, hafter, hbefore]
    have h2 : after ∩ before = ∅ := by
      ext l
      rw [Finset.mem_inter, hafter, hbefore]
      refine iff_of_false (fun h' => ?_) (Finset.notMem_empty l)
      omega
    rw [h1, h2, Finset.sum_empty, add_zero] at hunion
    rw [show K + ∑ l ∈ after, g l + ∑ l ∈ before, g l = place σ k K g i by
      rw [place]; omega, Nat.mod_eq_of_lt hlt]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The displacement directions of the gaps, relative to the cut gap. -/
def cutDirection (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) (k l : Fin (n + 1)) : V :=
  orderPoint a σ l - orderPoint a σ k

omit [InnerProductSpace ℝ V] in
/-- The cumulative sums in terms of positions. -/
theorem orderPoint_eq_sum_rank (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    orderPoint a σ k = ∑ i, if rank σ i ≤ k then a i else 0 := by
  rw [Fin.sum_univ_succ, orderPoint, Finset.sum_filter]
  simp only [rank, Fin.cons_zero, Nat.zero_le, if_true, Fin.cons_succ]
  congr 1
  rw [← Equiv.sum_comp σ fun j => if (σ.symm j : ℕ) + 1 ≤ k then a j.succ else 0]
  simp only [Equiv.symm_apply_apply, Nat.succ_le_iff]

/-- The weighted sum of the places on the line. -/
theorem sum_place_smul {a : Fin (n + 1) → V} (ha : ∑ i, a i = 0) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (K : ℕ) (g : Fin (n + 1) → ℕ) :
    ∑ i, (place σ k K g i : ℝ) • a i = -∑ l, (g l : ℝ) • cutDirection a σ k l := by
  have h1 (l : Fin (n + 1)) : ∑ i, (if l ∈ cutSet k (rank σ i) then a i else 0) =
      -cutDirection a σ k l := by
    have h2 (i : Fin (n + 1)) : (if l ∈ cutSet k (rank σ i) then a i else 0) =
        (if rank σ i ≤ (k : ℕ) then a i else 0) - (if rank σ i ≤ (l : ℕ) then a i else 0) +
          (if (k : ℕ) < l then a i else 0) := by
      simp only [mem_cutSet]
      split_ifs <;> first | omega | simp
    simp only [h2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← orderPoint_eq_sum_rank,
      ← orderPoint_eq_sum_rank, cutDirection]
    split_ifs
    · rw [ha]
      abel
    · simp
  calc ∑ i, (place σ k K g i : ℝ) • a i =
        (K : ℝ) • ∑ i, a i + ∑ i, ∑ l, (g l : ℝ) • (if l ∈ cutSet k (rank σ i) then a i else 0) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [place]
        push_cast
        rw [add_smul, Finset.sum_smul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun l => l ∈ cutSet k (rank σ i)) fun l =>
            (g l : ℝ) • (if l ∈ cutSet k (rank σ i) then a i else 0)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun l => l ∉ cutSet k (rank σ i))
          fun l hl => by rw [if_neg (Finset.mem_filter.mp hl).2, smul_zero], add_zero]
        congr 1
        refine Finset.sum_congr (by ext; simp) fun l hl => ?_
        rw [if_pos (Finset.mem_filter.mp hl).2]
    _ = _ := by
        rw [ha, smul_zero, zero_add, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.smul_sum, h1, smul_neg]

variable [FiniteDimensional ℝ V] {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- The rate of anchors with given gaps. -/
theorem rate_gapPlaces (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {N : ℕ} (hN : 0 < N)
    {g : Fin (n + 1) → ℕ} (hg : ∑ l, g l = N) :
    rate N a (Fin.cons 0 (gapPlaces σ g)) = N * B.radius ^ 2 - ∑ l, g l * B.slack l -
      ‖∑ l, ((g l : ℝ) - N * B.weight l) • orderPoint a σ l‖ ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmono : Monotone fun j => gapPlaces σ g (σ j) := by
    intro i j hij
    simp only [gapPlaces, Equiv.symm_apply_apply]
    refine Finset.sum_le_sum_of_subset fun l hl => ?_
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.trans hij⟩
  have hle (j : Fin n) : gapPlaces σ g j ≤ N := by
    rw [← hg]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcast : (fun j => (gapPlaces σ g j : ℝ)) = positions (fun l => (g l : ℝ)) σ := by
    funext j
    simp only [gapPlaces, positions]
    push_cast
    rfl
  have hsum : ∑ l, (g l : ℝ) = N := by exact_mod_cast hg
  rw [rate_eq_gaps hN ha σ hmono hle, hcast]
  simp only [orderGap_positions (fun l => (g l : ℝ)) σ hsum]
  exact B.variance_eq _ hN0 hsum

/-- The constant drift of the short path. -/
def cutDrift (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) : V :=
  ∑ l, B.weight l • cutDirection a σ k l

/-- The scaled displacement of the gaps from their optimal values. -/
def cutDisplacement (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) (N : ℕ) (g : Fin (n + 1) → ℕ) : V :=
  ∑ l, (mesh N * ((g l : ℝ) - N * B.weight l)) • cutDirection a σ k l

omit [FiniteDimensional ℝ V] in
/-- The displacement in terms of the cumulative sums. -/
theorem norm_sq_cutDisplacement (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) {N : ℕ} {g : Fin (n + 1) → ℕ} (hg : ∑ l, g l = N) :
    ‖cutDisplacement B k N g‖ ^ 2 =
      ‖∑ l, ((g l : ℝ) - N * B.weight l) • orderPoint a σ l‖ ^ 2 / N := by
  have hsum : ∑ l, ((g l : ℝ) - N * B.weight l) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, B.weight_sum]
    have : ∑ l, (g l : ℝ) = N := by exact_mod_cast hg
    rw [this]
    ring
  have h1 : cutDisplacement B k N g =
      mesh N • ∑ l, ((g l : ℝ) - N * B.weight l) • orderPoint a σ l := by
    rw [cutDisplacement]
    simp only [cutDirection, smul_sub, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul, hsum,
      zero_smul, smul_zero, sub_zero]
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mesh_sq]
  ring

/-- **The normalized term of a schedule.**  If the cut gap is longer than the window, the expected product of
cyclic increments, divided by the maximal exponential, is the exponential of the slack times the value of
the configuration of truncated gaps. -/
theorem cyclicTerm_gapPlaces (ha : ∑ i, a i = 0)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) {K N : ℕ}
    (hPN : shortLength n K < N) {g : Fin (n + 1) → ℕ} (hg : ∑ l, g l = N) (hk : K + 1 ≤ g k)
    (hlast : ∀ j, gapPlaces σ g j < N) :
    Real.exp (-(N * B.radius ^ 2)) *
      (cyclicTerm N K a (Fin.cons 0 (gapPlaces σ g))).toReal =
        Real.exp (-∑ l, g l * B.slack l) *
          configValue K a (place σ k K (truncate K g)) (cutDrift B k) (shortLength n K) N
            (cutDisplacement B k N g) := by
  have hP : 0 < shortLength n K := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hN : 0 < N := hP.trans hPN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨s, hs, hturn⟩ := place_eq_turned σ k hg hk
  have hlt (i : Fin (n + 1)) : (Fin.cons 0 (gapPlaces σ g) : Fin (n + 1) → ℕ) i < N :=
    Fin.cases hN hlast i
  have hT (i : Fin (n + 1)) : K ≤ place σ k K g i ∧ place σ k K g i < N := by
    have := place_add_le σ k K g i
    refine ⟨Nat.le_add_right _ _, ?_⟩
    omega
  have hθ : -((N : ℝ)⁻¹ • ∑ j, (place σ k K g j : ℝ) • a j) =
      cutDrift B k + mesh N • cutDisplacement B k N g := by
    rw [sum_place_smul ha, smul_neg, neg_neg, cutDrift, cutDisplacement, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, smul_smul, ← add_smul, ← mul_assoc, ← sq, mesh_sq]
    congr 1
    field_simp
    ring
  have h1 : cyclicTerm N K a (Fin.cons 0 (gapPlaces σ g)) =
      ENNReal.ofReal (Real.exp (rate N a (Fin.cons 0 (gapPlaces σ g)))) *
        shortAmplitude K a (place σ k K (truncate K g)) (cutDrift B k) (shortLength n K) N
          (mesh N • cutDisplacement B k N g) := by
    rw [← cyclicTerm_turn hs ha hlt, ← hturn, cyclicTerm_eq_localAmplitude a hT,
      localAmplitude_eq_shortRecord a hPN hP hT (fun i => ⟨Nat.le_add_right _ _,
        place_truncate_lt σ k K g i⟩) (sameWindows_truncate σ k K g) hθ, hturn,
      rate_mod hs ha hlt]
    rfl
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc,
    ← Real.exp_add, configValue, ← mul_assoc, ← Real.exp_add, rate_gapPlaces ha B hN hg,
    norm_sq_cutDisplacement B k hg]
  congr 2
  ring

end HearingTetrahedra.BridgeGerm
