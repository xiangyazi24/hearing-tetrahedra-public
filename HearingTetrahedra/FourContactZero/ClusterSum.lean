import HearingTetrahedra.FourContactZero.AnchoredClusters
import HearingTetrahedra.FourContactZero.EvenLattice

/-!
# The first integer coefficient under orthogonal contacts

The sum over all schedules is turned such that the first label is at a fixed place inside the interval.
It is a finite sum of full lattice sums, one for each maximizer of the rate, and an exponentially small
remainder.  Every full lattice sum is even in the mesh to second order, so the coefficient of the first
power of the mesh in the expansion of the normalized moment vanishes.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- Turning the first label to a fixed place. -/
theorem sum_turn_anchor {N : ℕ} (f : (Fin (n + 1) → ℕ) → ℝ≥0∞)
    (hf : ∀ s < N, ∀ u : Fin (n + 1) → ℕ, (∀ i, u i < N) → f (fun i => (s + u i) % N) = f u)
    {c : ℕ} (hc : c < N) :
    ∑ t : Fin (n + 1) → Fin N, f (fun i => t i) =
      N * ∑ u : Fin n → Fin N, f (Fin.cons c fun j => (u j : ℕ)) := by
  have hN : 0 < N := (Nat.zero_le _).trans_lt hc
  have := NeZero.of_pos hN
  rw [sum_turn_invariant f hf]
  congr 1
  refine Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr (Equiv.addLeft (⟨c, hc⟩ : Fin N))) _ _
    fun u => ?_
  rw [← hf c hc (Fin.cons 0 fun j => (u j : ℕ)) fun i => Fin.cases hN (fun j => (u j).2) i]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Nat.mod_eq_of_lt hc]
  · simp [Fin.val_add]

variable [FiniteDimensional ℝ V] {a : Fin (n + 1) → V} {R : ℝ}

/-- The normalized term of a schedule with a given first place. -/
def anchoredTerm (a : Fin (n + 1) → V) (R : ℝ) (m N c : ℕ) (u : Fin n → ℕ) : ℝ :=
  Real.exp (-(N * R ^ 2)) * (cyclicTerm N (m ^ 2) a (Fin.cons c u)).toReal

/-- The normalized terms are nonnegative. -/
theorem anchoredTerm_nonneg (m N c : ℕ) (u : Fin n → ℕ) : 0 ≤ anchoredTerm a R m N c u :=
  mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- The cyclic terms are bounded by the exponential of the rate. -/
theorem exists_cyclicTerm_le (a : Fin (n + 1) → V) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (N K : ℕ)
    (t : Fin (n + 1) → ℕ), (∀ i, t i < N) →
      cyclicTerm N K a t ≤ D * ENNReal.ofReal (Real.exp (rate N a t)) := by
  borelize V
  obtain ⟨D, hD, h⟩ := exists_lintegral_prod_cell_le a
  exact ⟨D, hD, fun N K t ht => (lintegral_mono fun ω => Finset.prod_le_prod' fun i _ =>
    cyclicRecord_le _ _ _ _).trans (h N t ht)⟩

/-- **The normalized moment as a sum with a fixed first place.** -/
theorem exists_anchored_sum_close (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (hR : ∀ σ, (B σ).radius ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m N c : ℕ, 1 ≤ m → InBlock 1 m N →
      4 * m ^ 2 ≤ N → c < N → |normalizedMoment a R N -
        mesh N ^ n * ∑ u : Fin n → Fin N, anchoredTerm a R m N c fun j => u j| ≤ C * mesh N ^ 2 := by
  classical
  borelize V
  obtain ⟨C, c₀, hC, hc₀, h2⟩ := exists_cyclic_error a ha0
  obtain ⟨D, hD, h3⟩ := exists_cyclicTerm_le a
  obtain ⟨C₁, hC₁, h4⟩ := exists_tail_le 1 (n + 4) hc₀
  refine ⟨C.toReal * C₁, by positivity, fun m N c hm hN h4K hc => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hfin (t : Fin (n + 1) → ℕ) (ht : ∀ i, t i < N) : cyclicTerm N (m ^ 2) a t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top) (h3 N _ t ht)
  have hsum : Real.exp (-(N * R ^ 2)) *
      (∑ t : Fin (n + 1) → Fin N, cyclicTerm N (m ^ 2) a fun i => t i).toReal / (N * √N ^ n) =
        mesh N ^ n * ∑ u : Fin n → Fin N, anchoredTerm a R m N c fun j => u j := by
    have hr0 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN').ne'
    rw [sum_turn_anchor (cyclicTerm N (m ^ 2) a) (fun s hs u hu => cyclicTerm_turn hs ha hu) hc,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun u _ => hfin _ fun i =>
        Fin.cases hc (fun j => (u j).2) i]
    simp only [anchoredTerm, ← mul_sum]
    rw [mesh, inv_pow]
    field_simp
  have h6 := h2 N (m ^ 2) (N * R ^ 2) (pow_pos hm 2) h4K fun s hs => rate_le ha B hR hs
  have hE : C * N ^ (Fintype.card (Fin (n + 1)) + 3) *
      ENNReal.ofReal (Real.exp (N * R ^ 2 - c₀ * (m ^ 2 : ℕ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      ENNReal.ofReal_ne_top
  have h7 := abs_toReal_sub_le (ENNReal.sum_ne_top.mpr fun t _ => hfin _ fun i => (t i).2) hE
    h6.1 h6.2
  rw [← hsum, normalizedMoment, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN0)
  have hden : 1 ≤ (N : ℝ) * √N ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN0) (one_le_pow₀ hr1)
  rw [abs_of_pos (zero_lt_one.trans_le hden)]
  refine (div_le_self (by positivity) hden).trans
    ((mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Fintype.card_fin]
  have h8 : Real.exp (-(N * R ^ 2)) * (C.toReal * (N : ℝ) ^ (n + 1 + 3) *
      Real.exp (N * R ^ 2 - c₀ * (m ^ 2 : ℕ))) =
        C.toReal * (Real.exp (-(c₀ * (m : ℝ) ^ 2)) * (N : ℝ) ^ (n + 4)) := by
    rw [show -(c₀ * (m : ℝ) ^ 2) = -(N * R ^ 2) + (N * R ^ 2 - c₀ * (m ^ 2 : ℕ)) by push_cast; ring,
      Real.exp_add]
    ring
  rw [h8, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h4 m N hN) ENNReal.toReal_nonneg

variable {α ε : ℝ} {F : Finset (Fin n → ℝ)}

/-- The schedules in the box around one maximizer. -/
def cluster (α : ℝ) (ρ : Fin n → ℝ) (m N : ℕ) : Finset (Fin n → Fin N) := by
  classical
  exact univ.filter fun u => ∀ j, |mesh N * (((u j : ℕ) : ℝ) - boxCenter α ρ N j)| ≤ m

/-- Membership in a cluster. -/
theorem mem_cluster {ρ : Fin n → ℝ} {m N : ℕ} {u : Fin n → Fin N} : u ∈ cluster α ρ m N ↔
    ∀ j, |mesh N * (((u j : ℕ) : ℝ) - boxCenter α ρ N j)| ≤ m := by
  classical
  simp [cluster]

/-- Places in a cluster are close to the maximizer. -/
theorem abs_place_sub_le (hα : 0 ≤ α) {ρ : Fin n → ℝ} {m N : ℕ} (hL : IsLong n ε m N)
    {u : Fin n → ℝ} (hu : ∀ j, |mesh N * (u j - boxCenter α ρ N j)| ≤ m) (j : Fin n) :
    |u j - N * ρ j| ≤ ε * N := by
  have h1 := abs_le_of_mesh_mul_le hL.pos (hu j)
  have h2 := anchorShift_mem hα N
  have h3 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hL.pos)
  have h4 := hL.box_le
  rw [show u j - N * ρ j = (u j - boxCenter α ρ N j) + anchorShift α N by rw [boxCenter]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h2.1]
  linarith

/-- The sum over a cluster is a full lattice sum of one configuration. -/
theorem IsMaximizerSet.sum_cluster (h : IsMaximizerSet a R α ε F) (ha : ∑ i, a i = 0)
    {ρ : Fin n → ℝ} (hρ : ρ ∈ F) {m N : ℕ} (hN : InBlock 1 m N) (hL : IsLong n ε m N) :
    ∑ u ∈ cluster α ρ m N, anchoredTerm a R m N (anchorPlace α N) (fun j => u j) =
      ∑ g ∈ (anchoredBox α ρ m).points N, configValue (m ^ 2) a (referencePlace α ρ (m ^ 2))
        (-∑ i, (Fin.cons α ρ : Fin (n + 1) → ℝ) i • a i) (shortLength n (m ^ 2)) N
          (∑ j, (anchoredBox α ρ m).point N g j • -a j.succ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hL.pos
  have hα : 0 ≤ α := by linarith [h.anchor.1, h.pos]
  refine sum_bij (fun u _ j => ((u j : ℕ) : ℤ) - ⌈boxCenter α ρ N j⌉) ?_ ?_ ?_ ?_
  · intro u hu
    refine (anchoredBox α ρ m).mem_points N hN _
      (fun i hi => absurd hi (Finset.notMem_empty i)) fun j => ?_
    have h1 := anchoredBox_point α ρ m N (fun j => (u j : ℕ)) j
    rw [BoxData.point] at h1
    rw [h1]
    exact mem_cluster.mp hu j
  · intro u _ u' _ huu
    funext j
    have h1 := congrFun huu j
    beta_reduce at h1
    exact Fin.ext (by omega)
  · intro g hg
    have hbox := (anchoredBox α ρ m).le_box N hN g hg
    let y : Fin n → ℝ := fun j => ((g j + ⌈boxCenter α ρ N j⌉ : ℤ) : ℝ)
    have hy (j) : |mesh N * (y j - boxCenter α ρ N j)| ≤ m := by
      have h1 := hbox j
      change |mesh N * ((g j : ℝ) + (⌈boxCenter α ρ N j⌉ - boxCenter α ρ N j))| ≤ m at h1
      have h2 : y j - boxCenter α ρ N j =
          (g j : ℝ) + (⌈boxCenter α ρ N j⌉ - boxCenter α ρ N j) := by
        simp only [y]
        push_cast
        ring
      rwa [h2]
    have h3 (j) := abs_le.mp (abs_place_sub_le hα hL hy j)
    have h4 (j) : 0 ≤ g j + ⌈boxCenter α ρ N j⌉ ∧ g j + ⌈boxCenter α ρ N j⌉ < N := by
      have h5 := mul_le_mul_of_nonneg_left (h.inside ρ hρ j).1 hN0.le
      have h6 := mul_le_mul_of_nonneg_left (h.inside ρ hρ j).2 hN0.le
      have h7 := mul_pos h.pos hN0
      have h8 : (0 : ℝ) ≤ y j := by linarith [(h3 j).1]
      have h9 : y j < N := by linarith [(h3 j).2]
      simp only [y] at h8 h9
      exact ⟨by exact_mod_cast h8, by exact_mod_cast h9⟩
    refine ⟨fun j => ⟨(g j + ⌈boxCenter α ρ N j⌉).toNat, by have := h4 j; omega⟩, ?_, ?_⟩
    · refine mem_cluster.mpr fun j => ?_
      have h5 : (((g j + ⌈boxCenter α ρ N j⌉).toNat : ℕ) : ℝ) = y j := by
        have h6 : (((g j + ⌈boxCenter α ρ N j⌉).toNat : ℕ) : ℤ) = g j + ⌈boxCenter α ρ N j⌉ :=
          Int.toNat_of_nonneg (h4 j).1
        simp only [y]
        exact_mod_cast h6
      change |mesh N * ((((g j + ⌈boxCenter α ρ N j⌉).toNat : ℕ) : ℝ) - boxCenter α ρ N j)| ≤ m
      rw [h5]
      exact hy j
    · funext j
      have := h4 j
      change (((g j + ⌈boxCenter α ρ N j⌉).toNat : ℕ) : ℤ) - ⌈boxCenter α ρ N j⌉ = g j
      omega
  · intro u hu
    have hclose := abs_place_sub_le hα hL (u := fun j => ((u j : ℕ) : ℝ)) (mem_cluster.mp hu)
    have hshift := anchorShift_mem hα N
    have h1 := h.term_eq ha hρ hL (u := fun j => (u j : ℕ)) fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        have h2 : (anchorPlace α N : ℝ) - N * α = anchorShift α N := by
          rw [anchorShift, mul_comm]
        rw [h2, abs_of_nonneg hshift.1]
        linarith [hL.window_le, sq_nonneg (m : ℝ)]
      · simpa only [Fin.cons_succ] using hclose j
    rw [anchoredTerm, h1]
    simp only [anchoredBox_point]

/-- **The normalized moment is even to second order.** -/
theorem IsMaximizerSet.exists_evenApprox (h : IsMaximizerSet a R α ε F) (ha : ∑ i, a i = 0)
    (ha0 : ∀ i, a i ≠ 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (hR : ∀ σ, (B σ).radius ≤ R) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      EvenApprox m (Λ m) (normalizedMoment a R) := by
  classical
  have hα : 0 ≤ α := by linarith [h.anchor.1, h.pos]
  have hb' : LinearIndependent ℝ fun j : Fin n => -a j.succ := by
    rw [Fintype.linearIndependent_iff] at hb ⊢
    intro g hg j
    refine hb g ?_ j
    rw [← neg_eq_zero, ← sum_neg_distrib, ← hg]
    exact sum_congr rfl fun i _ => (smul_neg _ _).symm
  let A : ℕ → ℝ := fun m => (n + 1) * (m ^ 2 + 1)
  have hA : Moderate A :=
    (moderate_const _).mul ((moderate_id.pow 2).add (moderate_const 1))
  choose Λ m₁ hΛ hconf using fun ρ : Fin n → ℝ => exists_evenApprox_config a
    (-∑ i, (Fin.cons α ρ : Fin (n + 1) → ℝ) i • a i) hb' hA
  obtain ⟨m₂, hlong⟩ := exists_isLong n h.pos
  obtain ⟨C, hC, hclose⟩ := exists_anchored_sum_close ha ha0 B hR
  obtain ⟨c, L, hc, hrate⟩ := h.exists_rate_le ha hb
  obtain ⟨D, hD, hterm⟩ := exists_cyclicTerm_le a
  obtain ⟨C₂, hC₂, htail⟩ := exists_tail_le 1 n hc
  let E : ℝ := D.toReal * Real.exp L
  have hE : 0 ≤ E := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  refine ⟨fun m => ∑ ρ ∈ F, Λ ρ m + (E * C₂ + C), max 1 (max m₂ (F.sup m₁)),
    (moderate_sum _ fun ρ _ => hΛ ρ).add (moderate_const _), fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm2 : m₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : F.sup m₁ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hP : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hPA : ((shortLength n (m ^ 2) : ℕ) : ℝ) ≤ A m := by
    rw [shortLength]
    push_cast
    exact le_rfl
  have hmain := evenApprox_sum F fun ρ hρ => hconf ρ m ((Finset.le_sup hρ).trans hm3) (m ^ 2)
    (shortLength n (m ^ 2)) (referencePlace α ρ (m ^ 2)) (anchoredBox α ρ m) hP hPA
  refine hmain.of_close (by positivity) fun N hN => ?_
  have hL := hlong m hm2 N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hL.pos
  have hanchor : anchorPlace α N < N := by
    have h1 := (anchorShift_mem hα N).2
    rw [anchorShift] at h1
    have h2 := mul_le_mul_of_nonneg_right h.anchor.2 hN0.le
    have h3 := hL.window_le
    have h4 : (anchorPlace α N : ℝ) < N := by nlinarith [sq_nonneg (m : ℝ)]
    exact_mod_cast h4
  let G : (Fin n → Fin N) → ℝ := fun u => anchoredTerm a R m N (anchorPlace α N) fun j => u j
  have hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint fun ρ => cluster α ρ m N := by
    intro ρ hρ ρ' hρ' hne
    refine Finset.disjoint_left.mpr fun u hu hu' => hne (h.distinct ρ hρ ρ' hρ' fun j => ?_)
    have h1 := abs_place_sub_le hα hL (u := fun j => ((u j : ℕ) : ℝ)) (mem_cluster.mp hu) j
    have h2 := abs_place_sub_le hα hL (u := fun j => ((u j : ℕ) : ℝ)) (mem_cluster.mp hu') j
    have h3 : (N : ℝ) * |ρ j - ρ' j| ≤ N * (2 * ε) := by
      rw [← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0,
        show (N : ℝ) * (ρ j - ρ' j) = (((u j : ℕ) : ℝ) - N * ρ' j) - (((u j : ℕ) : ℝ) - N * ρ j) by
          ring]
      exact (abs_sub _ _).trans (by linarith)
    exact le_of_mul_le_mul_left h3 hN0
  have hsplit : ∑ u, G u = ∑ ρ ∈ F, ∑ u ∈ cluster α ρ m N, G u +
      ∑ u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N, G u := by
    rw [← sum_biUnion hdisj, add_comm]
    exact (sum_sdiff (subset_univ _)).symm
  have hrest : |mesh N ^ n * ∑ u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N, G u| ≤
      E * C₂ * mesh N ^ 2 := by
    have hsum : 0 ≤ ∑ u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N, G u :=
      sum_nonneg fun u _ => anchoredTerm_nonneg _ _ _ _
    have hx := mesh_nonneg N
    have hbound (u) (hu : u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N) :
        G u ≤ E * Real.exp (-(c * (m : ℝ) ^ 2)) := by
      have h1 : ∀ ρ ∈ F, ∃ j, (m : ℝ) < |mesh N * (((u j : ℕ) : ℝ) - boxCenter α ρ N j)| := by
        intro ρ hρ
        by_contra hcon
        push Not at hcon
        exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨ρ, hρ, mem_cluster.mpr hcon⟩)
      have h2 := hrate m N hL (fun j => (u j : ℕ)) (fun j => (u j).2) hanchor h1
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
        (hterm N (m ^ 2) (Fin.cons (anchorPlace α N) fun j => (u j : ℕ)) fun i =>
          Fin.cases hanchor (fun j => (u j).2) i)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
      calc G u ≤ Real.exp (-(N * R ^ 2)) * (D.toReal * Real.exp (N * R ^ 2 + (L - c * (m : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr h2) ENNReal.toReal_nonneg)) (Real.exp_pos _).le
        _ = E * Real.exp (-(c * (m : ℝ) ^ 2)) := by
            simp only [E]
            rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2
            ring
    have hcard : (#(univ \ F.biUnion fun ρ => cluster α ρ m N) : ℝ) ≤ (N : ℝ) ^ n := by
      have h1 := card_le_univ (univ \ F.biUnion fun ρ => cluster α ρ m N)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx n) hsum)]
    calc _ ≤ ∑ u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N, G u :=
          mul_le_of_le_one_left hsum (pow_le_one₀ hx (mesh_le_one N))
      _ ≤ #(univ \ F.biUnion fun ρ => cluster α ρ m N) * (E * Real.exp (-(c * (m : ℝ) ^ 2))) := by
          rw [← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ hbound
      _ ≤ (N : ℝ) ^ n * (E * Real.exp (-(c * (m : ℝ) ^ 2))) := by gcongr
      _ = E * (Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ n) := by ring
      _ ≤ E * (C₂ * mesh N ^ (1 + 1)) := mul_le_mul_of_nonneg_left (htail m N hN) hE
      _ = _ := by ring
  have h1 := hclose m N (anchorPlace α N) hm1 hN hL.quarter_le hanchor
  change |normalizedMoment a R N - mesh N ^ n * ∑ u, G u| ≤ _ at h1
  have h2 : mesh N ^ n * ∑ u, G u = ∑ ρ ∈ F, mesh N ^ n * ∑ u ∈ cluster α ρ m N, G u +
      mesh N ^ n * ∑ u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N, G u := by
    rw [hsplit, mul_add, mul_sum]
  rw [← sum_congr rfl fun ρ hρ => congrArg (mesh N ^ n * ·) (h.sum_cluster ha hρ hN hL)]
  change |normalizedMoment a R N - ∑ ρ ∈ F, mesh N ^ n * ∑ u ∈ cluster α ρ m N, G u| ≤ _
  rw [show normalizedMoment a R N - ∑ ρ ∈ F, mesh N ^ n * ∑ u ∈ cluster α ρ m N, G u =
    mesh N ^ n * (∑ u ∈ univ \ F.biUnion fun ρ => cluster α ρ m N, G u) +
      (normalizedMoment a R N - mesh N ^ n * ∑ u, G u) by rw [h2]; ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hrest h1)

/-- **Orthogonal contacts have no first integer coefficient.** -/
theorem coefficient_one_eq_zero (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (hR : ∀ σ, (B σ).radius ≤ R) (horth : OrthogonalContacts a R) {c : ℕ → ℝ}
    (hc : Tendsto (BridgeCoefficient.residual (fun k => normalizedMoment a R (k + 1)) c 1) atTop
      (𝓝 (c 1))) : c 1 = 0 := by
  obtain ⟨α, ε, F, h⟩ := exists_isMaximizerSet ha hb B hR horth
  obtain ⟨Λ, m₀, hΛ, h1⟩ := h.exists_evenApprox ha ha0 hb B hR
  exact first_coefficient_eq_zero hΛ h1 hc

end HearingTetrahedra.FourContactZero
