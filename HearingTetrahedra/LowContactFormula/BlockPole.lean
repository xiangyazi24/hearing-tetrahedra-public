import HearingTetrahedra.LowContactFormula.BlockWall

/-!
# The pole of the density of a block at a wall

At a wall the exponent of one group of labels vanishes, and all other proper sets of labels are
strict.  The density has a simple pole there: its product with one minus the exponential of the
exponent is analytic, and on the wall the product is the product of the densities of the two
groups.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

universe u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]

/-! ### Differences of steps -/

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- Each step in terms of windowed terms. -/
theorem signedStep_succ {I : Type*} [Fintype I] {b : I → V} {w : V}
    (hcrit : subsetExponent b w univ = 0) (g : I → ℤ) (K : ℕ) :
    signedStep b w 0 g = blockTerm 0 b w g ∧
      signedStep b w (K + 1) g = blockTerm (K + 1) b w g - blockTerm K b w g := by
  have h0 := sum_step hcrit g 0
  have h1 := sum_step hcrit g K
  have h2 := sum_step hcrit g (K + 1)
  rw [zero_add, sum_range_one] at h0
  rw [sum_range_succ, h1] at h2
  exact ⟨h0, by rw [← h2]; exact (add_sub_cancel_left _ _).symm⟩

omit [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂] in
/-- Two pushes of the second group add up. -/
theorem pushBack_pushBack (m n : ℤ) (g : I₁ ⊕ I₂ → ℤ) :
    pushBack m (pushBack n g) = pushBack (n + m) g := by
  funext i
  rcases i with i | j
  · rfl
  · exact add_assoc _ _ _

omit [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂] in
/-- The push by zero changes nothing. -/
theorem pushBack_zero (g : I₁ ⊕ I₂ → ℤ) : pushBack 0 g = g := by
  funext i
  rcases i with i | j
  · rfl
  · exact add_zero _

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- Steps at distant places are multiplied by the exponential under a shift. -/
theorem signedStep_push {b : I₁ ⊕ I₂ → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    {g : I₁ ⊕ I₂ → ℤ} {k : ℕ} (h : Separated k (pushBack (-1) g)) :
    signedStep b w k g = Real.exp (subsetExponent b w (backSet I₁ I₂)) *
      signedStep b w k (pushBack (-1) g) := by
  have hg : pushBack 1 (pushBack (-1) g) = g := by
    rw [pushBack_pushBack, neg_add_cancel, pushBack_zero]
  have h1 (K : ℕ) (hK : K ≤ k) : blockTerm K b w g =
      Real.exp (subsetExponent b w (backSet I₁ I₂)) * blockTerm K b w (pushBack (-1) g) := by
    have h2 := blockTerm_pushBack hcrit (K := K) (g := pushBack (-1) g) fun i j => by
      have := h i j
      omega
    rwa [hg] at h2
  cases k with
  | zero =>
    rw [(signedStep_succ hcrit g 0).1, (signedStep_succ hcrit _ 0).1]
    exact h1 0 le_rfl
  | succ K =>
    rw [(signedStep_succ hcrit g K).2, (signedStep_succ hcrit _ K).2, h1 (K + 1) le_rfl,
      h1 K (Nat.le_succ K)]
    ring

/-- The shift as a permutation of the pinned places. -/
def pushEquiv (p₁ : I₁) (n : ℤ) :
    Pinned (Sum.inl p₁ : I₁ ⊕ I₂) ≃ Pinned (Sum.inl p₁ : I₁ ⊕ I₂) where
  toFun g := ⟨pushBack n g.1, g.2⟩
  invFun g := ⟨pushBack (-n) g.1, g.2⟩
  left_inv g := Subtype.ext (by
    change pushBack (-n) (pushBack n g.1) = g.1
    rw [pushBack_pushBack, add_neg_cancel, pushBack_zero])
  right_inv g := Subtype.ext (by
    change pushBack n (pushBack (-n) g.1) = g.1
    rw [pushBack_pushBack, neg_add_cancel, pushBack_zero])

/-- Places and windows for which the second group is not separated. -/
def closeSet (p₁ : I₁) (n : ℤ) : Set (ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂)) :=
  {t | ¬Separated t.1 (pushBack n t.2.1)}

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- The places in the close set are near: some label of the second group is within the window of a
label of the first group. -/
theorem closeSet_near (p₁ : I₁) {n : ℤ} (hn : -1 ≤ n) {t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂)}
    (ht : t ∈ closeSet p₁ n) : NearPlace (backSet I₁ I₂) t.2.1 (t.1 + 1) := fun _ _ => by
  have h1 : ¬∀ i j, pushBack n t.2.1 (.inl i) + t.1 + 1 ≤ pushBack n t.2.1 (.inr j) := ht
  push Not at h1
  obtain ⟨i, j, h2⟩ := h1
  refine ⟨.inr j, inr_mem_backSet j, .inl i, inl_notMem_backSet i, ?_⟩
  have h3 : t.2.1 (.inr j) - t.2.1 (.inl i) ≤ (t.1 : ℤ) + 1 := by
    have h4 : t.2.1 (.inr j) + n < t.2.1 (.inl i) + t.1 + 1 := h2
    omega
  exact_mod_cast h3

/-- The difference of a step and its shift. -/
def shiftedStep (b : I₁ ⊕ I₂ → V) (w : V) (k : ℕ) (g : I₁ ⊕ I₂ → ℤ) : ℝ :=
  signedStep b w k g - Real.exp (subsetExponent b w (backSet I₁ I₂)) *
    signedStep b w k (pushBack (-1) g)

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- **The two selected series combine to the series of differences.** -/
theorem tsum_shiftedStep (p₁ : I₁) {b : I₁ ⊕ I₂ → V} {w : V}
    (hcrit : subsetExponent b w univ = 0)
    (h₁ : Summable (selectedStep (Sum.inl p₁) (closeSet p₁ (-1)) b w))
    (h₂ : Summable (selectedStep (Sum.inl p₁) (closeSet p₁ 0) b w)) :
    Summable (fun t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂) => shiftedStep b w t.1 t.2.1) ∧
      ∑' t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂), shiftedStep b w t.1 t.2.1 =
        ∑' t, selectedStep (Sum.inl p₁) (closeSet p₁ (-1)) b w t -
          Real.exp (subsetExponent b w (backSet I₁ I₂)) *
            ∑' t, selectedStep (Sum.inl p₁) (closeSet p₁ 0) b w t := by
  let ψ : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂) ≃ ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂) :=
    (Equiv.refl ℕ).prodCongr (pushEquiv p₁ (-1))
  have h3 (t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂)) : shiftedStep b w t.1 t.2.1 =
      selectedStep (Sum.inl p₁) (closeSet p₁ (-1)) b w t -
        Real.exp (subsetExponent b w (backSet I₁ I₂)) *
          selectedStep (Sum.inl p₁) (closeSet p₁ 0) b w (ψ t) := by
    have h4 : ψ t ∈ closeSet p₁ 0 ↔ t ∈ closeSet p₁ (-1) := by
      change ¬Separated t.1 (pushBack 0 (pushBack (-1) t.2.1)) ↔ _
      rw [pushBack_zero]
      rfl
    by_cases ht : t ∈ closeSet p₁ (-1)
    · rw [selectedStep, selectedStep, Set.indicator_of_mem ht, Set.indicator_of_mem (h4.mpr ht)]
      rfl
    · rw [selectedStep, selectedStep, Set.indicator_of_notMem ht,
        Set.indicator_of_notMem (mt h4.mp ht), zero_mul, zero_mul, mul_zero, sub_zero, shiftedStep,
        signedStep_push hcrit (not_not.mp ht), sub_self]
  have h5 : Summable fun t => Real.exp (subsetExponent b w (backSet I₁ I₂)) *
      selectedStep (Sum.inl p₁) (closeSet p₁ 0) b w (ψ t) :=
    (ψ.summable_iff.mpr h₂).mul_left (Real.exp (subsetExponent b w (backSet I₁ I₂)))
  refine ⟨(h₁.sub h5).congr fun t => (h3 t).symm, ?_⟩
  rw [tsum_congr h3, h₁.tsum_sub h5, tsum_mul_left]
  congr 2
  exact ψ.tsum_eq (selectedStep (Sum.inl p₁) (closeSet p₁ 0) b w)

/-! ### The value on the wall -/

/-- The term tends to zero when the second group moves far to the front. -/
private theorem tendsto_front (p₁ : I₁) (p₂ : I₂) {b : I₁ ⊕ I₂ → V} (hb : ∀ i, b i ≠ 0) {w : V}
    (hcrit : subsetExponent b w univ = 0) (h0 : subsetExponent b w (backSet I₁ I₂) = 0)
    (hJ : ∀ J : Finset (I₁ ⊕ I₂), J.Nonempty → J ≠ univ → J ≠ backSet I₁ I₂ →
      subsetExponent b w J < 0) (K : ℕ) (h : Pinned p₁ × Pinned p₂) :
    Tendsto (fun n : ℕ => blockTerm K b w (groupEquiv p₁ p₂ (h, -(n : ℤ) - 1)).1) atTop
      (𝓝 0) := by
  obtain ⟨μ, hμ, hμJ⟩ := exists_margin_off hJ
  obtain ⟨C, γ, η, hC, hγ, hη, hbd⟩ := exists_near_bounds (Sum.inl p₁) hb ‖w‖ (backSet I₁ I₂) hμ
  have h1 (n : ℕ) : blockTerm K b w (groupEquiv p₁ p₂ (h, -(n : ℤ) - 1)).1 ≤
      C * (Real.exp (3 * η * K) * Real.exp (-(γ * n))) := by
    set g := groupEquiv p₁ p₂ (h, -(n : ℤ) - 1) with hg
    have hg1 : g.1 (.inr p₂) = -(n : ℤ) - 1 := by
      change h.2.1 p₂ + _ = _
      rw [h.2.2, zero_add]
    have h2 := (hbd w le_rfl hcrit (fun J a₁ a₂ a₃ => (hμJ J a₁ a₂ a₃).le)
      (fun _ _ => h0.le.trans hη.le) K (anchors (K + 1) g.1) (le_anchors (K + 1) g.1)
      fun _ _ => ⟨.inr p₂, inr_mem_backSet p₂, .inl p₁, inl_notMem_backSet p₁, by
        rw [anchors_sub, hg1, g.2]
        push_cast
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]⟩).1
    rw [placeSpread_anchors] at h2
    have h3 : blockTerm K b w g.1 = (placedMoment K b w (anchors (K + 1) g.1)).toReal := by
      rw [blockTerm_eq_toReal]
      congr 1
      refine placedMoment_congr hcrit (le_anchors K g.1)
        (fun i => (Nat.le_succ K).trans (le_anchors (K + 1) g.1 i)) fun i j => ?_
      simp only [anchors_cast]
      ring
    rw [h3]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4 : (n : ℝ) ≤ size g.1 := by
      have h5 := single_le_sum (f := fun i => |(g.1 i : ℝ)|) (fun _ _ => abs_nonneg _)
        (mem_univ (Sum.inr p₂))
      refine le_trans ?_ h5
      rw [hg1]
      push_cast
      have h6 := neg_le_abs (-(n : ℝ) - 1)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hγ.le
    linarith
  refine squeeze_zero (fun n => blockTerm_nonneg _ _ _ _) h1 ?_
  have h3 : Tendsto (fun n : ℕ => Real.exp (-(γ * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  simpa using (h3.const_mul (Real.exp (3 * η * K))).const_mul C

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- The term is eventually the product of the terms of the groups. -/
private theorem eventually_factor (p₁ : I₁) (p₂ : I₂) {b : I₁ ⊕ I₂ → V} {w : V}
    (h₁ : subsetExponent (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) univ = 0)
    (h₂ : subsetExponent (fun j => b (.inr j)) w univ = 0) (K : ℕ) (h : Pinned p₁ × Pinned p₂) :
    ∀ᶠ n : ℕ in atTop, blockTerm K b w (groupEquiv p₁ p₂ (h, (n : ℤ))).1 =
      blockTerm K (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) h.1.1 *
        blockTerm K (fun j => b (.inr j)) w h.2.1 := by
  filter_upwards [eventually_ge_atTop
    (K + 1 + (∑ i, |h.1.1 i|).toNat + (∑ j, |h.2.1 j|).toNat)] with n hn
  refine blockTerm_factor h₁ h₂ (fun i j => ?_) (fun i j => rfl) fun i j => ?_
  · have h3 := single_le_sum (f := fun i => |h.1.1 i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h4 := single_le_sum (f := fun j => |h.2.1 j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have h5 := le_abs_self (h.1.1 i)
    have h6 := neg_abs_le (h.2.1 j)
    have h7 : 0 ≤ ∑ i, |h.1.1 i| := sum_nonneg fun _ _ => abs_nonneg _
    have h8 : 0 ≤ ∑ j, |h.2.1 j| := sum_nonneg fun _ _ => abs_nonneg _
    change h.1.1 i + K + 1 ≤ h.2.1 j + n
    beta_reduce at h3 h4
    omega
  · exact add_sub_add_right_eq_sub _ _ _

/-- **Summation of the differences on the wall.** -/
private theorem tsum_blockTerm_sub (p₁ : I₁) (p₂ : I₂) {b : I₁ ⊕ I₂ → V} (hb : ∀ i, b i ≠ 0)
    {w : V} (hcrit : subsetExponent b w univ = 0) (h0 : subsetExponent b w (backSet I₁ I₂) = 0)
    (hJ : ∀ J : Finset (I₁ ⊕ I₂), J.Nonempty → J ≠ univ → J ≠ backSet I₁ I₂ →
      subsetExponent b w J < 0) (K : ℕ)
    (hs : Summable fun g : Pinned (Sum.inl p₁ : I₁ ⊕ I₂) =>
      blockTerm K b w g.1 - blockTerm K b w (pushBack (-1) g.1)) :
    ∑' g : Pinned (Sum.inl p₁ : I₁ ⊕ I₂),
        (blockTerm K b w g.1 - blockTerm K b w (pushBack (-1) g.1)) =
      (∑' g : Pinned p₁, blockTerm K (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) g.1) *
        ∑' g : Pinned p₂, blockTerm K (fun j => b (.inr j)) w g.1 := by
  obtain ⟨⟨c₁, s₁⟩, c₂, s₂⟩ := wall_strict hcrit h0 hJ
  have hpush (h : Pinned p₁ × Pinned p₂) (n : ℤ) :
      pushBack (-1) (groupEquiv p₁ p₂ (h, n)).1 = (groupEquiv p₁ p₂ (h, n - 1)).1 := by
    funext i
    rcases i with i | j
    · rfl
    · exact add_assoc _ _ _
  have hs' : Summable fun t : (Pinned p₁ × Pinned p₂) × ℤ =>
      blockTerm K b w (groupEquiv p₁ p₂ (t.1, t.2)).1 -
        blockTerm K b w (groupEquiv p₁ p₂ (t.1, t.2 - 1)).1 :=
    ((groupEquiv p₁ p₂).summable_iff.mpr hs).congr fun t => by
      rw [← hpush]
      rfl
  have key (h : Pinned p₁ × Pinned p₂) : ∑' n : ℤ,
      (blockTerm K b w (groupEquiv p₁ p₂ (h, n)).1 -
        blockTerm K b w (groupEquiv p₁ p₂ (h, n - 1)).1) =
      blockTerm K (fun i => b (.inl i)) (w + ∑ j, b (.inr j)) h.1.1 *
        blockTerm K (fun j => b (.inr j)) w h.2.1 :=
    tsum_int_sub (a := fun n => blockTerm K b w (groupEquiv p₁ p₂ (h, n)).1) (hs'.prod_factor h)
      (tendsto_const_nhds.congr' ((eventually_factor p₁ p₂ c₁ c₂ K h).mono fun n hn => hn.symm))
      (tendsto_front p₁ p₂ hb hcrit h0 hJ K h)
  have t₁ := (tendsto_blockSum p₁ (fun i => hb (.inl i)) c₁ s₁).1 K
  have t₂ := (tendsto_blockSum p₂ (fun j => hb (.inr j)) c₂ s₂).1 K
  rw [← (groupEquiv p₁ p₂).tsum_eq, tsum_congr fun t : (Pinned p₁ × Pinned p₂) × ℤ => by
      rw [show (groupEquiv p₁ p₂) t = groupEquiv p₁ p₂ (t.1, t.2) from rfl, hpush],
    hs'.tsum_prod, tsum_congr key]
  exact (t₁.tsum_mul_tsum t₂ (t₁.mul_of_nonneg t₂ (fun _ => blockTerm_nonneg _ _ _ _)
    fun _ => blockTerm_nonneg _ _ _ _)).symm

/-- **The pole of the density at a wall.** -/
theorem exists_wall_series (p₁ : I₁) (p₂ : I₂) {b : I₁ ⊕ I₂ → V} (hb : ∀ i, b i ≠ 0) (w : V)
    {e : Fin 2 → V} (he : Orthonormal ℝ e)
    (hcrit : ∀ x, subsetExponent b (w + frameShift e x) univ = 0) {x₀ : ℝ × ℝ}
    (hJ : ∀ J : Finset (I₁ ⊕ I₂), J.Nonempty → J ≠ univ → J ≠ backSet I₁ I₂ →
      subsetExponent b (w + frameShift e x₀) J < 0)
    (h0 : subsetExponent b (w + frameShift e x₀) (backSet I₁ I₂) = 0) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x₀.1, x₀.2) ∧ ∀ᶠ x : ℝ × ℝ in 𝓝 x₀,
      (subsetExponent b (w + frameShift e x) (backSet I₁ I₂) < 0 → G (x.1, x.2) =
        (((1 - Real.exp (subsetExponent b (w + frameShift e x) (backSet I₁ I₂))) *
          blockDensity (Sum.inl p₁) b (w + frameShift e x) : ℝ) : ℂ)) ∧
      (subsetExponent b (w + frameShift e x) (backSet I₁ I₂) = 0 → G (x.1, x.2) =
        ((blockDensity p₁ (fun i => b (.inl i)) (w + frameShift e x + ∑ j, b (.inr j)) *
          blockDensity p₂ (fun j => b (.inr j)) (w + frameShift e x) : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, h⟩ := exists_selected_series (Sum.inl p₁) hb w he hcrit (backSet I₁ I₂) hJ
    fun _ _ => h0.le
  obtain ⟨a₁, v₁⟩ := h (closeSet p₁ (-1)) fun t ht => closeSet_near p₁ le_rfl ht
  obtain ⟨a₂, v₂⟩ := h (closeSet p₁ 0) fun t ht => closeSet_near p₁ (by norm_num) ht
  set B := ∑ j, b (.inr j) with hB
  let E : ℂ × ℂ → ℂ := fun z => (subsetExponent b w (backSet I₁ I₂) : ℂ) +
    2 * (z.1 * (⟪e 0, B⟫ : ℝ) + z.2 * (⟪e 1, B⟫ : ℝ))
  have hE (x y : ℝ) : E (x, y) =
      (subsetExponent b (w + frameShift e (x, y)) (backSet I₁ I₂) : ℂ) := by
    simp only [E]
    rw [subsetExponent_backSet, subsetExponent_backSet, subsetExponent, subsetExponent,
      inner_add_left, frameShift, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    push_cast
    ring
  have hEa : AnalyticAt ℂ E (x₀.1, x₀.2) := analyticAt_const.add (analyticAt_const.mul
    ((analyticAt_fst.mul analyticAt_const).add (analyticAt_snd.mul analyticAt_const)))
  refine ⟨fun z => selectedSeries (Sum.inl p₁) (closeSet p₁ (-1)) b w e z - Complex.exp (E z) *
    selectedSeries (Sum.inl p₁) (closeSet p₁ 0) b w e z, a₁.sub (hEa.cexp.mul a₂), ?_⟩
  have hopen : ∀ᶠ x in 𝓝 x₀, ∀ J : Finset (I₁ ⊕ I₂), J.Nonempty → J ≠ univ →
      J ≠ backSet I₁ I₂ → subsetExponent b (w + frameShift e x) J < 0 := by
    refine eventually_all.mpr fun J => ?_
    by_cases h' : J.Nonempty ∧ J ≠ univ ∧ J ≠ backSet I₁ I₂
    · filter_upwards [((continuous_subsetExponent b w e J).continuousAt
        (x := x₀)).eventually_lt_const (hJ J h'.1 h'.2.1 h'.2.2)] with x hx _ _ _
      exact hx
    · exact Eventually.of_forall fun x b₁ b₂ b₃ => absurd ⟨b₁, b₂, b₃⟩ h'
  filter_upwards [hopen, Metric.closedBall_mem_nhds x₀ hδ] with x hx hxδ
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hxδ
  obtain ⟨s₁, e₁⟩ := v₁ x.1 x.2 hxδ.1 hxδ.2
  obtain ⟨s₂, e₂⟩ := v₂ x.1 x.2 hxδ.1 hxδ.2
  obtain ⟨s₃, e₃⟩ := tsum_shiftedStep p₁ (hcrit x) s₁ s₂
  have hG : selectedSeries (Sum.inl p₁) (closeSet p₁ (-1)) b w e (x.1, x.2) -
      Complex.exp (E (x.1, x.2)) *
        selectedSeries (Sum.inl p₁) (closeSet p₁ 0) b w e (x.1, x.2) =
      ((∑' t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂),
        shiftedStep b (w + frameShift e x) t.1 t.2.1 : ℝ) : ℂ) := by
    rw [e₁, e₂, hE, e₃]
    push_cast
    rfl
  refine ⟨fun hneg => ?_, fun hzero => ?_⟩
  · have hstrict : IsStrict b (w + frameShift e x) := fun J b₁ b₂ => by
      by_cases h' : J = backSet I₁ I₂
      · rw [h']
        exact hneg
      · exact hx J b₁ b₂ h'
    obtain ⟨s₄, e₄⟩ := summable_step (Sum.inl p₁) hb w he hcrit hstrict
    let ψ : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂) ≃ ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂) :=
      (Equiv.refl ℕ).prodCongr (pushEquiv p₁ (-1))
    have s₅ := (ψ.summable_iff.mpr s₄).mul_left
      (Real.exp (subsetExponent b (w + frameShift e x) (backSet I₁ I₂)))
    have e₅ : ∑' t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂),
        shiftedStep b (w + frameShift e x) t.1 t.2.1 =
        blockDensity (Sum.inl p₁) b (w + frameShift e x) -
          Real.exp (subsetExponent b (w + frameShift e x) (backSet I₁ I₂)) *
            blockDensity (Sum.inl p₁) b (w + frameShift e x) := by
      refine (s₄.tsum_sub s₅).trans ?_
      rw [e₄, tsum_mul_left]
      congr 2
      exact (ψ.tsum_eq fun t : ℕ × Pinned (Sum.inl p₁ : I₁ ⊕ I₂) =>
        signedStep b (w + frameShift e x) t.1 t.2.1).trans e₄
    refine hG.trans ?_
    rw [e₅]
    congr 1
    ring
  · refine hG.trans (congrArg _ ?_)
    obtain ⟨⟨c₁, r₁⟩, c₂, r₂⟩ := wall_strict (hcrit x) hzero hx
    obtain ⟨f₁, f₂⟩ := tendsto_sum_steps s₃
    refine tendsto_nhds_unique f₂ (((tendsto_blockSum p₁ (fun i => hb (.inl i)) c₁ r₁).2.mul
      (tendsto_blockSum p₂ (fun j => hb (.inr j)) c₂ r₂).2).congr fun K => ?_)
    have h3 (g : Pinned (Sum.inl p₁ : I₁ ⊕ I₂)) :
        ∑ k ∈ range (K + 1), shiftedStep b (w + frameShift e x) k g.1 =
          blockTerm K b (w + frameShift e x) g.1 -
            blockTerm K b (w + frameShift e x) (pushBack (-1) g.1) := by
      simp only [shiftedStep, hzero, Real.exp_zero, one_mul]
      rw [sum_sub_distrib]
      exact congrArg₂ (· - ·) (sum_step (hcrit x) g.1 K) (sum_step (hcrit x) _ K)
    rw [tsum_congr h3]
    exact (tsum_blockTerm_sub p₁ p₂ hb (hcrit x) hzero hx K ((f₁ K).congr h3)).symm

end HearingTetrahedra.LowContactFormula
