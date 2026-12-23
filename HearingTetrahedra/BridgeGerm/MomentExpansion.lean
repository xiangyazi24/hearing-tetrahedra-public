import HearingTetrahedra.BridgeGerm.OrderExpansion

/-!
# The complete expansion of the moments

The sum over one order is the sum over good gap vectors, grouped by configurations, and an exponentially
small remainder.  Summing over the orders and replacing the moment by its cyclic form gives an expansion of
the normalized moment in the mesh on all dyadic ranges, through every order.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- A sum of exponentially small terms over gap vectors is smaller than the powers of the mesh. -/
theorem exists_small_sum (a : Fin (n + 1) → V) (J : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (σ : Equiv.Perm (Fin n)) (R : ℝ) (m N : ℕ)
      (s : Finset (Fin (n + 1) → ℕ)), InBlock J m N → s ⊆ gapSet σ N →
        (∀ g ∈ s, gapTerm a σ R m N g ≤ C * Real.exp (-(c * (m : ℝ) ^ 2))) →
          |mesh N ^ n * ∑ g ∈ s, gapTerm a σ R m N g| ≤ C' * mesh N ^ (J + 1) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_tail_le J n hc
  refine ⟨C * C₁, by positivity, fun σ R m N s hN hs h => ?_⟩
  have hx := mesh_nonneg N
  have hsum : 0 ≤ ∑ g ∈ s, gapTerm a σ R m N g := sum_nonneg fun g _ => gapTerm_nonneg R m N g
  rw [abs_of_nonneg (by positivity)]
  have hcard : (#s : ℝ) ≤ (N : ℝ) ^ n := by
    exact_mod_cast (card_le_card hs).trans (card_gapSet_le σ N)
  calc mesh N ^ n * ∑ g ∈ s, gapTerm a σ R m N g ≤ ∑ g ∈ s, gapTerm a σ R m N g :=
        mul_le_of_le_one_left hsum (pow_le_one₀ hx (mesh_le_one N))
    _ ≤ #s * (C * Real.exp (-(c * (m : ℝ) ^ 2))) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ h
    _ ≤ (N : ℝ) ^ n * (C * Real.exp (-(c * (m : ℝ) ^ 2))) := by gcongr
    _ = C * (Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ n) := by ring
    _ ≤ C * (C₁ * mesh N ^ (J + 1)) := mul_le_mul_of_nonneg_left (h1 m N hN) hC
    _ = _ := by ring

/-- A length bounds every number whose product with the mesh is at most one. -/
theorem le_of_mul_mesh_le {N : ℕ} (hN : 0 < N) {y : ℝ} (h : y * mesh N ≤ 1) : y ≤ N := by
  have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hr0 : 0 < √(N : ℝ) := zero_lt_one.trans_le hr1
  have h1 : y ≤ √(N : ℝ) := by
    rwa [mesh, ← div_eq_mul_inv, div_le_one hr0] at h
  refine h1.trans ?_
  calc √(N : ℝ) ≤ √(N : ℝ) * √N := le_mul_of_one_le_right hr0.le hr1
    _ = N := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- **The expansion for an order of maximal radius.** -/
theorem exists_blockApprox_maximal (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (J : ℕ) :
    ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, BlockApprox J m (Λ m) fun N =>
      mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, 0 < B.weight k := by
    by_contra h
    push Not at h
    have h1 := sum_nonpos fun k (_ : k ∈ univ) => h k
    rw [B.weight_sum] at h1
    linarith
  obtain ⟨Λ, m₁, hΛ, h1⟩ := exists_blockApprox_goodFibre ha hb B hk J
  obtain ⟨C, hC, h2⟩ := exists_gapTerm_le ha
  obtain ⟨c, hc, h3⟩ := exists_not_good_le ha hb B k
  obtain ⟨C', hC', h4⟩ := exists_small_sum a J hC hc
  obtain ⟨m₂, h5⟩ := exists_isLarge B J
  let T : ℕ → Finset (Fin (n + 1) → ℕ) := fun m => Fintype.piFinset fun _ => range (m ^ 2 + 2)
  refine ⟨fun m => ((m : ℝ) ^ 2 + 2) ^ (n + 1) * Λ m + C', max 2 (max m₁ m₂),
    ((((moderate_id.pow 2).add (moderate_const 2)).pow _).mul hΛ).add (moderate_const C'),
    fun m hm => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have h6 := blockApprox_sum (T m) fun c hc => h1 m
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm) c fun l => by
      have := mem_range.mp (Fintype.mem_piFinset.mp hc l)
      omega
  have hcard : ∑ _c ∈ T m, Λ m = ((m : ℝ) ^ 2 + 2) ^ (n + 1) * Λ m := by
    rw [sum_const, nsmul_eq_mul, Fintype.card_piFinset, prod_const, card_range, card_univ,
      Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at h6
  refine h6.of_close hC' fun N hN => ?_
  have hL := h5 m (((le_max_right _ _).trans (le_max_right _ _)).trans hm) N hN
  have hgood : ∑ c ∈ T m, mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      mesh N ^ n * ∑ g ∈ (gapSet σ N).filter (IsGood B k m N), gapTerm a σ B.radius m N g := by
    rw [← mul_sum]
    congr 1
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := (gapSet σ N).filter (IsGood B k m N))
      (g := truncate (m ^ 2)) (t := T m) (fun g _ => Fintype.mem_piFinset.mpr fun l =>
        mem_range.mpr (by rw [truncate]; omega)) fun g => gapTerm a σ B.radius m N g)
    refine sum_congr rfl fun c _ => sum_congr ?_ fun _ _ => rfl
    ext g
    simp [goodFibre, and_assoc]
  rw [hgood, ← sum_filter_add_sum_filter_not (gapSet σ N) (IsGood B k m N), mul_add,
    add_sub_cancel_left]
  refine h4 σ B.radius m N _ hN (filter_subset _ _) fun g hg => ?_
  obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
  refine (h2 σ B k B.radius m N hL.pos g hg1).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [sub_self, mul_zero, zero_sub, Real.exp_le_exp, neg_le_neg_iff]
  exact h3 m N hm2 hL g hg2

/-- **The expansion for one order.** -/
theorem exists_blockApprox_order (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ} (hR : B.radius ≤ R)
    (J : ℕ) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀, BlockApprox J m (Λ m) fun N =>
      mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g := by
  rcases hR.eq_or_lt with rfl | hR
  · exact exists_blockApprox_maximal ha hb B J
  have hc : 0 < R ^ 2 - B.radius ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hR B.radius_nonneg two_ne_zero)
  obtain ⟨C, hC, h2⟩ := exists_gapTerm_le ha
  obtain ⟨C', hC', h4⟩ := exists_small_sum a J hC hc
  obtain ⟨m₀, h5⟩ := (moderate_id.pow 2).eventually_mesh_le J one_pos
  refine ⟨fun _ => |0| + C', m₀, moderate_const _, fun m hm =>
    (blockApprox_const J m 0).of_close hC' fun N hN => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  rw [sub_zero]
  refine h4 σ R m N _ hN (Finset.Subset.refl _) fun g hg => ?_
  refine (h2 σ B 0 R m N hN0 g hg).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Real.exp_le_exp]
  have h6 := h5 m hm N hN
  rw [abs_of_nonneg (by positivity)] at h6
  have h7 := mul_le_mul_of_nonneg_left (le_of_mul_mesh_le hN0 h6) hc.le
  have h8 : 0 ≤ ∑ l, (g l : ℝ) * B.slack l :=
    sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)
  have h9 := sq_nonneg ‖cutDisplacement B 0 N g‖
  linarith

/-- The normalized exponential moment of the sum of the maxima. -/
def normalizedMoment (a : Fin (n + 1) → V) (R : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(N * R ^ 2)) *
    (∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V).toReal /
      (N * √N ^ n)

/-- Two finite quantities that agree up to a finite error. -/
theorem abs_toReal_sub_le {x y e : ℝ≥0∞} (hy : y ≠ ⊤) (he : e ≠ ⊤) (h1 : x ≤ y + e)
    (h2 : y ≤ x + e) : |x.toReal - y.toReal| ≤ e.toReal := by
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hy, he⟩) h1
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy, he⟩) h1
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, he⟩) h2
  rw [ENNReal.toReal_add hy he] at h3
  rw [ENNReal.toReal_add hx he] at h4
  rw [abs_le]
  constructor <;> linarith

/-- The cyclic sum in terms of orders and gaps. -/
theorem cyclic_sum_eq (ha : ∑ i, a i = 0) (R : ℝ) {m N : ℕ} (hN : 0 < N)
    (hfin : ∀ t : Fin (n + 1) → ℕ, (∀ i, t i < N) → cyclicTerm N (m ^ 2) a t ≠ ⊤) :
    Real.exp (-(N * R ^ 2)) *
      (∑ t : Fin (n + 1) → Fin N, cyclicTerm N (m ^ 2) a fun i => t i).toReal / (N * √N ^ n) =
        ∑ σ : Equiv.Perm (Fin n), mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
  have hf (σ : Equiv.Perm (Fin n)) (g) (hg : g ∈ gapSet σ N) :
      cyclicTerm N (m ^ 2) a (Fin.cons 0 (gapPlaces σ g)) ≠ ⊤ :=
    hfin _ fun i => Fin.cases hN ((sort_gapPlaces_iff σ (mem_gapSet.mp hg).1).mpr
      (mem_gapSet.mp hg).2).2 i
  rw [sum_anchors_eq_gaps (cyclicTerm N (m ^ 2) a) fun s hs u hu => cyclicTerm_turn hs ha hu,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun σ _ => ENNReal.sum_ne_top.mpr fun g hg => hf σ g hg]
  simp only [gapTerm, ← mul_sum]
  rw [sum_congr rfl fun σ _ => ENNReal.toReal_sum fun g hg => hf σ g hg, mesh, inv_pow]
  field_simp

/-- **Local expansions of the normalized moment.** -/
theorem locallyPolynomial_normalizedMoment (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (J : ℕ) : LocallyPolynomial (normalizedMoment a R) J := by
  classical
  borelize V
  choose Λ m₀ hΛ h1 using fun σ => exists_blockApprox_order ha hb (B σ) (hR σ) J
  obtain ⟨C, c, hC, hc, h2⟩ := exists_cyclic_error a ha0
  obtain ⟨D, hD, h3⟩ := exists_lintegral_prod_cell_le a
  obtain ⟨C₁, hC₁, h4⟩ := exists_tail_le J (n + 4) hc
  obtain ⟨m₁, h5⟩ := ((moderate_const 4).mul (moderate_id.pow 2)).eventually_mesh_le J one_pos
  refine locallyPolynomial_of_blockApprox (m₀ := max 1 (max m₁ (univ.sup m₀)))
    (Λ := fun m => ∑ σ, Λ σ m + C.toReal * C₁)
    ((moderate_sum _ fun σ _ => hΛ σ).add (moderate_const _)) fun m hm => ?_
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  refine (blockApprox_sum univ fun σ _ => h1 σ m ((Finset.le_sup (mem_univ σ)).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans hm))).of_close (by positivity)
      fun N hN => ?_
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h4K : 4 * m ^ 2 ≤ N := by
    have h6 := h5 m (((le_max_left _ _).trans (le_max_right _ _)).trans hm) N hN
    rw [abs_of_nonneg (by positivity)] at h6
    have h7 := le_of_mul_mesh_le hN0 h6
    exact_mod_cast h7
  have hfin (t : Fin (n + 1) → ℕ) (ht : ∀ i, t i < N) : cyclicTerm N (m ^ 2) a t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
      ((lintegral_mono fun ω => Finset.prod_le_prod' fun i _ => cyclicRecord_le _ _ _ _).trans
        (h3 N t ht))
  have h6 := h2 N (m ^ 2) (N * R ^ 2) (pow_pos hm1 2) h4K fun s hs => rate_le ha B hR hs
  have hE : C * N ^ (Fintype.card (Fin (n + 1)) + 3) *
      ENNReal.ofReal (Real.exp (N * R ^ 2 - c * (m ^ 2 : ℕ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      ENNReal.ofReal_ne_top
  have h7 := abs_toReal_sub_le (ENNReal.sum_ne_top.mpr fun t _ => hfin _ fun i => (t i).2) hE
    h6.1 h6.2
  rw [← cyclic_sum_eq ha R hN0 hfin, normalizedMoment, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hr1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN0)
  have hden : 1 ≤ (N : ℝ) * √N ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN0) (one_le_pow₀ hr1)
  rw [abs_of_pos (zero_lt_one.trans_le hden)]
  refine (div_le_self (by positivity) hden).trans
    ((mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Fintype.card_fin]
  have h8 : Real.exp (-(N * R ^ 2)) * (C.toReal * (N : ℝ) ^ (n + 1 + 3) *
      Real.exp (N * R ^ 2 - c * (m ^ 2 : ℕ))) =
        C.toReal * (Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ (n + 4)) := by
    rw [show -(c * (m : ℝ) ^ 2) = -(N * R ^ 2) + (N * R ^ 2 - c * (m ^ 2 : ℕ)) by push_cast; ring,
      Real.exp_add]
    ring
  rw [h8, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h4 m N hN) ENNReal.toReal_nonneg

/-- **The complete expansion of the normalized moment.** -/
theorem exists_moment_readings (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) : ∃ c : ℕ → ℝ, ∀ j,
      Tendsto (BridgeCoefficient.residual (fun k => normalizedMoment a R (k + 1)) c j) atTop
        (𝓝 (c j)) :=
  exists_complete_readings fun J => locallyPolynomial_normalizedMoment ha ha0 hb B hR J

end HearingTetrahedra.BridgeGerm
