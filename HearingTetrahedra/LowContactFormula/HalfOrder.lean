import HearingTetrahedra.LowContactFormula.EvenPart
import HearingTetrahedra.LowContactFormula.HalfConfig
import HearingTetrahedra.LowContactFormula.OrderCompanion
import HearingTetrahedra.LowContactFormula.OrderError

/-!
# An order with one contact of weight zero

If exactly one point of weight zero is on the sphere, the odd part of the order in the mesh is half
of the sum over the configurations with a long gap at that point.
-/

noncomputable section

open Finset MeasureTheory Module Filter
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm InsertionGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {d : ℕ}

/-- Series with two transverse directions are even. -/
theorem offParity_orderSeries (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) {G : ℕ → Finset (Fin (n + 1) → ℕ)} (hG : Truncated G) {e : Fin 2 → V}
    (he : Orthonormal ℝ e) (κ : ℝ) : OffParity 1 fun m N =>
      mesh N ^ 2 * (κ * (orderSeries B k e G m ((mesh N ^ 2 : ℝ) : ℂ)).re) := by
  obtain ⟨D, hD, h1⟩ := exists_configShift_le B k
  obtain ⟨C, hC, h2⟩ := exists_orderSeries_bound B k hG he fun m c hc => h1 m c (hG m c hc)
  have hX : Moderate fun m : ℕ => ((m : ℝ) ^ 2 + 2) ^ (n + 1) :=
    ((moderate_id.pow 2).add (moderate_const 2)).pow _
  have h3 := offParity_holomorphic (Φ := fun m t => (κ : ℂ) * orderSeries B k e G m t)
    (M := fun m => |κ| * (((m : ℝ) ^ 2 + 2) ^ (n + 1) * C)) (discRadius_pos n D)
    (moderate_inv_discRadius n D) ((moderate_const _).mul (hX.mul (moderate_const _)))
    (fun m => by positivity) fun m => ⟨(h2 m).1.const_mul _, fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((h2 m).2 t ht) (abs_nonneg _)⟩
  simpa only [Complex.re_ofReal_mul] using h3

/-- The mean deviations of the configurations with a long gap of weight zero are even. -/
theorem offParity_longDeviation (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k l₀ : Fin (n + 1)) {e₀ e₁ : V} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (κ : ℝ) : OffParity 1 fun m N => ∑ c ∈ longConfigs B l₀ m,
      Real.exp (-∑ l, c l * B.slack l) * (κ * longDeviation B k e₀ e₁ ℓ m c (mesh N)) := by
  classical
  intro J
  obtain ⟨D, hD, h1⟩ := exists_configShift_le B k
  obtain ⟨C, q, hC, h2⟩ := exists_deviationMean_even a (cutDrift B k) he₀ he₁ hℓ
    (D := D + D / ℓ) (by positivity) J
  have hP := moderate_shortLength n
  obtain ⟨m₁, h3⟩ := hP.eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨m₂, h4⟩ := (moderate_const (2 * ℓ)).eventually_mesh_le J one_pos
  refine ⟨fun m => ((m : ℝ) ^ 2 + 2) ^ (n + 1) *
      (|κ| * (C * (1 + ((shortLength n (m ^ 2) : ℕ) : ℝ)) ^ q)),
    (((moderate_id.pow 2).add (moderate_const 2)).pow _).mul ((moderate_const _).mul
      ((moderate_const C).mul (((moderate_const 1).add hP).pow q))), ?_⟩
  filter_upwards [eventually_ge_atTop m₁, eventually_ge_atTop m₂] with m hm1 hm2
  set P := shortLength n (m ^ 2) with hPdef
  have hP0 : 0 < P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hmP : (m : ℝ) ^ 2 + 1 ≤ P := by
    rw [hPdef, shortLength]
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (m : ℝ)]
  have hinner {e : V} (he : ‖e‖ = 1) {c : Fin (n + 1) → ℕ} (hc : ∀ l, c l ≤ m ^ 2 + 1) :
      |⟪configShift B k c, e⟫| ≤ D * P := by
    have h := abs_real_inner_le_norm (configShift B k c) e
    rw [he, mul_one] at h
    exact h.trans ((h1 m c hc).trans (mul_le_mul_of_nonneg_left hmP hD))
  have hDℓ : 0 ≤ D / ℓ := by positivity
  have h5 (c : Fin (n + 1) → ℕ) (hc : c ∈ longConfigs B l₀ m) := by
    have ht := truncated_longConfigs B l₀ m c hc
    refine h2 (m ^ 2) P (configPlaces σ k m c) ⟪configShift B k c, e₀⟫
      (⟪configShift B k c, e₁⟫ / ℓ) hP0 ((hinner he₀ ht).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) ?_
    rw [abs_div, abs_of_pos hℓ]
    refine (div_le_div_of_nonneg_right (hinner he₁ ht) hℓ.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  choose! p hp h6 using h5
  let w : (Fin (n + 1) → ℕ) → ℝ := fun c => Real.exp (-∑ l, c l * B.slack l)
  have hw (c) : 0 ≤ w c ∧ w c ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)))⟩
  refine ⟨fun j => ∑ c ∈ longConfigs B l₀ m, w c * (κ * p c j), fun j hj => ?_, fun N hN => ?_⟩
  · exact sum_eq_zero fun c hc => by rw [hp c hc j (by omega), mul_zero, mul_zero]
  · have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
    have hx := mesh_pos hN0
    have e1 := h3 m hm1 N hN
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at e1
    have e2 := h4 m hm2 N hN
    rw [abs_of_pos (by positivity)] at e2
    have h7 : ∑ j ∈ range (J + 1), (∑ c ∈ longConfigs B l₀ m, w c * (κ * p c j)) * mesh N ^ j =
        ∑ c ∈ longConfigs B l₀ m, w c * (κ * ∑ j ∈ range (J + 1), p c j * mesh N ^ j) := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h7, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (|κ| *
      (C * (1 + (P : ℝ)) ^ q * mesh N ^ (J + 1))) fun c hc => ?_).trans ?_)
    · rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (hw c).1, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hw c).2).trans
        (mul_le_mul_of_nonneg_left (h6 c hc (mesh N) ⟨hx, mesh_le_one N⟩ e1 e2) (abs_nonneg _))
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right ((truncated_longConfigs B l₀).card_le m)
        (by positivity)).trans (le_of_eq ?_)
      ring

/-- The even part of an order with one contact of weight zero. -/
def evenPart (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k l₀ : Fin (n + 1))
    (e₀ e₁ : V) (ℓ κ : ℝ) (m N : ℕ) : ℝ :=
  mesh N ^ 2 * (κ * (orderSeries B k ![e₁, e₀] (configs B) m ((mesh N ^ 2 : ℝ) : ℂ)).re) +
    ∑ c ∈ longConfigs B l₀ m,
      Real.exp (-∑ l, c l * B.slack l) * (κ * longDeviation B k e₀ e₁ ℓ m c (mesh N))

/-- The even part of an order has only coefficients of the parity opposite to one. -/
theorem offParity_evenPart (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k l₀ : Fin (n + 1)) {e₀ e₁ : V} (he : Orthonormal ℝ ![e₁, e₀]) {ℓ : ℝ} (hℓ : 0 < ℓ) (κ : ℝ) :
    OffParity 1 (evenPart B k l₀ e₀ e₁ ℓ κ) :=
  (offParity_orderSeries B k (truncated_configs B) he κ).add
    (offParity_longDeviation B k l₀ (he.1 1) (he.1 0) hℓ κ)

/-- **An order with one contact of weight zero.** -/
theorem exists_half_order_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k l₀ : Fin (n + 1)}
    (hk : 0 < B.weight k) (hkl : l₀ ≠ k) (hw : B.weight l₀ = 0) (hs : B.slack l₀ = 0)
    (hs' : ∀ l, B.weight l = 0 → l ≠ l₀ → 0 < B.slack l) {e₀ e₁ : V}
    (he₁ : ‖e₁‖ = 1) {κ C c b₀ ℓ : ℝ} (F : FreeFrame B k d ![e₁, e₀] κ C c b₀)
    (h₀ : ⟪cutDirection a σ k l₀, e₀⟫ = 0) (h₁ : ⟪cutDirection a σ k l₀, e₁⟫ = ℓ) (hℓ : 0 < ℓ)
    (J : ℕ) : ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g -
        mesh N ^ 1 * (κ * (√Real.pi / (2 * ℓ)) *
          (orderSeries B k ![e₀] (longConfigs B l₀) m ((mesh N ^ 2 : ℝ) : ℂ)).re) -
            evenPart B k l₀ e₀ e₁ ℓ κ m N| ≤ Λ m * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C₁, m₁, hC₁, h1⟩ := exists_goodFibre_error ha hb B k J
  obtain ⟨m₂, h2⟩ := exists_isConfig B hk J
  obtain ⟨Λ, hΛ, h3⟩ := exists_config_error ha hb B hk F J
  obtain ⟨C₂, hC₂, h4⟩ := exists_long_error ha hb B hk hkl hw hs he₁ F h₀ h₁ hℓ J
  refine ⟨fun m => C₁ + (Λ m + ((m : ℝ) ^ 2 + 2) ^ (n + 1) * C₂), (moderate_const _).add
    (hΛ.add ((((moderate_id.pow 2).add (moderate_const 2)).pow _).mul (moderate_const _))), ?_⟩
  filter_upwards [eventually_ge_atTop m₁, eventually_ge_atTop m₂, h3, h4] with m hm1 hm2 h3 h4 N hN
  let f : (Fin (n + 1) → ℕ) → ℝ := fun c => mesh N ^ n * ∑ g ∈ goodFibre B k m N c,
    gapTerm a σ B.radius m N g
  have hsub {G : ℕ → Finset (Fin (n + 1) → ℕ)} (hG : Truncated G) :
      G m ⊆ Fintype.piFinset fun _ : Fin (n + 1) => range (m ^ 2 + 2) :=
    fun c' hc' => Fintype.mem_piFinset.mpr fun l => mem_range.mpr (by
      have := hG m c' hc' l
      omega)
  have hdisj : Disjoint (configs B m) (longConfigs B l₀ m) := by
    refine disjoint_left.mpr fun c' h h' => ?_
    have e1 := ((mem_configs.mp h).2 l₀).resolve_right fun h => h.1.ne' hw
    have e2 := ((mem_longConfigs.mp h').2 l₀).resolve_left fun h => h.1.2 rfl
    omega
  have hempty : ∀ c' ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (m ^ 2 + 2),
      c' ∉ configs B m ∪ longConfigs B l₀ m → f c' = 0 := by
    intro c' _ hc'
    rw [mem_union, not_or] at hc'
    have h : goodFibre B k m N c' = ∅ := by
      by_contra h
      have hconf := h2 m hm2 N hN c' h
      have hval (l) (hl : l ≠ l₀) : (B.weight l = 0 ∧ c' l ≤ m ^ 2) ∨
          (0 < B.weight l ∧ c' l = m ^ 2 + 1) := by
        by_cases hl' : l = k
        · exact Or.inr ⟨hl' ▸ hk, hl' ▸ hconf.2.1⟩
        · exact (hconf.2.2 l hl').imp id fun h =>
            ⟨B.weight_pos fun h' => (hs' l h' hl).ne' h.1, h.2⟩
      rcases hconf.2.2 l₀ hkl with h5 | h5
      · refine hc'.1 (mem_configs.mpr ⟨hconf.1, fun l => ?_⟩)
        by_cases hl : l = l₀
        · exact Or.inl (hl ▸ h5)
        · exact hval l hl
      · refine hc'.2 (mem_longConfigs.mpr ⟨hconf.1, fun l => ?_⟩)
        by_cases hl : l = l₀
        · exact Or.inr ⟨Or.inr hl, hl ▸ h5.2⟩
        · exact (hval l hl).imp (fun h => ⟨⟨h.1, hl⟩, h.2⟩) fun h => ⟨Or.inl h.1, h.2⟩
    simp only [f]
    rw [h, sum_empty, mul_zero]
  have h24 := h1 m hm1 N hN
  have hsum := sum_subset (union_subset (hsub (truncated_configs B))
    (hsub (truncated_longConfigs B l₀))) hempty
  rw [sum_union hdisj] at hsum
  change |_ - ∑ c ∈ _, f c| ≤ _ at h24
  rw [← hsum] at h24
  have h25 : |∑ c' ∈ longConfigs B l₀ m, f c' -
      (mesh N ^ 1 * (κ * (√Real.pi / (2 * ℓ)) *
        (orderSeries B k ![e₀] (longConfigs B l₀) m ((mesh N ^ 2 : ℝ) : ℂ)).re) +
          ∑ c ∈ longConfigs B l₀ m, Real.exp (-∑ l, c l * B.slack l) *
            (κ * longDeviation B k e₀ e₁ ℓ m c (mesh N)))| ≤
        ((m : ℝ) ^ 2 + 2) ^ (n + 1) * C₂ * mesh N ^ (J + 1) := by
    rw [orderSeries, Complex.re_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C₂ * mesh N ^ (J + 1))
      fun c' hc' => ?_).trans ?_)
    · have h26 := h4 N hN c' hc'
      refine (le_of_eq (congrArg (fun z => |f c' - z|) ?_)).trans h26
      rw [Complex.re_ofReal_mul]
      ring
    · rw [nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((truncated_longConfigs B l₀).card_le m)
        (mul_nonneg hC₂ (pow_nonneg (mesh_nonneg N) _))
  have h26 := h3 N hN
  change |∑ c ∈ configs B m, f c - _| ≤ _ at h26
  rw [evenPart, add_mul, add_mul]
  rw [abs_le] at h24 h25 h26 ⊢
  constructor <;> linarith [h24.1, h24.2, h25.1, h25.2, h26.1, h26.2]

end HearingTetrahedra.LowContactFormula
