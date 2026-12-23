import HearingTetrahedra.LowContactFormula.OrderReduction

/-!
# The error of the reduction of one order

Summed over the free gaps, every configuration follows its series up to every power of the mesh.
If no gap of weight zero has slack zero, these configurations give the whole order.
-/

noncomputable section

open Finset MeasureTheory Module Filter
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {r d : ℕ}

/-- **The configurations whose gaps of weight zero are short.** -/
theorem exists_config_error (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k : Fin (n + 1)}
    (hk : 0 < B.weight k) {e : Fin r → V}
    {κ C c b₀ : ℝ} (F : FreeFrame B k d e κ C c b₀) (J : ℕ) :
    ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |∑ c ∈ configs B m, mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g -
        mesh N ^ r * (κ * (orderSeries B k e (configs B) m ((mesh N ^ 2 : ℝ) : ℂ)).re)| ≤
          Λ m * mesh N ^ (J + 1) := by
  classical
  obtain ⟨m₂, h2⟩ := exists_isLarge B J
  obtain ⟨C₂, hC₂, h3⟩ := exists_box_error F.law F.finrank_eq a (cutDrift B k)
  obtain ⟨δ, hδ, h4⟩ := exists_displacement_bound (σ := σ) ha hb k
  obtain ⟨D, hD, h5⟩ := exists_configShift_le B k
  have hP : Moderate fun m : ℕ => ((shortLength n (m ^ 2) : ℕ) : ℝ) := by
    refine ((moderate_const ((n : ℝ) + 1)).mul ((moderate_id.pow 2).add (moderate_const 1))).mono
      fun m => le_of_eq ?_
    rw [shortLength, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    rfl
  obtain ⟨m₃, h6⟩ := hP.eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨m₄, h7⟩ := (moderate_const 2).eventually_mesh_le J F.law.range_pos
  obtain ⟨m₅, h8⟩ := ((moderate_const D).mul ((moderate_id.pow 2).add
    (moderate_const 1))).eventually_mesh_le J one_pos
  obtain ⟨m₆, h9⟩ := (moderate_id.pow 2).eventually_mesh_le J one_pos
  have hc := F.law.rate_pos
  set γ := min (c / 2) (δ ^ 2 / 16) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  obtain ⟨C₃, hC₃, h10⟩ := exists_tail_le J 0 hγ0
  obtain ⟨m₇, hm₇⟩ : ∃ m₇ : ℕ, 2 / δ ≤ m₇ := exists_nat_ge _
  refine ⟨fun m => ((m : ℝ) ^ 2 + 1) ^ (n + 1) * (C₂ * 2 * C₃),
    (((moderate_id.pow 2).add (moderate_const 1)).pow _).mul (moderate_const _), ?_⟩
  filter_upwards [eventually_ge_atTop m₂, eventually_ge_atTop m₃,
    eventually_ge_atTop m₄, eventually_ge_atTop m₅, eventually_ge_atTop m₆,
    eventually_ge_atTop m₇] with m hm2 hm3 hm4 hm5 hm6 hm7 N hN
  have hL := h2 m hm2 N hN
  have hx0 : 0 < mesh N := mesh_pos hL.pos
  have hx1 := mesh_le_one N
  have hxsq : mesh N ^ 2 ≤ mesh N := pow_le_of_le_one hx0.le hx1 two_ne_zero
  have hPpos : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hPN : ((shortLength n (m ^ 2) : ℕ) : ℝ) * mesh N ^ 2 ≤ 1 / 6 := by
    have h := h6 m hm3 N hN
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
    exact (mul_le_mul_of_nonneg_left hxsq (Nat.cast_nonneg _)).trans h
  have hbN : 2 * mesh N ^ 2 ≤ b₀ := by
    have h := h7 m hm4 N hN
    rw [abs_of_pos two_pos] at h
    linarith
  have hmN : (m : ℝ) ^ 2 ≤ N := by
    have h := h9 m hm6 N hN
    rw [abs_of_nonneg (sq_nonneg _)] at h
    exact le_of_mul_mesh_le hL.pos h
  have hδm : 1 ≤ δ * m / 2 := by
    have h : (m₇ : ℝ) ≤ m := by exact_mod_cast hm7
    have h' := (div_le_iff₀ hδ).mp (hm₇.trans h)
    linarith
  -- one configuration
  have hone (c' : Fin (n + 1) → ℕ) (hc' : c' ∈ configs B m) :
      |mesh N ^ n * ∑ g ∈ goodFibre B k m N c', gapTerm a σ B.radius m N g -
        mesh N ^ r * (κ * (Real.exp (-∑ l, c' l * B.slack l) *
          (configSeries e (m ^ 2) (shortLength n (m ^ 2)) a (configPlaces σ k m c') (cutDrift B k)
            (configShift B k c') ((mesh N ^ 2 : ℝ) : ℂ)).re))| ≤
              C₂ * 2 * C₃ * mesh N ^ (J + 1) := by
    obtain ⟨hadm, hval⟩ := mem_configs.mp hc'
    have hck : c' k = m ^ 2 + 1 := ((hval k).resolve_left fun h => hk.ne' h.1).2
    have hconf : IsConfig B k m c' := ⟨hadm, hck, fun l _ => (hval l).imp id
      fun h => ⟨B.slack_eq_zero h.1, h.2⟩⟩
    have hfree (l) : l ∈ freeGaps k m c' ↔ l ≠ k ∧ 0 < B.weight l := by
      rw [freeGaps, mem_filter, and_iff_right (mem_univ _)]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · exact ((hval l).resolve_left fun h' => by omega).1
      · exact ((hval l).resolve_left fun h' => h.ne' h'.1).2
    let E : Fin d ≃ freeGaps k m c' := F.gap.trans (Equiv.subtypeEquivRight fun l => (hfree l).symm)
    have hE (i) : (E i : Fin (n + 1)) = F.gap i := rfl
    let s : V := ∑ i, originShift B N (F.gap i) • cutDirection a σ k (F.gap i)
    let q : V := s + configShift B k c'
    let p : (Fin d → ℤ) → V := fun h => ∑ i, (h i : ℝ) • cutDirection a σ k (F.gap i)
    let S := configPlaces σ k m c'
    let P := shortLength n (m ^ 2)
    have hq : transverse e q = transverse e (configShift B k c') := by
      rw [transverse_add]
      have : transverse e s = 0 := by
        ext i
        simp only [transverse, s, inner_sum, real_inner_smul_right, F.perp, mul_zero,
          sum_const_zero]
        rfl
      rw [this, zero_add]
    have hpoint (h : Fin d → ℤ) : mesh N • (p h + s) =
        ∑ i, (mesh N * (h i + originShift B N (F.gap i))) • cutDirection a σ k (F.gap i) := by
      simp only [p, s]
      rw [← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_smul, smul_smul]
    have h11 := sum_goodFibre hN hL hk hconf E fun h =>
      configValue (m ^ 2) a S (cutDrift B k) P N (mesh N • (p h + q))
    have h12 : ∑ g ∈ goodFibre B k m N c', gapTerm a σ B.radius m N g =
        Real.exp (-∑ l, c' l * B.slack l) * ∑ h ∈ (freeBox B (fun i => (E i : Fin (n + 1))) J
            m).points
          N, configValue (m ^ 2) a S (cutDrift B k) P N (mesh N • (p h + q)) := by
      rw [← h11, mul_sum]
      refine sum_congr rfl fun g hg => ?_
      rw [gapTerm_eq_configValue (J := J) ha hL hk E hg, ← add_assoc, smul_add, hpoint]
      rfl
    set G := (freeBox B (fun i => (E i : Fin (n + 1))) J m).points N with hG
    have hout : ∀ h ∉ G, δ * m / 2 ≤ ‖mesh N • (p h + q)‖ := by
      intro h hh
      have h13 : ∃ i, (m : ℝ) < |mesh N * (h i + originShift B N (F.gap i))| := by
        by_contra hcon
        push Not at hcon
        refine hh ((mem_boxPoints hx0 _ _ _ _).mpr ⟨hcon, fun i hi => ?_⟩)
        exact absurd (mem_filter.mp hi).2 (F.gap i).2.2.ne'
      obtain ⟨i, hi⟩ := h13
      let y : Fin (n + 1) → ℝ := fun l => if hl : l ≠ k ∧ 0 < B.weight l then
        mesh N * (h (F.gap.symm ⟨l, hl⟩) + originShift B N l) else 0
      have hy (i : Fin d) : y (F.gap i) = mesh N * (h i + originShift B N (F.gap i)) := by
        simp only [y, dif_pos (F.gap i).2]
        rw [show (⟨(F.gap i : Fin (n + 1)), (F.gap i).2⟩ : {l // l ≠ k ∧ 0 < B.weight l}) =
          F.gap i from rfl, Equiv.symm_apply_apply]
      have h14 : ∑ l, y l • cutDirection a σ k l = mesh N • (p h + s) := by
        rw [hpoint]
        simp only [← hy]
        rw [F.gap.sum_comp fun l : {l // l ≠ k ∧ 0 < B.weight l} => y l • cutDirection a σ k l]
        rw [← sum_subtype (univ.filter fun l => l ≠ k ∧ 0 < B.weight l) (by simp)
          fun l => y l • cutDirection a σ k l, sum_filter]
        refine sum_congr rfl fun l _ => ?_
        split_ifs with hl
        · rfl
        · simp only [y, dif_neg hl, zero_smul]
      have h15 := h4 y (F.gap i) (F.gap i).2.1
      rw [h14, hy] at h15
      have h16 : ‖mesh N • configShift B k c'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hx0.le]
        have h := h8 m hm5 N hN
        rw [abs_of_nonneg (by positivity)] at h
        refine (mul_le_mul_of_nonneg_left (h5 m c' (truncated_configs B m c' hc')) hx0.le).trans ?_
        linarith
      have h17 : mesh N • (p h + s) = mesh N • (p h + q) - mesh N • configShift B k c' := by
        rw [← smul_sub]
        congr 1
        simp only [q]
        abel
      have h18 := norm_sub_le (mesh N • (p h + q)) (mesh N • configShift B k c')
      rw [← h17] at h18
      have h19 : δ * m ≤ δ * |mesh N * (h i + originShift B N (F.gap i))| :=
        mul_le_mul_of_nonneg_left hi.le hδ.le
      linarith
    have h20 := h3 (m ^ 2) P N S q (δ * m / 2) G hPpos hL.pos hPN hbN (by positivity) hout
    rw [configSeries_congr e (m ^ 2) P a S (cutDrift B k) hq] at h20
    set A := (configSeries e (m ^ 2) P a S (cutDrift B k) (configShift B k c')
      ((mesh N ^ 2 : ℝ) : ℂ)).re
    set W := ∑ h ∈ G, configValue (m ^ 2) a S (cutDrift B k) P N (mesh N • (p h + q))
    set w := Real.exp (-∑ l, c' l * B.slack l)
    have hw0 : 0 ≤ w := (Real.exp_pos _).le
    have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun l _ =>
      mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)))
    have hexp1 : Real.exp (-(c / 2 * N)) ≤ Real.exp (-(γ * (m : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact mul_le_mul (min_le_left _ _) hmN (sq_nonneg _) (by positivity)
    have hexp2 : Real.exp (-((δ * m / 2) ^ 2 / 4)) ≤ Real.exp (-(γ * (m : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (δ ^ 2 / 16)) (sq_nonneg (m : ℝ))
      calc γ * (m : ℝ) ^ 2 ≤ δ ^ 2 / 16 * (m : ℝ) ^ 2 := h
        _ = _ := by ring
    have h21 := h10 m N hN
    rw [pow_zero, mul_one] at h21
    have h22 : |mesh N ^ d * W - κ * A| ≤ C₂ * 2 * C₃ * mesh N ^ (J + 1) := by
      refine h20.trans ?_
      calc _ ≤ C₂ * (Real.exp (-(γ * (m : ℝ) ^ 2)) + Real.exp (-(γ * (m : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add hexp1 hexp2) hC₂
        _ ≤ C₂ * (C₃ * mesh N ^ (J + 1) + C₃ * mesh N ^ (J + 1)) := by gcongr
        _ = _ := by ring
    rw [h12]
    have h23 : mesh N ^ n * (w * W) - mesh N ^ r * (κ * (w * A)) =
        mesh N ^ r * w * (mesh N ^ d * W - κ * A) := by
      have : mesh N ^ n = mesh N ^ d * mesh N ^ r := by rw [← pow_add, ← F.dim]
      rw [this]
      ring
    rw [h23, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h22
    exact mul_le_one₀ (pow_le_one₀ hx0.le hx1) hw0 hw1
  -- the sum over the configurations
  have h25 : mesh N ^ r * (κ * (orderSeries B k e (configs B) m ((mesh N ^ 2 : ℝ) : ℂ)).re) =
      ∑ c' ∈ configs B m, mesh N ^ r * (κ * (Real.exp (-∑ l, c' l * B.slack l) *
        (configSeries e (m ^ 2) (shortLength n (m ^ 2)) a (configPlaces σ k m c') (cutDrift B k)
          (configShift B k c') ((mesh N ^ 2 : ℝ) : ℂ)).re)) := by
    rw [orderSeries, Complex.re_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun c' _ => ?_
    rw [Complex.re_ofReal_mul]
  rw [h25]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hone).trans ?_)
  rw [nsmul_eq_mul, mul_assoc _ (C₂ * 2 * C₃)]
  exact mul_le_mul_of_nonneg_right (card_configs_le B m) (by positivity)

omit [FiniteDimensional ℝ V] in
/-- The good fibres belong to configurations. -/
theorem exists_isConfig (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    {k : Fin (n + 1)} (hk : 0 < B.weight k) (J : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ N, InBlock J m N →
      ∀ c, goodFibre B k m N c ≠ ∅ → IsConfig B k m c := by
  obtain ⟨m₀, h⟩ := exists_isLarge B J
  refine ⟨m₀, fun m hm N hN c hc => ?_⟩
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hc
  obtain ⟨hg1, hg2, hg3⟩ : g ∈ gapSet σ N ∧ IsGood B k m N g ∧ truncate (m ^ 2) g = c := by
    simpa [goodFibre] using hg
  exact hg3 ▸ hg2.isConfig (h m hm N hN) hk hg1

/-- **One order as a sum over its short gaps.** -/
theorem exists_order_error (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k : Fin (n + 1)}
    (hk : 0 < B.weight k) (hs : ∀ l, B.weight l = 0 → 0 < B.slack l) {e : Fin r → V}
    {κ C c b₀ : ℝ} (F : FreeFrame B k d e κ C c b₀) (J : ℕ) :
    ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
      |mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g -
        mesh N ^ r * (κ * (orderSeries B k e (configs B) m ((mesh N ^ 2 : ℝ) : ℂ)).re)| ≤
          Λ m * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C₁, m₁, hC₁, h1⟩ := exists_goodFibre_error ha hb B k J
  obtain ⟨m₂, h2⟩ := exists_isConfig B hk J
  obtain ⟨Λ, hΛ, h3⟩ := exists_config_error ha hb B hk F J
  refine ⟨fun m => C₁ + Λ m, (moderate_const _).add hΛ, ?_⟩
  filter_upwards [eventually_ge_atTop m₁, eventually_ge_atTop m₂, h3] with m hm1 hm2 h3 N hN
  have hsub : configs B m ⊆ Fintype.piFinset fun _ : Fin (n + 1) => range (m ^ 2 + 2) :=
    fun c' hc' => Fintype.mem_piFinset.mpr fun l => mem_range.mpr (by
      have := truncated_configs B m c' hc' l
      omega)
  have hempty : ∀ c' ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (m ^ 2 + 2),
      c' ∉ configs B m → mesh N ^ n * ∑ g ∈ goodFibre B k m N c', gapTerm a σ B.radius m N g = 0 :=
          by
    intro c' _ hc'
    have h : goodFibre B k m N c' = ∅ := by
      by_contra h
      have hconf := h2 m hm2 N hN c' h
      refine hc' (mem_configs.mpr ⟨hconf.1, fun l => ?_⟩)
      by_cases hl : l = k
      · exact Or.inr ⟨hl ▸ hk, hl ▸ hconf.2.1⟩
      · refine (hconf.2.2 l hl).imp id fun h => ⟨B.weight_pos fun h' => (hs l h').ne' h.1, h.2⟩
    rw [h, sum_empty, mul_zero]
  have h24 := h1 m hm1 N hN
  rw [← sum_subset hsub hempty] at h24
  exact (abs_sub_le _ _ _).trans ((add_le_add h24 (h3 N hN)).trans
    (le_of_eq (add_mul _ _ _).symm))

end HearingTetrahedra.LowContactFormula
