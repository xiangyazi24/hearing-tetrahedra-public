import HearingTetrahedra.InsertionGerm.SliceReduction
import HearingTetrahedra.LowContactFormula.HalfSum
import HearingTetrahedra.LowContactFormula.LongConfigs

/-!
# The value of a configuration with one long gap of weight zero

Summed over the full lattice and over the half-line, such a configuration gives half of its series
with one transverse direction less, and the mean of the deviation of the half-line sum.
-/

noncomputable section

open Finset MeasureTheory Module Filter
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm InsertionGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {d : ℕ}

/-- The length of the short path grows at most like a power of the window. -/
theorem moderate_shortLength (n : ℕ) : Moderate fun m : ℕ => ((shortLength n (m ^ 2) : ℕ) : ℝ) := by
  refine ((moderate_const ((n : ℝ) + 1)).mul ((moderate_id.pow 2).add (moderate_const 1))).mono
    fun m => le_of_eq ?_
  rw [shortLength]
  push_cast
  exact abs_of_nonneg (by positivity)

/-- The part of the values which is even in the mesh, for one configuration. -/
def longDeviation (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (e₀ e₁ : V) (ℓ : ℝ) (m : ℕ) (c : Fin (n + 1) → ℕ) (t : ℝ) : ℝ :=
  deviationMean (m ^ 2) (shortLength n (m ^ 2)) a (configPlaces σ k m c) (cutDrift B k) e₀ e₁ ℓ
    ⟪configShift B k c, e₀⟫ (⟪configShift B k c, e₁⟫ / ℓ) t

/-- The box sums at all points of the half-line, for one configuration. -/
private theorem exists_line_errors (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k l₀ : Fin (n + 1)}
    (hw : B.weight l₀ = 0) {e₀ e₁ : V} {κ C c b₀ : ℝ} (F : FreeFrame B k d ![e₁, e₀] κ C c b₀)
    (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N → ∀ c, (∀ l, c l ≤ m ^ 2 + 1) → ∀ j : ℕ,
      |mesh N ^ d * ∑ h ∈ boxPoints (mesh N) (fun i => originShift B N (F.gap i)) m ∅,
          configValue (m ^ 2) a (configPlaces σ k m c) (cutDrift B k) (shortLength n (m ^ 2)) N
            (mesh N • (∑ i, (h i : ℝ) • cutDirection a σ k (F.gap i) +
              (originSum B k N (fun i => F.gap i) +
                (configShift B k c + (j : ℝ) • cutDirection a σ k l₀)))) -
        κ * (configSeries ![e₁, e₀] (m ^ 2) (shortLength n (m ^ 2)) a (configPlaces σ k m c)
          (cutDrift B k) (configShift B k c + (j : ℝ) • cutDirection a σ k l₀)
            ((mesh N ^ 2 : ℝ) : ℂ)).re| ≤ C * Real.exp (-(C⁻¹ * (m : ℝ) ^ 2)) := by
  classical
  obtain ⟨C₂, hC₂, h3⟩ := exists_box_error F.law F.finrank_eq a (cutDrift B k)
  obtain ⟨δ, hδ, h4⟩ := exists_displacement_bound (σ := σ) ha hb k
  obtain ⟨D, hD, h5⟩ := exists_configShift_le B k
  obtain ⟨m₃, h6⟩ := (moderate_shortLength n).eventually_mesh_le J (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨m₄, h7⟩ := (moderate_const 2).eventually_mesh_le J F.law.range_pos
  obtain ⟨m₅, h8⟩ := ((moderate_const D).mul ((moderate_id.pow 2).add
    (moderate_const 1))).eventually_mesh_le J one_pos
  obtain ⟨m₆, h9⟩ := (moderate_id.pow 2).eventually_mesh_le J one_pos
  have hc := F.law.rate_pos
  set γ := min (c / 2) (δ ^ 2 / 16) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  obtain ⟨m₇, hm₇⟩ : ∃ m₇ : ℕ, 2 / δ ≤ m₇ := exists_nat_ge _
  refine ⟨2 * C₂ + γ⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m₃, eventually_ge_atTop m₄, eventually_ge_atTop m₅,
    eventually_ge_atTop m₆, eventually_ge_atTop m₇] with m hm3 hm4 hm5 hm6 hm7 N hN c' hc' j
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hx0 : 0 < mesh N := mesh_pos hN0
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
    exact le_of_mul_mesh_le hN0 h
  have hδm : 1 ≤ δ * m / 2 := by
    have h : (m₇ : ℝ) ≤ m := by exact_mod_cast hm7
    have h' := (div_le_iff₀ hδ).mp (hm₇.trans h)
    linarith
  set s : V := originSum B k N (fun i => F.gap i) with hs
  set v₀ := cutDirection a σ k l₀ with hv₀
  let q : V := s + (configShift B k c' + (j : ℝ) • v₀)
  let p : (Fin d → ℤ) → V := fun h => ∑ i, (h i : ℝ) • cutDirection a σ k (F.gap i)
  have hq : transverse ![e₁, e₀] q = transverse ![e₁, e₀] (configShift B k c' + (j : ℝ) • v₀) := by
    rw [transverse_add]
    have : transverse ![e₁, e₀] s = 0 := by
      ext i
      simp only [transverse, hs, originSum, inner_sum, real_inner_smul_right, F.perp, mul_zero,
        sum_const_zero]
      rfl
    rw [this, zero_add]
  have hout : ∀ h ∉ boxPoints (mesh N) (fun i => originShift B N (F.gap i)) m ∅,
      δ * m / 2 ≤ ‖mesh N • (p h + q)‖ := by
    intro h hh
    have h13 : ∃ i, (m : ℝ) < |mesh N * (h i + originShift B N (F.gap i))| := by
      by_contra hcon
      push Not at hcon
      exact hh ((mem_boxPoints hx0 _ _ _ _).mpr ⟨hcon, fun i hi => absurd hi (notMem_empty i)⟩)
    obtain ⟨i, hi⟩ := h13
    have h15 := gap_displacement_le h4 F.gap hw
      (fun i => mesh N * (h i + originShift B N (F.gap i))) (mesh N * j) i
    have h16 : ‖mesh N • configShift B k c'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hx0.le]
      have h := h8 m hm5 N hN
      rw [abs_of_nonneg (by positivity)] at h
      refine (mul_le_mul_of_nonneg_left (h5 m c' hc') hx0.le).trans ?_
      linarith
    have h17 : ∑ i, (mesh N * (h i + originShift B N (F.gap i))) • cutDirection a σ k (F.gap i) +
        (mesh N * j) • v₀ = mesh N • (p h + q) - mesh N • configShift B k c' := by
      have h18 : ∑ i, (mesh N * (h i + originShift B N (F.gap i))) •
          cutDirection a σ k (F.gap i) = mesh N • (p h + s) := by
        simp only [p, hs, originSum]
        rw [← sum_add_distrib, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← add_smul, smul_smul]
      rw [h18, mul_smul, ← smul_add, ← smul_sub]
      congr 1
      simp only [q]
      abel
    have h18 := norm_sub_le (mesh N • (p h + q)) (mesh N • configShift B k c')
    rw [← h17] at h18
    have h19 : δ * m ≤ δ * |mesh N * (h i + originShift B N (F.gap i))| :=
      mul_le_mul_of_nonneg_left hi.le hδ.le
    beta_reduce at h15
    linarith
  have h20 := h3 (m ^ 2) _ N (configPlaces σ k m c') q (δ * m / 2) _ hPpos hN0 hPN hbN
    (by positivity) hout
  rw [configSeries_congr ![e₁, e₀] (m ^ 2) _ a _ (cutDrift B k) hq] at h20
  refine h20.trans ?_
  have hγC : (2 * C₂ + γ⁻¹)⁻¹ ≤ γ := by
    rw [inv_le_comm₀ (by positivity) hγ0]
    linarith
  have h21 : Real.exp (-(γ * (m : ℝ) ^ 2)) ≤
      Real.exp (-((2 * C₂ + γ⁻¹)⁻¹ * (m : ℝ) ^ 2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hγC (sq_nonneg _)))
  have hexp1 : Real.exp (-(c / 2 * N)) ≤ Real.exp (-(γ * (m : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul (min_le_left _ _) hmN (sq_nonneg _) (by positivity)
  have hexp2 : Real.exp (-((δ * m / 2) ^ 2 / 4)) ≤ Real.exp (-(γ * (m : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (δ ^ 2 / 16)) (sq_nonneg (m : ℝ))
    calc γ * (m : ℝ) ^ 2 ≤ δ ^ 2 / 16 * (m : ℝ) ^ 2 := h
      _ = _ := by ring
  calc _ ≤ C₂ * (Real.exp (-((2 * C₂ + γ⁻¹)⁻¹ * (m : ℝ) ^ 2)) +
        Real.exp (-((2 * C₂ + γ⁻¹)⁻¹ * (m : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (hexp1.trans h21) (hexp2.trans h21)) hC₂
    _ = 2 * C₂ * Real.exp (-((2 * C₂ + γ⁻¹)⁻¹ * (m : ℝ) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.exp_pos _).le

/-- **The value of one configuration with a long gap of weight zero.** -/
theorem exists_long_error (ha : ∑ i, a i = 0) (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k l₀ : Fin (n + 1)}
    (hk : 0 < B.weight k) (hkl : l₀ ≠ k) (hw : B.weight l₀ = 0) (hs : B.slack l₀ = 0) {e₀ e₁ : V}
    (he₁ : ‖e₁‖ = 1) {κ C c b₀ ℓ : ℝ} (F : FreeFrame B k d ![e₁, e₀] κ C c b₀)
    (h₀ : ⟪cutDirection a σ k l₀, e₀⟫ = 0) (h₁ : ⟪cutDirection a σ k l₀, e₁⟫ = ℓ) (hℓ : 0 < ℓ)
    (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N → ∀ c ∈ longConfigs B l₀ m,
      |mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g -
        Real.exp (-∑ l, c l * B.slack l) * (κ * (√Real.pi / (2 * ℓ) * (mesh N *
          (configSeries ![e₀] (m ^ 2) (shortLength n (m ^ 2)) a (configPlaces σ k m c)
            (cutDrift B k) (configShift B k c) ((mesh N ^ 2 : ℝ) : ℂ)).re) +
              longDeviation B k e₀ e₁ ℓ m c (mesh N)))| ≤ C * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := exists_line_errors ha hb B hw F J
  obtain ⟨C₂, hC₂, h2⟩ := exists_halfSum_error a (cutDrift B k) (e₀ := e₀) he₁ hℓ
  obtain ⟨D, hD, h5⟩ := exists_configShift_le B k
  obtain ⟨m₂, h6⟩ := exists_isLarge B J
  obtain ⟨_, m₃, _, h7⟩ := exists_block_bounds n J one_pos
  obtain ⟨m₄, h8⟩ := (((moderate_const (D / ℓ)).mul ((moderate_id.pow 2).add
    (moderate_const 1))).add (moderate_const 2)).eventually_mesh_le J one_pos
  obtain ⟨C₃, hC₃, h9⟩ := exists_tail_le J 1 (inv_pos.mpr hC₁)
  obtain ⟨C₄, hC₄, h10⟩ := exists_tail_le J 1 (by positivity : 0 < ℓ ^ 2 / 16)
  have hκ := F.law.density_pos
  refine ⟨C₁ * C₃ + κ * (C₂ * C₄), by positivity, ?_⟩
  filter_upwards [h1, eventually_ge_atTop m₂, eventually_ge_atTop m₃, eventually_ge_atTop m₄,
    eventually_ge_atTop 2] with m h1 hm2 hm3 hm4 hm5 N hN c' hc'
  have hL := h6 m hm2 N hN
  obtain ⟨hN0, ht2, hPt, htN, hmt, -, -⟩ := h7 m hm3 N hN
  have ht := mesh_pos hN0
  have ht1 := mesh_le_one N
  have hPpos : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hm5' : (2 : ℝ) ≤ m := by exact_mod_cast hm5
  rw [long_fibre_sum ha hk hkl hw hs F.gap F.dim hN hL hc', ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hw1 : Real.exp (-∑ l, c' l * B.slack l) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun l _ =>
      mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)))
  refine (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ?_
  set t := mesh N with htdef
  set P := shortLength n (m ^ 2) with hP
  set q := configShift B k c' with hqdef
  set M := ⌊m / t⌋₊ + 1 with hM
  -- the length of the half-line
  have hMt : (m : ℝ) ≤ t * M := by
    rw [mul_comm, ← div_le_iff₀ ht, hM]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hMN : (M : ℝ) ≤ N := by
    have h : (M : ℝ) ≤ m / t + 1 := by
      rw [hM]
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ (m : ℝ) / t)]
    refine h.trans ?_
    have h' : (m : ℝ) / t ≤ m * N := by
      rw [div_le_iff₀ ht, mul_assoc, mul_comm (N : ℝ)]
      exact le_mul_of_one_le_right (by positivity) htN
    have h2 : (m : ℝ) / t + 1 ≤ (m + 1) / t := by
      rw [add_div]
      have := (one_le_div ht).mpr ht1
      linarith
    refine h2.trans ?_
    rw [div_le_iff₀ ht]
    have h3 : (m : ℝ) + 1 ≤ m ^ 2 + 1 := by nlinarith
    have h4 : t ^ 2 * N = 1 := by
      rw [htdef, mesh_sq]
      exact inv_mul_cancel₀ (by positivity)
    have h5 : ((m : ℝ) + 1) * t ≤ 1 :=
      (mul_le_mul_of_nonneg_right h3 ht.le).trans hmt
    have h6 : (N : ℝ) * t * t = 1 := by linarith
    nlinarith [mul_pos (by positivity : (0 : ℝ) < N) ht]
  -- the start of the half-line
  set A := ⟪q, e₁⟫ / ℓ with hA
  have hAb : |A| ≤ D / ℓ * ((m : ℝ) ^ 2 + 1) := by
    rw [hA, abs_div, abs_of_pos hℓ, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hℓ.le
    have h := abs_real_inner_le_norm q e₁
    rw [he₁, mul_one] at h
    exact h.trans (h5 m c' (truncated_longConfigs B l₀ m c' hc'))
  set j₀ := ⌈D / ℓ * ((m : ℝ) ^ 2 + 1) + 1⌉₊ with hj₀
  have hj1 : 1 ≤ A + j₀ := by
    have h := Nat.le_ceil (D / ℓ * ((m : ℝ) ^ 2 + 1) + 1)
    have h' := neg_abs_le A
    linarith
  have hj2 : t * j₀ ≤ 1 := by
    have h := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ D / ℓ * ((m : ℝ) ^ 2 + 1) + 1)).le
    have h' := h8 m hm4 N hN
    rw [abs_of_nonneg (by positivity)] at h'
    calc t * j₀ ≤ t * (D / ℓ * ((m : ℝ) ^ 2 + 1) + 1 + 1) := mul_le_mul_of_nonneg_left h ht.le
      _ = (D / ℓ * ((m : ℝ) ^ 2 + 1) + 2) * t := by ring
      _ ≤ 1 := h'
  have hjM : j₀ ≤ M := by
    have h : t * (j₀ : ℝ) ≤ t * M := by linarith
    exact_mod_cast le_of_mul_le_mul_left h ht
  obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le hjM
  have hTm : (m : ℝ) / 2 ≤ t * T := by
    have h : (M : ℝ) = j₀ + T := by exact_mod_cast hT
    rw [h, mul_add] at hMt
    linarith
  -- the two estimates
  have e2 := h2 (m ^ 2) P (configPlaces σ k m c') ⟪q, e₀⟫ A t (m / 2) j₀ T hPpos ⟨ht, ht1⟩
    hPt hj1 (by positivity) hTm
  rw [← hT] at e2
  have hseries (j : ℕ) : t ^ 2 * (configSeries ![e₁, e₀] (m ^ 2) P a (configPlaces σ k m c')
      (cutDrift B k) (q + (j : ℝ) • cutDirection a σ k l₀) ((t ^ 2 : ℝ) : ℂ)).re =
        doubleMean (m ^ 2) P a (configPlaces σ k m c') (cutDrift B k) e₀ e₁ ⟪q, e₀⟫
          (ℓ * (A + j)) t := by
    rw [htdef, mesh_mul_configSeries_two _ (by linarith), inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, h₀, h₁, mul_zero, add_zero]
    congr 1
    rw [hA]
    field_simp
  have hsingle := mesh_mul_configSeries_one (m ^ 2) (P := P) (N := N) (by linarith) a
    (configPlaces σ k m c') (cutDrift B k) q e₀
  rw [← htdef] at hsingle
  rw [hsingle]
  have e1 : |∑ j ∈ range M, t ^ 2 * (t ^ d * ∑ h ∈ boxPoints t (fun i => originShift B N (F.gap i))
      m ∅, configValue (m ^ 2) a (configPlaces σ k m c') (cutDrift B k) P N
        (t • (∑ i, (h i : ℝ) • cutDirection a σ k (F.gap i) +
          (originSum B k N (fun i => F.gap i) + (q + (j : ℝ) • cutDirection a σ k l₀))))) -
      κ * ∑ j ∈ range M, doubleMean (m ^ 2) P a (configPlaces σ k m c') (cutDrift B k) e₀ e₁
        ⟪q, e₀⟫ (ℓ * (A + j)) t| ≤ M * (C₁ * Real.exp (-(C₁⁻¹ * (m : ℝ) ^ 2))) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => ?_).trans
      (le_of_eq (by rw [card_range, nsmul_eq_mul])))
    rw [← hseries j, mul_left_comm κ, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.le ht1)).trans
      (h1 N hN c' (truncated_longConfigs B l₀ m c' hc') j)
  have e3 : (M : ℝ) * (C₁ * Real.exp (-(C₁⁻¹ * (m : ℝ) ^ 2))) ≤ C₁ * C₃ * t ^ (J + 1) := by
    have h := h9 m N hN
    rw [pow_one] at h
    calc _ ≤ (N : ℝ) * (C₁ * Real.exp (-(C₁⁻¹ * (m : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hMN (by positivity)
      _ = C₁ * (Real.exp (-(C₁⁻¹ * (m : ℝ) ^ 2)) * N) := by ring
      _ ≤ C₁ * (C₃ * t ^ (J + 1)) := mul_le_mul_of_nonneg_left h hC₁.le
      _ = _ := by ring
  have e4 : C₂ / t * Real.exp (-(ℓ ^ 2 / 4 * ((m : ℝ) / 2) ^ 2)) ≤ C₂ * C₄ * t ^ (J + 1) := by
    have h := h10 m N hN
    rw [pow_one] at h
    have h' : C₂ / t ≤ C₂ * N := by
      rw [div_le_iff₀ ht, mul_assoc, mul_comm (N : ℝ)]
      exact le_mul_of_one_le_right hC₂ htN
    calc _ ≤ C₂ * N * Real.exp (-(ℓ ^ 2 / 16 * (m : ℝ) ^ 2)) := by
          rw [show ℓ ^ 2 / 4 * ((m : ℝ) / 2) ^ 2 = ℓ ^ 2 / 16 * (m : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
      _ = C₂ * (Real.exp (-(ℓ ^ 2 / 16 * (m : ℝ) ^ 2)) * N) := by ring
      _ ≤ C₂ * (C₄ * t ^ (J + 1)) := mul_le_mul_of_nonneg_left h hC₂
      _ = _ := by ring
  refine (abs_sub_le _ _ _).trans ((add_le_add (e1.trans e3) ?_).trans (le_of_eq
    (add_mul (C₁ * C₃) (κ * (C₂ * C₄)) (t ^ (J + 1))).symm))
  rw [← mul_sub, abs_mul, abs_of_pos hκ, mul_assoc κ]
  exact mul_le_mul_of_nonneg_left (e2.trans e4) hκ.le

end HearingTetrahedra.LowContactFormula
