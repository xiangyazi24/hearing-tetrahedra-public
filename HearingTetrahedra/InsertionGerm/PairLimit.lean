import HearingTetrahedra.InsertionGerm.PairBounds
import HearingTetrahedra.InsertionGerm.PairOrder
import HearingTetrahedra.InsertionGerm.SingleOrder

/-!
# The limit of the drift sums of two orders with exchanged neighbours

Two orders which differ by the exchange of the labels next to the exceptional gap see the same
pair at the same drift, from the two sides.  The sum of the drift sums tends to the product of the
squared norms of the single labels times the two-sided record integral of the pair.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ τ : Equiv.Perm (Fin n)}

open Classical in
/-- **The drift sum of an order is a half-line of pair terms**, up to an exponentially small
error. -/
theorem exists_half_error (ha : ∑ i, a i = 0) (hsingle : ∀ i, SingleRate (a i))
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (S : SingleGap B)
    {p q : Fin (n + 1)} (h : IsNeighbour σ S.gap₀ p q) (W : ℝ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (m : ℕ) (l : ℝ) (w : V),
      w = pairDrift B S.gap₀ + l • S.frame.normal → (B.slack S.gap₀ = 0 → 0 < l) → ‖w‖ ≤ W →
        stepExponent (a q) w < 0 → stepExponent (a q) w ≤ -(B.slack S.gap₀ / 2) →
          |S.frame.driftSum B m l - singleProduct a (m ^ 2) p q *
            ((if p < q then forwardTerm (m ^ 2) (a p) (a q) w 0 else 0) +
              ∑' g : ℕ, forwardTerm (m ^ 2) (a p) (a q) w (g + 1))| ≤
                C * Real.exp (-(κ * (m : ℝ) ^ 2)) := by
  obtain ⟨_, _, D, -, -, hD, hD'⟩ :=
    exists_singleProduct_error ((univ.erase p).erase q) a hsingle
  obtain ⟨C₁, hC₁, h1⟩ := exists_forwardTerm_le (a p) (a q) W
  by_cases hs : B.slack S.gap₀ = 0
  · refine ⟨0, 1, le_rfl, one_pos, fun m l w hw hl _ hneg _ => ?_⟩
    rw [S.frame.driftSum_pair ha B S.slack_zero S.cut_ne h m hl, ← hw, if_pos hs,
      (hasSum_forwardTerm hneg).tsum_eq, ← add_assoc, sub_self, abs_zero, zero_mul]
  · set s := B.slack S.gap₀ / 2 with hs2
    have hs0 : 0 < s := half_pos ((B.slack_nonneg _).lt_of_ne' hs)
    have hlt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hinv : 0 < (1 - Real.exp (-s))⁻¹ := inv_pos.mpr (by linarith)
    refine ⟨D * ((1 - Real.exp (-s))⁻¹ * C₁), s, by positivity, hs0,
      fun m l w hw hl hW hneg hle => ?_⟩
    have h2 := h1 (m ^ 2) (m ^ 2 + 1) w hW
    have h3 : Real.exp (((m ^ 2 + 1 : ℕ) : ℝ) * stepExponent (a q) w) ≤
        Real.exp (-(s * (m : ℝ) ^ 2)) := by
      rw [Real.exp_le_exp]
      push_cast
      have h4 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      linarith
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hC₁)
    have h5 : (1 - Real.exp (stepExponent (a q) w))⁻¹ ≤ (1 - Real.exp (-s))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith [Real.exp_le_exp.mpr hle])
    have h6 : 0 ≤ (1 - Real.exp (stepExponent (a q) w))⁻¹ :=
      inv_nonneg.mpr (by linarith [Real.exp_lt_one_iff.mpr hneg])
    have h7 := forwardTerm_nonneg (m ^ 2) (a p) (a q) w (m ^ 2 + 1)
    rw [S.frame.driftSum_pair ha B S.slack_zero S.cut_ne h m hl, ← hw, if_neg hs, add_zero,
      (hasSum_forwardTerm hneg).tsum_eq, ← mul_sub, ← add_assoc, sub_add_cancel_left, abs_mul,
      abs_neg, abs_of_nonneg (mul_nonneg h6 h7)]
    calc _ ≤ D * ((1 - Real.exp (-s))⁻¹ * (C₁ * Real.exp (-(s * (m : ℝ) ^ 2)))) :=
          mul_le_mul (hD' (m ^ 2)).2 (mul_le_mul h5 h4 h7 hinv.le) (mul_nonneg h6 h7) hD
      _ = _ := by ring

/-- **The limit of the drift sums of two orders with exchanged neighbours.** -/
theorem exists_pair_limit (ha : ∑ i, a i = 0) (hsingle : ∀ i, SingleRate (a i))
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (S : SingleGap B)
    {B' : EnclosingBall fun k : Fin (n + 1) => orderPoint a τ k} (S' : SingleGap B')
    {p q : Fin (n + 1)} (h : IsNeighbour σ S.gap₀ p q) (h' : IsNeighbour τ S'.gap₀ q p)
    (hdrift : pairDrift B' S'.gap₀ = pairDrift B S.gap₀)
    (hnormal : S'.frame.normal = -S.frame.normal) (hslack : B'.slack S'.gap₀ ≠ 0)
    (hpair : PairSumRate (a p) (a q)) :
    ∃ C κ ε : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < ε ∧ ∀ (m : ℕ) (l : ℝ), 0 < l → l ≤ ε →
      l ^ 2 * |S.frame.driftSum B m l + S'.frame.driftSum B' m (-l) -
        (∏ i ∈ (univ.erase p).erase q, ‖a i‖ ^ 2) *
          pairMoment (a p) (a q) (pairDrift B S.gap₀ + l • S.frame.normal)| ≤
            C * Real.exp (-(κ * (m : ℝ) ^ 2)) := by
  classical
  set w₀ := pairDrift B S.gap₀ with hw₀
  set e := S.frame.normal with he
  set W := ‖w₀‖ + 1 with hW
  set H := S.frame.height with hH
  have hH0 : 0 < H := S.frame.height_pos
  have hH' : S'.frame.height = H := by
    have h1 := (S'.frame.inner_label ha h').1
    have h2 := (S.frame.inner_label ha h).2.1
    rw [hnormal, inner_neg_right, h2, neg_neg] at h1
    exact h1.symm
  set s := B'.slack S'.gap₀ with hs
  have hs0 : 0 < s := (B'.slack_nonneg _).lt_of_ne' hslack
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h1⟩ := exists_half_error ha hsingle S h W
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h2⟩ := exists_half_error ha hsingle S' h' W
  obtain ⟨C₃, κ₃, D, hC₃, hκ₃, hD, h3⟩ :=
    exists_singleProduct_error ((univ.erase p).erase q) a hsingle
  obtain ⟨C₄, κ₄, hC₄, hκ₄, h4⟩ := hpair W
  obtain ⟨C₅, hC₅, h5⟩ := exists_sum_pairTerm_le (a p) (a q) W
  set Q := ∏ i ∈ (univ.erase p).erase q, ‖a i‖ ^ 2 with hQ
  have hPi0 : 0 ≤ Q := prod_nonneg fun _ _ => sq_nonneg _
  let κ := min (min κ₁ κ₂) (min κ₃ κ₄)
  have hκ : 0 < κ := lt_min (lt_min hκ₁ hκ₂) (lt_min hκ₃ hκ₄)
  let ε := min 1 (min (1 / (2 * H)) (s / (4 * H)))
  have hε : 0 < ε := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨C₁ + C₂ + (4 * H ^ 2)⁻¹ * (C₃ * C₅ + Q * C₄), κ, ε, by positivity, hκ, hε,
    fun m l hl hle => ?_⟩
  have hl1 : l ≤ 1 := hle.trans (min_le_left _ _)
  have hl2 : 2 * H * l ≤ 1 := by
    have h6 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h6
  have hl3 : 4 * H * l ≤ s := by
    have h6 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h6
  set w := w₀ + l • e with hw
  have hw' : w = pairDrift B' S'.gap₀ + (-l) • S'.frame.normal := by
    rw [hdrift, hnormal, neg_smul_neg]
  have hwW : ‖w‖ ≤ W := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, he, S.frame.norm_normal, mul_one, Real.norm_of_nonneg hl.le]
    exact hl1
  obtain ⟨hy, hcrit⟩ := S.frame.stepExponent_pair ha B S.slack_zero h l
  obtain ⟨hx, -⟩ := S'.frame.stepExponent_pair ha B' S'.slack_zero h' (-l)
  rw [← hw', hH', ← hs] at hx
  change stepExponent (a q) w = _ at hy
  change 2 * ⟪w, a p + a q⟫ + _ = 0 at hcrit
  have hslack0 := B.slack_nonneg S.gap₀
  set μ := 2 * H * l with hμ
  have hμ0 : 0 < μ := by positivity
  have hyμ : stepExponent (a q) w ≤ -μ := by rw [hy]; linarith
  have hxμ : stepExponent (a p) w ≤ -μ := by rw [hx]; linarith
  have h6 := h1 m l w rfl (fun _ => hl) hwW (by linarith) (by rw [hy]; linarith)
  have h7 := h2 m (-l) w hw' (fun h8 => absurd h8 hslack) hwW (by linarith) (by rw [hx]; linarith)
  set A := ∑' j : ℤ, pairTerm (m ^ 2) (a p) (a q) w j with hA
  set P := singleProduct a (m ^ 2) p q with hP
  have hP' : singleProduct a (m ^ 2) q p = P := by
    rw [hP, singleProduct, singleProduct, erase_right_comm]
  have hAsum := (hasSum_pairTerm (K := m ^ 2) (hxμ.trans_lt (by linarith))
    (hyμ.trans_lt (by linarith))).tsum_eq
  have hsplit : (if p < q then forwardTerm (m ^ 2) (a p) (a q) w 0 else 0) +
      (if q < p then forwardTerm (m ^ 2) (a q) (a p) w 0 else 0) =
        forwardTerm (m ^ 2) (a p) (a q) w 0 := by
    rcases lt_or_gt_of_ne h.ne with h8 | h8
    · rw [if_pos h8, if_neg (not_lt.mpr h8.le), add_zero]
    · rw [if_neg (not_lt.mpr h8.le), if_pos h8, zero_add, forwardTerm_zero_swap]
  rw [hP'] at h7
  set E := Real.exp (-(κ * (m : ℝ) ^ 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hm : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have hexp {κ' : ℝ} (h8 : κ ≤ κ') : Real.exp (-(κ' * (m : ℝ) ^ 2)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h8 hm))
  have h8 := h6.trans (mul_le_mul_of_nonneg_left
    (hexp ((min_le_left _ _).trans (min_le_left _ _))) hC₁)
  have h9 := h7.trans (mul_le_mul_of_nonneg_left
    (hexp ((min_le_left _ _).trans (min_le_right _ _))) hC₂)
  obtain ⟨h10, -⟩ := h3 (m ^ 2)
  have h11 := h4 w hwW hcrit μ hμ0 hl2 hxμ hyμ (m ^ 2)
  push_cast at h10 h11
  have h12 := h10.trans (mul_le_mul_of_nonneg_left
    (hexp ((min_le_right _ _).trans (min_le_left _ _))) hC₃)
  have h13 := h11.trans (mul_le_mul_of_nonneg_left
    (hexp ((min_le_right _ _).trans (min_le_right _ _))) hC₄)
  obtain ⟨hA0, hA1⟩ := h5 (m ^ 2) w hwW μ hμ0 hl2 hxμ hyμ
  set M := pairMoment (a p) (a q) w
  change |P - Q| ≤ _ at h12
  -- the main part
  have h14 : μ ^ 2 * |P * A - Q * M| ≤ (C₃ * C₅ + Q * C₄) * E := by
    rw [show P * A - Q * M = (P - Q) * A + Q * (A - M) by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg μ)).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hPi0]
    have h15 : μ * (|P - Q| * (μ * A)) ≤ C₃ * E * C₅ := by
      refine (mul_le_of_le_one_left (by positivity) hl2).trans ?_
      exact mul_le_mul h12 hA1 (by positivity) (by positivity)
    have h16 := mul_le_mul_of_nonneg_left h13 hPi0
    calc _ = μ * (|P - Q| * (μ * A)) + Q * (μ ^ 2 * |A - M|) := by ring
      _ ≤ C₃ * E * C₅ + Q * (C₄ * E) := add_le_add h15 h16
      _ = _ := by ring
  have h15 : l ^ 2 * |P * A - Q * M| ≤ (4 * H ^ 2)⁻¹ * ((C₃ * C₅ + Q * C₄) * E) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h14
    rw [hμ]
    ring
  set X := S.frame.driftSum B m l
  set Y := S'.frame.driftSum B' m (-l)
  have h16 : |X + Y - P * A| ≤ (C₁ + C₂) * E := by
    have h17 : X + Y - P * A =
        (X - P * ((if p < q then forwardTerm (m ^ 2) (a p) (a q) w 0 else 0) +
        ∑' g : ℕ, forwardTerm (m ^ 2) (a p) (a q) w (g + 1))) +
          (Y - P * ((if q < p then forwardTerm (m ^ 2) (a q) (a p) w 0 else 0) +
            ∑' g : ℕ, forwardTerm (m ^ 2) (a q) (a p) w (g + 1))) := by
      rw [hA, hAsum]
      linear_combination P * hsplit
    rw [h17, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h8 h9)
  have h17 : l ^ 2 ≤ 1 := pow_le_one₀ hl.le hl1
  calc l ^ 2 * |X + Y - Q * M| ≤ l ^ 2 * (|X + Y - P * A| + |P * A - Q * M|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (sq_nonneg l)
    _ ≤ (C₁ + C₂) * E + (4 * H ^ 2)⁻¹ * ((C₃ * C₅ + Q * C₄) * E) := by
        rw [mul_add]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h17).trans h16) h15
    _ = _ := by ring

end HearingTetrahedra.InsertionGerm
