import HearingTetrahedra.GermFormula.BlockRecord
import HearingTetrahedra.InsertionGerm.PairTerm

/-!
# Bounds for the terms of a pair

The mean record of finitely many labels is bounded, uniformly in the window, the places and bounded
drifts.  Hence the terms of a pair decay geometrically with the exact exponents, and the sum over
all relative places is bounded by the inverse of the margin.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The mean record is bounded.** -/
theorem exists_recordMean_le {I : Type*} [Fintype I] (a : I → V) (W : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : ℕ) (S : I → ℕ) (w : V), ‖w‖ ≤ W → recordMean K a S w ≤ C := by
  borelize V
  obtain ⟨D, hD, h1⟩ := exists_lintegral_prod_iSup_exp_noise_le a
  let L : I → ℝ := fun i => ∑ j, 2 * |⟪a j, a i⟫| + 2 * (W * ‖a i‖)
  let P : ℝ≥0∞ := ∏ i, ENNReal.ofReal (Real.exp (L i))
  have hP : P ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  refine ⟨(P * D).toReal, ENNReal.toReal_nonneg, fun K S w hw => ?_⟩
  have hW : 0 ≤ W := (norm_nonneg w).trans hw
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hP hD) ?_
  let N : I → UnitTime → TimeSpace V := fun i q => increment (S i + (q : ℚ)) (S i) (a i)
  have hq0 (q : UnitTime) : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
  have hq1 (q : UnitTime) : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
  have h2 := h1 0 N le_rfl zero_le_one fun i p q => by
    have hp := hq0 p
    have hq := hq0 q
    have hs : (0 : ℝ) ≤ S i := Nat.cast_nonneg _
    simp only [N]
    rw [inner_increment (add_nonneg hs hp) hs (add_nonneg hs hq) hs, min_add_add_left,
      min_eq_right (by linarith : (S i : ℝ) ≤ S i + (p : ℚ)),
      min_eq_left (by linarith : (S i : ℝ) ≤ S i + (q : ℚ)), min_self]
    ring
  refine le_trans ?_ (mul_le_mul_right h2 P)
  rw [← lintegral_const_mul' _ _ hP]
  refine lintegral_mono fun ω => ?_
  beta_reduce
  rw [← prod_mul_distrib]
  refine prod_le_prod' fun i _ => (lastRecord_le K _).trans (iSup_le fun q => ?_)
  refine le_trans ?_ (mul_le_mul_right (le_iSup (fun q => ENNReal.ofReal
    (Real.exp (noise (timeBasis V) (N i q) ω))) q) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hoff : offset K (Fin.last K, q) = ((q : ℚ) : ℝ) := by
    simp [offset]
  have hu0 := hq0 q
  have hu1 := hq1 q
  have h3 : meanShift a S i ((q : ℚ) : ℝ) ≤ ∑ j, 2 * |⟪a j, a i⟫| := by
    refine sum_le_sum fun j _ => ?_
    set y := min (S j : ℝ) (S i + (q : ℚ)) - min (S j : ℝ) (S i) with hy
    have hy0 : 0 ≤ y := sub_nonneg.mpr (min_le_min le_rfl (by linarith))
    have hy1 : y ≤ 1 := by
      rcases le_total (S j : ℝ) (S i) with h | h
      · rw [hy, min_eq_left h]
        linarith [min_le_left (S j : ℝ) (S i + (q : ℚ))]
      · rw [hy, min_eq_right h]
        linarith [min_le_right (S j : ℝ) (S i + (q : ℚ))]
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self ⟪a j, a i⟫) hy0
    have h5 := mul_le_mul_of_nonneg_right hy1 (abs_nonneg ⟪a j, a i⟫)
    linarith
  have h4 : 2 * ((q : ℚ) : ℝ) * ⟪w, a i⟫ ≤ 2 * (W * ‖a i‖) := by
    have h5 : ⟪w, a i⟫ ≤ W * ‖a i‖ := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    have h6 := mul_le_mul_of_nonneg_left h5 hu0
    have h7 := mul_le_mul_of_nonneg_right hu1 (by positivity : 0 ≤ W * ‖a i‖)
    linarith
  rw [shortPath, hoff, shortIncrement, hoff]
  simp only [L, N]
  linarith

/-- **Geometric decay of the terms of a pair.** -/
theorem exists_forwardTerm_le (x y : V) (W : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K g : ℕ) (w : V), ‖w‖ ≤ W →
    forwardTerm K x y w g ≤ C * Real.exp (g * stepExponent y w) := by
  obtain ⟨C, hC, h⟩ := exists_recordMean_le ![x, y] W
  refine ⟨C, hC, fun K g w hw => ?_⟩
  rw [forwardTerm, mul_comm]
  exact mul_le_mul_of_nonneg_right (h K _ w hw) (Real.exp_pos _).le

/-- The geometric series with ratio `exp (-μ)`. -/
theorem inv_one_sub_exp_le {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    (1 - Real.exp (-μ))⁻¹ ≤ 2 / μ := by
  have h2 : Real.exp (-μ) ≤ 1 - μ / 2 := by
    have h3 := Real.add_one_le_exp μ
    have h4 : Real.exp (-μ) * Real.exp μ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 : 1 ≤ (1 - μ / 2) * (1 + μ) := by nlinarith
    by_contra h6
    have h7 := mul_lt_mul_of_pos_right (not_le.mp h6) (Real.exp_pos μ)
    have h8 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - μ / 2)
    linarith
  rw [show 2 / μ = (μ / 2)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) (by linarith)

/-- **The sum over all relative places is bounded by the inverse of the margin.** -/
theorem exists_sum_pairTerm_le (x y : V) (W : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (w : V), ‖w‖ ≤ W →
    ∀ μ : ℝ, 0 < μ → μ ≤ 1 → stepExponent x w ≤ -μ → stepExponent y w ≤ -μ →
      0 ≤ ∑' j : ℤ, pairTerm K x y w j ∧ μ * ∑' j : ℤ, pairTerm K x y w j ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_forwardTerm_le x y W
  obtain ⟨C₂, hC₂, h2⟩ := exists_forwardTerm_le y x W
  refine ⟨C₁ + C₁ * 2 + C₂ * 2, by positivity, fun K w hw μ hμ hμ1 hx hy => ?_⟩
  have hlt : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hhalf (x y : V) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ (K g : ℕ) (w : V), ‖w‖ ≤ W → forwardTerm K x y w g ≤
        C * Real.exp (g * stepExponent y w)) (hy : stepExponent y w ≤ -μ) :
      0 ≤ ∑' g : ℕ, forwardTerm K x y w (g + 1) ∧
        μ * ∑' g : ℕ, forwardTerm K x y w (g + 1) ≤ C * 2 := by
    have h3 := (hasSum_geometric_of_lt_one (Real.exp_pos (-μ)).le hlt).mul_left C
    have h4 : ∑' g : ℕ, forwardTerm K x y w (g + 1) ≤ C * (1 - Real.exp (-μ))⁻¹ := by
      refine hasSum_le (fun g => ?_)
        (hasSum_forwardTerm (hy.trans_lt (by linarith))).summable.hasSum h3
      refine (h K (g + 1) w hw).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have h5 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith [mul_le_mul_of_nonneg_left hy h5]
    refine ⟨tsum_nonneg fun g => forwardTerm_nonneg _ _ _ _ _, ?_⟩
    calc μ * ∑' g : ℕ, forwardTerm K x y w (g + 1) ≤ μ * (C * (2 / μ)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left
            (inv_one_sub_exp_le hμ hμ1) hC)) hμ.le
      _ = C * 2 := by field_simp
  obtain ⟨h3, h4⟩ := hhalf x y hC₁ h1 hy
  obtain ⟨h5, h6⟩ := hhalf y x hC₂ h2 hx
  have h7 := forwardTerm_nonneg K x y w 0
  have h8 : forwardTerm K x y w 0 ≤ C₁ := by simpa using h1 K 0 w hw
  rw [(hasSum_pairTerm (hx.trans_lt (by linarith)) (hy.trans_lt (by linarith))).tsum_eq]
  refine ⟨by positivity, ?_⟩
  have h9 := mul_le_mul_of_nonneg_right hμ1 h7
  linarith

/-- The two-sided record integral of a pair at a drift. -/
def pairMoment (x y w : V) : ℝ :=
  (@blockMoment V _ _ _ (Fin 2) _ univ 0 ![x, y] 1
    ((2 : ℝ) • (w + ∑ i, (![x, y] : Fin 2 → V) i)) ((2 : ℝ) • w)).toReal

/-- **The rate of the sum over the relative places of a pair**: the sum over all relative places
with a finite window tends to the two-sided record integral with an exponential rate in the window.
The error is uniform for bounded critical drifts, up to the square of the margin. -/
def PairSumRate (x y : V) : Prop :=
  ∀ W : ℝ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ w : V, ‖w‖ ≤ W →
    2 * ⟪w, x + y⟫ + ‖x + y‖ ^ 2 = 0 → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → stepExponent x w ≤ -μ →
      stepExponent y w ≤ -μ → ∀ K : ℕ,
        μ ^ 2 * |∑' j : ℤ, pairTerm K x y w j - pairMoment x y w| ≤ C * Real.exp (-(c * K))

/-- The rate of the record of a single label in the window. -/
def SingleRate (x : V) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ K : ℕ, |(windowConst K x).toReal - ‖x‖ ^ 2| ≤ C * Real.exp (-(c * K))

/-- **The rate of the product of the single records.** -/
theorem exists_singleProduct_error {ι : Type*} (s : Finset ι) (a : ι → V)
    (h : ∀ i, SingleRate (a i)) : ∃ C c D : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ D ∧ ∀ K : ℕ,
      |∏ i ∈ s, (windowConst K (a i)).toReal - ∏ i ∈ s, ‖a i‖ ^ 2| ≤ C * Real.exp (-(c * K)) ∧
        |∏ i ∈ s, (windowConst K (a i)).toReal| ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, 1, le_rfl, one_pos, zero_le_one, fun K => by simp⟩
  | insert i s hi ih =>
    obtain ⟨C, c, D, hC, hc, hD, h1⟩ := ih
    obtain ⟨C', c', hC', hc', h2⟩ := h i
    refine ⟨C' * D + ‖a i‖ ^ 2 * C, min c c', (C' + ‖a i‖ ^ 2) * D, by positivity, lt_min hc hc',
      by positivity, fun K => ?_⟩
    obtain ⟨h3, h4⟩ := h1 K
    have h5 := h2 K
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h6 : Real.exp (-(c * K)) ≤ Real.exp (-(min c c' * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hK))
    have h7 : Real.exp (-(c' * K)) ≤ Real.exp (-(min c c' * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hK))
    have h8 : Real.exp (-(c' * K)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hc'.le hK
      linarith)
    set u := (windowConst K (a i)).toReal
    set U := ∏ i ∈ s, (windowConst K (a i)).toReal
    set u' := ‖a i‖ ^ 2
    set U' := ∏ i ∈ s, ‖a i‖ ^ 2
    have hu' : 0 ≤ u' := sq_nonneg _
    rw [prod_insert hi, prod_insert hi]
    constructor
    · rw [show u * U - u' * U' = (u - u') * U + u' * (U - U') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hu']
      calc |u - u'| * |U| + u' * |U - U'| ≤ C' * Real.exp (-(min c c' * K)) * D +
            u' * (C * Real.exp (-(min c c' * K))) := by
            refine add_le_add (mul_le_mul (h5.trans ?_) h4 (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left (h3.trans ?_) hu')
            · exact mul_le_mul_of_nonneg_left h7 hC'
            · exact mul_le_mul_of_nonneg_left h6 hC
        _ = _ := by ring
    · rw [abs_mul]
      refine mul_le_mul ?_ h4 (abs_nonneg _) (by positivity)
      have h9 := abs_le.mp (h5.trans (mul_le_of_le_one_right hC' h8))
      have hu : 0 ≤ u := ENNReal.toReal_nonneg
      rw [abs_of_nonneg hu]
      linarith

end HearingTetrahedra.InsertionGerm
