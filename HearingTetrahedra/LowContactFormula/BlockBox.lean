import HearingTetrahedra.LowContactFormula.BlockSum

/-!
# Block sums over finite boxes

At a fixed margin the sum over all relative places may be replaced by the sum over any
finite set of places containing all places of spread at most the window.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- **Block sums over finite sets of places**, at a fixed margin. -/
theorem exists_blockBox_error (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (W : ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ w : V, ‖w‖ ≤ W →
      subsetExponent b w univ = 0 →
        (∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ) →
        ∀ (K : ℕ) (G : Finset {g : I → ℤ // g p = 0}),
          (∀ g : {g : I → ℤ // g p = 0}, (∀ i, |g.1 i| ≤ K) → g ∈ G) →
          |∑ g ∈ G, blockTerm K b w g -
            (blockMoment univ p b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w)).toReal| ≤
              C * Real.exp (-(c * K)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := exists_blockSum_error p hb W
  obtain ⟨C₂, hC₂, h₂⟩ := exists_blockTerm_le b W
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  have hn' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  -- a summable majorant with half the rate
  let M : (I → ℤ) → ℝ≥0∞ := fun g => ∏ i, placeWeight I μ (g i)
  have hM : ∑' g : {g : I → ℤ // g p = 0}, M g.1 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective M)
    rw [tsum_prod_apply fun (_ : I) n => placeWeight I μ n]
    exact ENNReal.prod_ne_top fun i _ =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_placeWeight_le p hμ hμ1)
  let D := (∑' g : {g : I → ℤ // g p = 0}, M g.1).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨C₁ / μ ^ Fintype.card I + C₂ * D, min c₁ (μ / 2), by positivity,
    lt_min hc₁ (by positivity), fun w hw hcrit hJ K G hG => ?_⟩
  obtain ⟨hsum, herr⟩ := (h₁ w hw hcrit μ hμ hμ1 hJ).2 K
  -- the places outside the box
  have hout (g : {g : I → ℤ // g p = 0}) (hg : g ∉ G) :
      blockTerm K b w g ≤ C₂ * Real.exp (-(μ / 2 * K)) * (M g.1).toReal := by
    obtain ⟨j, hj⟩ : ∃ j, (K : ℤ) < |g.1 j| := by
      by_contra h
      push Not at h
      exact hg (hG g h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => |(g.1 i : ℝ)|) ⟨p, mem_univ p⟩
    have h3 := (h₂ w K g.1 hw hcrit μ hμ.le hJ i p).2
    rw [g.2, Int.cast_zero, sub_zero] at h3
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    simp only [M]
    rw [ENNReal.toReal_prod]
    simp only [placeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4 : (K : ℝ) < |(g.1 j : ℝ)| := by exact_mod_cast hj
    have h5 := hi j (mem_univ j)
    have h6 : ∑ l, -(μ / (2 * Fintype.card I)) * |(g.1 l : ℝ)| ≥ -(μ / 2 * |(g.1 i : ℝ)|) := by
      have h7 := Finset.sum_le_card_nsmul univ (fun l => |(g.1 l : ℝ)|) _ hi
      rw [card_univ, nsmul_eq_mul] at h7
      rw [← Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ μ / (2 * Fintype.card I))
      have h9 : μ / (2 * Fintype.card I) * (Fintype.card I * |(g.1 i : ℝ)|) =
          μ / 2 * |(g.1 i : ℝ)| := by field_simp
      rw [h9] at h8
      linarith
    have h7 : μ / 2 * K ≤ μ / 2 * |(g.1 i : ℝ)| :=
      mul_le_mul_of_nonneg_left (h4.le.trans h5) (by positivity)
    linarith
  have hMs : Summable fun g : {g : I → ℤ // g p = 0} => (M g.1).toReal := ENNReal.summable_toReal hM
  have h3 := hsum.sum_add_tsum_compl (s := G)
  have h4 : ∑' g : ↑((G : Set {g : I → ℤ // g p = 0})ᶜ), blockTerm K b w g.1 ≤
      C₂ * Real.exp (-(μ / 2 * K)) * D := by
    have h5 : ∑' g : ↑((G : Set {g : I → ℤ // g p = 0})ᶜ), blockTerm K b w g.1 ≤
        ∑' g : ↑((G : Set {g : I → ℤ // g p = 0})ᶜ),
          C₂ * Real.exp (-(μ / 2 * K)) * (M g.1.1).toReal :=
      (hsum.subtype _).tsum_le_tsum (fun g => hout g.1 g.2) ((hMs.mul_left _).subtype _)
    refine h5.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : D = ∑' g : {g : I → ℤ // g p = 0}, (M g.1).toReal :=
      ENNReal.tsum_toReal_eq fun g => ENNReal.ne_top_of_tsum_ne_top hM g
    rw [h6]
    exact hMs.tsum_subtype_le _ _ fun g => ENNReal.toReal_nonneg
  have h5 : 0 ≤ ∑' g : ↑((G : Set {g : I → ℤ // g p = 0})ᶜ), blockTerm K b w g.1 :=
    tsum_nonneg fun g => blockTerm_nonneg _ _ _ _
  set B := (blockMoment univ p b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w)).toReal
  set A := ∑' g : {g : I → ℤ // g p = 0}, blockTerm K b w g
  have hμn : 0 < μ ^ Fintype.card I := by positivity
  have h6 : |A - B| ≤ C₁ / μ ^ Fintype.card I * Real.exp (-(c₁ * K)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμn, mul_comm]
    exact herr
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have h7 : Real.exp (-(c₁ * K)) ≤ Real.exp (-(min c₁ (μ / 2) * K)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hK))
  have h8 : Real.exp (-(μ / 2 * K)) ≤ Real.exp (-(min c₁ (μ / 2) * K)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hK))
  have h9 : ∑ g ∈ G, blockTerm K b w g - B = (A - B) -
      ∑' g : ↑((G : Set {g : I → ℤ // g p = 0})ᶜ), blockTerm K b w g.1 := by
    rw [← h3]
    ring
  rw [h9]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h5, add_mul]
  refine add_le_add (h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))) (h4.trans ?_)
  calc C₂ * Real.exp (-(μ / 2 * K)) * D = C₂ * D * Real.exp (-(μ / 2 * K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)

end HearingTetrahedra.LowContactFormula
