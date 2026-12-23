import HearingTetrahedra.GermFormula.BlockRecord
import HearingTetrahedra.LowContactFormula.BlockSplit
import HearingTetrahedra.LowContactFormula.BlockTelescope
import HearingTetrahedra.LowContactFormula.BlockTerm

/-!
# The two-sided path

At a critical drift the exponential of the value of a one-sided path at a fixed time
is a density.  Seen from that time, the weighted path is a pair of independent paths
with explicit drifts.
-/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The supremum over `[j, j + 1)` of the exponential of the two-sided path. -/
def lineCell (b : I → V) (w : V) (i : I) (j : ℤ) (z : TwoPaths V) : ℝ≥0∞ :=
  emax 1 (b i) ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w) (Set.Ico (j : ℚ) (j + 1)) z

theorem lineCell_eq (b : I → V) (w : V) (i : I) (j : ℤ) (z : TwoPaths V) : lineCell b w i j z =
    ⨆ q : UnitTime, ENNReal.ofReal (Real.exp
      ⟪b i, GermFormula.BlockAmplitude.value ((2 : ℝ) • (w + ∑ l, b l)) ((2 : ℝ) • w) ((j : ℚ) + q) z⟫) := by
  rw [lineCell, emax]
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun q => ?_)
  · have h1 := s.2.1
    have h2 := s.2.2
    refine le_iSup_of_le ⟨s.1 - j, by linarith, by linarith⟩ (le_of_eq ?_)
    rw [add_sub_cancel, one_mul]
  · have h1 := q.2.1
    have h2 := q.2.2
    refine le_iSup_of_le (⟨(j : ℚ) + q, by constructor <;> linarith⟩ :
      Set.Ico (j : ℚ) (j + 1)) (le_of_eq ?_)
    rw [one_mul]

@[fun_prop]
theorem measurable_lineCell (b : I → V) (w : V) (i : I) (j : ℤ) : Measurable (lineCell b w i j) :=
    by
  borelize V
  exact measurable_emax _ _ _ _ _

/-- The drift of the two-sided path in the direction of a label. -/
private def lineDrift (b : I → V) (w : V) (i : I) (s : ℝ) : ℝ :=
  if s < 0 then 2 * s * ⟪w + ∑ l, b l, b i⟫ else 2 * s * ⟪w, b i⟫

/-- Inner products of increments with a common base. -/
private theorem inner_based {n s t : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ n + s) (ht : 0 ≤ n + t) (x y : V) :
    ⟪increment (n + s) n x, increment (n + t) n y⟫ =
      2 * (min s t - min s 0 - min 0 t) * ⟪x, y⟫ := by
  rw [inner_increment hs hn ht hn, min_add_add_left, min_self]
  have h1 : min (n + s) n = n + min s 0 := by rw [← min_add_add_left, add_zero]
  have h2 : min n (n + t) = n + min 0 t := by rw [← min_add_add_left, add_zero]
  rw [h1, h2]
  ring

/-- The time of a point of a cell, seen from the time `n`. -/
private def seenTime (n : ℕ) (p : I × (ℕ × UnitTime)) : ℝ := (p.2.1 : ℝ) + ((p.2.2 : ℚ) : ℝ) - n

/-- The functional of the suprema of a family of values over the cells. -/
private def cellValue (G : (I → ℕ → ℝ≥0∞) → ℝ≥0∞) (y : I × (ℕ × UnitTime) → ℝ) : ℝ≥0∞ :=
  G fun i j => ⨆ q : UnitTime, ENNReal.ofReal (Real.exp (y (i, (j, q))))

omit [Fintype I] in
private theorem measurable_cellValue {G : (I → ℕ → ℝ≥0∞) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (cellValue G) :=
  hG.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    Measurable.iSup fun q => ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_pi_apply (i, (j, q)))))

omit [Fintype I] in
private theorem seenTime_nonneg (n : ℕ) (p : I × (ℕ × UnitTime)) : 0 ≤ (n : ℝ) + seenTime n p := by
  have h0 : (0 : ℝ) ≤ (p.2.2 : ℚ) := by exact_mod_cast p.2.2.2.1
  rw [seenTime, add_sub_cancel]
  positivity

/-- The value at the time `n` is extracted as an exponential factor. -/
private theorem ae_freeCell_extract (b : I → V) (w : V) (n : ℕ) {G : (I → ℕ → ℝ≥0∞) → ℝ≥0∞}
    (hhom : ∀ (c : I → ℝ≥0∞) (x : I → ℕ → ℝ≥0∞), (∀ i, c i ≠ ⊤) →
      G (fun i j => c i * x i j) = (∏ i, c i) * G x) :
    ∀ᵐ ω ∂bridgeProb V, G (fun i j => freeCell w (b i) j ω) =
      ENNReal.ofReal (Real.exp (2 * n * ⟪w, ∑ i, b i⟫)) *
        (ENNReal.ofReal (Real.exp (noise (timeBasis V) (increment (n : ℝ) 0 (∑ i, b i)) ω)) *
          cellValue G fun p => noise (timeBasis V) (increment (n + seenTime n p) n (b p.1)) ω +
            2 * seenTime n p * ⟪w, b p.1⟫) := by
  have := Finite.to_countable (α := I)
  have h2 : ∀ᵐ ω ∂bridgeProb V, ∀ p : I × (ℕ × UnitTime),
      noise (timeBasis V) (increment (n + seenTime n p) n (b p.1)) ω =
        noise (timeBasis V) (increment (n + seenTime n p) 0 (b p.1)) ω -
          noise (timeBasis V) (increment (n : ℝ) 0 (b p.1)) ω :=
    ae_all_iff.mpr fun p => by
      rw [← increment_sub_start]
      exact noise_sub (timeBasis V) _ _
  have h3 : increment (n : ℝ) 0 (∑ i, b i) = ∑ i, increment (n : ℝ) 0 (b i) := by
    simp only [increment, inner_sum, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_comm
  filter_upwards [h2, ae_noise_sum (timeBasis V) fun i => increment (n : ℝ) 0 (b i)] with ω h4 h5
  rw [h3, h5, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, cellValue,
    ← hhom _ _ fun i => ENNReal.ofReal_ne_top]
  refine congrArg G (funext fun i => funext fun j => ?_)
  rw [freeCell, ENNReal.mul_iSup]
  refine iSup_congr fun q => ?_
  have h6 : (n : ℝ) + seenTime n (i, (j, q)) = j + (q : ℚ) := by
    simp only [seenTime]
    ring
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h4, h6, freeValue]
  congr 2
  simp only [seenTime]
  ring

/-- The path with the drift of the two-sided path. -/
private theorem lintegral_freeCell_drift {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0)
    (n : ℕ) {G : (I → ℕ → ℝ≥0∞) → ℝ≥0∞} (hG : Measurable G)
    (hhom : ∀ (c : I → ℝ≥0∞) (x : I → ℕ → ℝ≥0∞), (∀ i, c i ≠ ⊤) →
      G (fun i j => c i * x i j) = (∏ i, c i) * G x) :
    ∫⁻ ω, G (fun i j => freeCell w (b i) j ω) ∂bridgeProb V =
      ∫⁻ ω, cellValue G (fun p => noise (timeBasis V) (increment (n + seenTime n p) n (b p.1)) ω +
        lineDrift b w p.1 (seenTime n p)) ∂bridgeProb V := by
  have := Finite.to_countable (α := I)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hF : Measurable fun y : I × (ℕ × UnitTime) → ℝ =>
      cellValue G fun p => y p + 2 * seenTime n p * ⟪w, b p.1⟫ :=
    (measurable_cellValue hG).comp
      (measurable_pi_lambda _ fun p => (measurable_pi_apply p).add_const _)
  rw [lintegral_congr_ae (ae_freeCell_extract b w n hhom),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := lintegral_exp_noise_mul (timeBasis V) (increment (n : ℝ) 0 (∑ i, b i))
    (fun p : I × (ℕ × UnitTime) => increment (n + seenTime n p) n (b p.1)) hF
  refine (congrArg _ h1).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h2 : 2 * (n : ℝ) * ⟪w, ∑ i, b i⟫ + ‖increment (n : ℝ) 0 (∑ i, b i)‖ ^ 2 / 2 = 0 := by
    rw [subsetExponent] at hcrit
    rw [← real_inner_self_eq_norm_sq, inner_start hn hn, min_self, real_inner_self_eq_norm_sq]
    linear_combination (n : ℝ) * hcrit
  rw [h2, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine lintegral_congr fun ω => congrArg (cellValue G) (funext fun p => ?_)
  rw [add_assoc]
  congr 1
  have hp := seenTime_nonneg n p
  rw [inner_increment hn le_rfl hp hn, min_eq_left hp, min_eq_left hn, min_self, lineDrift,
    inner_add_left]
  split_ifs with h
  · rw [min_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith)]
    ring

omit [Fintype I] in
/-- The increments before and after the time `n` are two independent paths. -/
private theorem lintegral_two_halves (b : I → V) (n : ℕ) {R : (I × (ℕ × UnitTime) → ℝ) → ℝ≥0∞}
    (hR : Measurable R) :
    ∫⁻ ω, R (fun p => noise (timeBasis V) (increment (n + seenTime n p) n (b p.1)) ω)
      ∂bridgeProb V = ∫⁻ z, R (fun p => if seenTime n p < 0 then
        noise (timeBasis V) (increment (-seenTime n p) 0 (b p.1)) z.1 else
          noise (timeBasis V) (increment (seenTime n p) 0 (b p.1)) z.2) ∂twoPathLaw V := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hns := seenTime_nonneg (I := I) n
  have hF : Measurable fun y : (I × (ℕ × UnitTime) → ℝ) × (I × (ℕ × UnitTime) → ℝ) =>
      R fun p => if seenTime n p < 0 then y.1 p else y.2 p :=
    hR.comp (measurable_pi_lambda _ fun p => by
      by_cases hp : seenTime n p < 0
      · simp only [if_pos hp]
        exact (measurable_pi_apply p).comp measurable_fst
      · simp only [if_neg hp]
        exact (measurable_pi_apply p).comp measurable_snd)
  have h4 := lintegral_noise_sum (timeBasis V)
    (k₁ := fun p : I × (ℕ × UnitTime) => if seenTime n p < 0 then
      increment (n + seenTime n p) n (b p.1) else 0)
    (k₁' := fun p => if seenTime n p < 0 then increment (-seenTime n p) 0 (b p.1) else 0)
    (k₂ := fun p : I × (ℕ × UnitTime) => if seenTime n p < 0 then 0 else
      increment (n + seenTime n p) n (b p.1))
    (k₂' := fun p => if seenTime n p < 0 then 0 else increment (seenTime n p) 0 (b p.1))
    (fun p q => by
      split_ifs with hp hq hq
      · rw [inner_based hn (hns p) (hns q), inner_start (by linarith) (by linarith),
          min_eq_left hp.le, min_eq_right hq.le]
        congr 2
        rcases le_total (seenTime n p) (seenTime n q) with h | h
        · rw [min_eq_left h, min_eq_right (by linarith)]
          ring
        · rw [min_eq_right h, min_eq_left (by linarith)]
          ring
      · simp only [inner_zero_right]
      · simp only [inner_zero_left]
      · simp only [inner_zero_left])
    (fun p q => by
      split_ifs with hp hq hq
      · simp only [inner_zero_left]
      · simp only [inner_zero_left]
      · simp only [inner_zero_right]
      · rw [inner_based hn (hns p) (hns q), inner_start (by linarith) (by linarith),
          min_eq_right (a := seenTime n p) (b := 0) (by linarith),
          min_eq_left (a := 0) (b := seenTime n q) (by linarith)]
        ring)
    (fun p q => by
      split_ifs with hp hq hq
      · simp only [inner_zero_right]
      · rw [inner_based hn (hns p) (hns q),
          min_eq_left (a := seenTime n p) (b := seenTime n q) (by linarith),
          min_eq_left (a := seenTime n p) (b := 0) (by linarith),
          min_eq_left (a := 0) (b := seenTime n q) (by linarith)]
        ring
      · simp only [inner_zero_left]
      · simp only [inner_zero_left]) hF
  refine Eq.trans (lintegral_congr fun ω => congrArg R (funext fun p => ?_))
    (h4.trans (lintegral_congr fun z => congrArg R (funext fun p => ?_)))
  · by_cases hp : seenTime n p < 0 <;> simp only [hp, if_true, if_false]
  · by_cases hp : seenTime n p < 0 <;> simp only [hp, if_true, if_false]

/-- The values of the two motions in the directions of the labels. -/
private theorem ae_motion_values (b : I → V) (n : ℕ) : ∀ᵐ z ∂twoPathLaw V,
    (∀ p : I × (ℕ × UnitTime), ⟪b p.1, motion (-seenTime n p) z.1⟫ =
      noise (timeBasis V) (increment (-seenTime n p) 0 (b p.1)) z.1) ∧
      ∀ p : I × (ℕ × UnitTime), ⟪b p.1, motion (seenTime n p) z.2⟫ =
        noise (timeBasis V) (increment (seenTime n p) 0 (b p.1)) z.2 := by
  have := Finite.to_countable (α := I)
  have h6 (t : ℝ) (x : V) : ∀ᵐ ω ∂bridgeProb V,
      ⟪x, motion t ω⟫ = noise (timeBasis V) (increment t 0 x) ω := by
    filter_upwards [inner_motion_sub t 0 x] with ω h7
    rw [← h7, motion_zero, sub_zero, real_inner_comm]
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun p => h6 _ _)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun p => h6 _ _))

/-- **The path seen from an integer time.** -/
theorem lintegral_freeCell_eq {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0) (n : ℕ)
    {G : (I → ℕ → ℝ≥0∞) → ℝ≥0∞} (hG : Measurable G)
    (hhom : ∀ (c : I → ℝ≥0∞) (x : I → ℕ → ℝ≥0∞), (∀ i, c i ≠ ⊤) →
      G (fun i j => c i * x i j) = (∏ i, c i) * G x) :
    ∫⁻ ω, G (fun i j => freeCell w (b i) j ω) ∂bridgeProb V =
      ∫⁻ z, G (fun i j => lineCell b w i (j - n) z) ∂twoPathLaw V := by
  rw [lintegral_freeCell_drift hcrit n hG hhom]
  have hR : Measurable fun y : I × (ℕ × UnitTime) → ℝ =>
      cellValue G fun p => y p + lineDrift b w p.1 (seenTime n p) :=
    (measurable_cellValue hG).comp
      (measurable_pi_lambda _ fun p => (measurable_pi_apply p).add_const _)
  refine (lintegral_two_halves b n hR).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_motion_values b n] with z h6
  rw [cellValue]
  refine congrArg G (funext fun i => funext fun j => ?_)
  rw [lineCell_eq]
  refine iSup_congr fun q => ?_
  have hsq : (((((j : ℤ) - (n : ℤ) : ℤ) : ℚ) + (q : ℚ) : ℚ) : ℝ) = seenTime n (i, (j, q)) := by
    simp only [seenTime]
    push_cast
    ring
  have hiff : (((j : ℤ) - (n : ℤ) : ℤ) : ℚ) + (q : ℚ) < 0 ↔ seenTime n (i, (j, q)) < 0 := by
    rw [← hsq]
    exact_mod_cast Iff.rfl
  congr 2
  rw [GermFormula.BlockAmplitude.value, lineDrift]
  by_cases hp : seenTime n (i, (j, q)) < 0
  · rw [if_pos hp, if_pos hp, if_pos (hiff.mpr hp), hsq, inner_add_right, h6.1 (i, (j, q)),
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (b i)]
    ring
  · rw [if_neg hp, if_neg hp, if_neg fun h => hp (hiff.mp h), hsq, inner_add_right,
      h6.2 (i, (j, q)), real_inner_smul_right, real_inner_smul_right, real_inner_comm (b i)]
    ring

end HearingTetrahedra.LowContactFormula
