import HearingTetrahedra.GermFormula.BlockSingletonRecord
import HearingTetrahedra.InsertionGerm.PairBounds
import HearingTetrahedra.LowContactFormula.BlockSum

/-!
# Rates of the sums over the relative places

The rate for the sum over the relative places of a block with finite windows, applied to one label
and to a pair of labels.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw GermFormula.BlockAmplitude LowContactFormula

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The terms of a pair are the terms of a block of two labels. -/
theorem blockTerm_pair {K : ℕ} {x y w : V} (hcrit : 2 * ⟪w, x + y⟫ + ‖x + y‖ ^ 2 = 0) (n : ℤ) :
    blockTerm K ![x, y] w ![0, n] = pairTerm K x y w n := by
  have hc : subsetExponent ![x, y] w univ = 0 := by
    rw [subsetExponent, Fin.sum_univ_two]
    exact hcrit
  have h0 := hcrit
  rw [inner_add_right, norm_add_sq_real] at h0
  have hexp (s t : ℕ) : placeExponent ![x, y] w ![s, t] =
      2 * s * ⟪w, x⟫ + 2 * t * ⟪w, y⟫ + (s * ‖x‖ ^ 2 + min (s : ℝ) t * ⟪x, y⟫ +
        (min (t : ℝ) s * ⟪x, y⟫ + t * ‖y‖ ^ 2)) := by
    simp only [placeExponent, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      min_self, real_inner_self_eq_norm_sq, real_inner_comm x y]
  cases n with
  | ofNat g =>
    have hS (i : Fin 2) : K ≤ (![K, K + g] : Fin 2 → ℕ) i := by
      fin_cases i <;> simp
    have h1 := blockTerm_eq (S := ![K, K + g]) (g := ![0, (g : ℤ)]) hc hS fun i j => by
      fin_cases i <;> fin_cases j <;> simp
    rw [show Int.ofNat g = (g : ℤ) from rfl, ← h1, hexp]
    change _ = forwardTerm K x y w g
    rw [forwardTerm, pairRecord, recordMean]
    congr 2
    rw [stepExponent]
    push_cast
    have h2 : (0 : ℝ) ≤ g := g.cast_nonneg
    rw [min_eq_left (by linarith), min_eq_right (by linarith)]
    linear_combination (K : ℝ) * h0
  | negSucc g =>
    have hS (i : Fin 2) : K ≤ (![K + (g + 1), K] : Fin 2 → ℕ) i := by
      fin_cases i <;> simp
    have h1 := blockTerm_eq (S := ![K + (g + 1), K]) (g := ![0, Int.negSucc g]) hc hS fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Int.negSucc_eq]
    rw [← h1, hexp]
    change _ = forwardTerm K y x w (g + 1)
    rw [forwardTerm, pairRecord, recordMean_swap, recordMean]
    congr 2
    rw [stepExponent]
    push_cast
    have h2 : (0 : ℝ) ≤ g := g.cast_nonneg
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    linear_combination (K : ℝ) * h0

/-- **The rate of the sum over the relative places of a pair.** -/
theorem pairSumRate {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : PairSumRate x y := by
  intro W
  have hb : ∀ i, (![x, y] : Fin 2 → V) i ≠ 0 := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  obtain ⟨C, c, hC, hc, h⟩ := exists_pairSum_error hb W
  refine ⟨C, c, hC, hc, fun w hw hcrit μ hμ hμ1 hxμ hyμ K => ?_⟩
  have hc' : subsetExponent ![x, y] w univ = 0 := by
    rw [subsetExponent, Fin.sum_univ_two]
    exact hcrit
  obtain ⟨-, h1⟩ := h w hw hc' μ hμ hμ1 fun i => by
    fin_cases i
    · exact hxμ
    · exact hyμ
  have h2 := (h1 K).2
  simp only [blockTerm_pair hcrit] at h2
  exact h2

/-- **The rate of the record of a single label.** -/
theorem singleRate {x : V} (hx : x ≠ 0) : SingleRate x := by
  borelize V
  let b : Fin 1 → V := fun _ => x
  let w : V := (-(1 / 2 : ℝ)) • x
  have hwx : 2 * ⟪w, x⟫ = -‖x‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hcrit : subsetExponent b w univ = 0 := by
    rw [subsetExponent, Fin.sum_univ_one, hwx, neg_add_cancel]
  obtain ⟨C, c, hC, hc, h⟩ := exists_blockSum_error (0 : Fin 1) (b := b) (fun _ => hx) ‖w‖
  obtain ⟨-, h1⟩ := h w le_rfl hcrit 1 one_pos le_rfl fun J hJ hJ' => by
    obtain ⟨i, hi⟩ := hJ
    exact absurd (eq_univ_iff_forall.mpr fun j => Subsingleton.elim i j ▸ hi) hJ'
  refine ⟨C, c, hC, hc, fun K => ?_⟩
  have h2 := (h1 K).2
  rw [one_pow, one_mul] at h2
  have hsum : ∑' g : {g : Fin 1 → ℤ // g 0 = 0}, blockTerm K b w g =
      (windowConst K x).toReal := by
    rw [tsum_eq_single (⟨fun _ => 0, rfl⟩ : {g : Fin 1 → ℤ // g 0 = 0}) fun g hg => absurd
      (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact g.2)) hg]
    rw [← blockTerm_eq (S := fun _ => K) hcrit (fun _ => le_rfl) fun i j => by simp]
    have h3 : placeExponent b w (fun _ => K) = 0 := by
      simp only [placeExponent, Fin.sum_univ_one, min_self]
      change 2 * (K : ℝ) * ⟪w, x⟫ + K * ⟪x, x⟫ = 0
      rw [real_inner_self_eq_norm_sq]
      linear_combination (K : ℝ) * hwx
    rw [h3, Real.exp_zero, one_mul]
    congr 1
    exact lintegral_shortRecord_single b le_rfl hwx
  have hmom : blockMoment univ (0 : Fin 1) b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w) =
      ENNReal.ofReal (‖x‖ ^ 2) := by
    have h3 := singleton_record (0 : Fin 1) b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w)
      (by rwa [one_smul]) (by
        rw [one_mul, one_smul, Fin.sum_univ_one, real_inner_smul_right, inner_add_right,
          real_inner_comm w (b 0), real_inner_self_eq_norm_sq]
        linear_combination hwx) (by
        rw [one_mul, one_smul, real_inner_smul_right, real_inner_comm w (b 0)]
        exact hwx)
    rw [one_smul] at h3
    exact h3
  rw [hsum, hmom, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  exact h2

end HearingTetrahedra.InsertionGerm
