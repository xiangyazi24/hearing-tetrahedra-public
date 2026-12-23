import HearingTetrahedra.Wave.RowEvaluation.ChainData

/-!
# Bounds for the chain of a carrier

The terms of the chain are integrable for products of apertures. The bounds grow like a power of
the frequency and decay in the dual frequency.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace ChainData

variable {r : ℕ} {D : ChainData r}

/-- A product of continuous functions with compact support, one for each mark, is measurable,
bounded, and vanishes outside a box. -/
theorem product_facts {Z : Fin (r + 3) → Point → ℂ}
    (hZ : ∀ j, Continuous (Z j) ∧ HasCompactSupport (Z j)) :
    Measurable (fun x : Fin (r + 3) → Point => ∏ j, Z j (x j)) ∧ ∃ R C : ℝ, 0 ≤ C ∧
      (∀ x : Fin (r + 3) → Point, ‖∏ j, Z j (x j)‖ ≤ C) ∧
        ∀ x ∉ positionBox (r + 2) R, ∏ j, Z j (x j) = 0 := by
  refine ⟨Finset.measurable_fun_prod _ fun j _ => (hZ j).1.measurable.comp (measurable_pi_apply j),
    ?_⟩
  choose C hC using fun j => (hZ j).1.bounded_above_of_compact_support (hZ j).2
  choose R hR using fun j => (hZ j).2.isCompact.isBounded.exists_norm_le
  have hC0 (j) : 0 ≤ C j := (norm_nonneg _).trans (hC j 0)
  refine ⟨∑ j, |R j|, ∏ j, C j, Finset.prod_nonneg fun j _ => hC0 j, fun x => ?_, fun x hx => ?_⟩
  · rw [norm_prod]
    exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hC j _
  · by_contra h0
    refine hx fun j _ => mem_closedBall_zero_iff.mpr ?_
    have h1 : Z j (x j) ≠ 0 := fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ j) h)
    exact (hR j _ (subset_tsupport _ h1)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |R j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))

/-- The terms of the chain are integrable for a product of apertures. -/
theorem Admissible.integrable_terms (h : D.Admissible) (hreg : ∀ j, (D.modes j).Regular)
    {Z : Fin (r + 3) → Point → ℂ} (hZ : ∀ j, Continuous (Z j) ∧ HasCompactSupport (Z j))
    (τ l : ℝ) : Integrable (fun n => (∏ j, D.test τ l j ((D.modes j).frequency (n j))) *
      chainCoef D.modes (fun x => ∏ i, Z i (x i)) n) (chainMeasure D.modes) := by
  obtain ⟨_, hl, hg, hgc, _⟩ := h.complex
  obtain ⟨A, hA, hb⟩ := exists_splitLaw_bound hg hgc (fun j => (hl j).1) (fun j => (hl j).2)
    (Fin.last (r + 2)) 0
  obtain ⟨hm, R, C, hC, h1, h2⟩ := product_facts hZ
  exact integrable_chainForm hreg (fun j => measurable_timeTest (h.splitLaw_facts τ j).1
    (h.splitLaw_facts τ j).2 l) (fun j => mul_nonneg hA (by split_ifs <;> positivity))
    (fun j q => hb τ l q j) hm hC h1 h2

/-- The bounds for all gaps after the first, for a family of apertures. -/
theorem Admissible.exists_family_bound (h : D.Admissible) {Z : Fin (r + 3) → Point → ℂ}
    (hZ : ∀ j, Continuous (Z j) ∧ HasCompactSupport (Z j)) : ∃ B M C : ℝ, 0 ≤ C ∧
      ∀ τ l : ℝ, 1 ≤ l → PathBound (fun j => D.modes j.succ) (fun j => D.test τ l j.succ)
        (fun j => Z j.succ) B M ∧ ∫ x, ‖Z 0 x‖ ≤ M ∧
          M * ∏ j : Fin (r + 2), ((∫ a, ‖D.test τ l j.succ ((D.modes j.succ).frequency a)‖
            ∂(D.modes j.succ).measure) * (B * B * M)) ≤
              C * l ^ (6 * (r + 2)) * (1 + τ ^ 2)⁻¹ := by
  obtain ⟨A, hA, ht⟩ := h.exists_test_bound
  choose B hB0 hB using fun j => exists_mode_bound (h.byImages j) (D.fullPlace j.succ)
  let B' := ∑ j, B j
  let M' := ∑ j, ∫ x, ‖Z j x‖
  have hI (j) : 0 ≤ ∫ x, ‖Z j x‖ := integral_nonneg fun x => norm_nonneg _
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun j _ => hB0 j
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun j _ => hI j
  have hle (j) : ∫ x, ‖Z j x‖ ≤ M' :=
    Finset.single_le_sum (f := fun j => ∫ x, ‖Z j x‖) (fun j _ => hI j) (Finset.mem_univ j)
  refine ⟨B', M', M' * (A * (B' * B' * M')) ^ (r + 2), by positivity, fun τ l hl =>
    ⟨⟨hB', hM', fun j a x => ?_, fun j => (hZ _).1.measurable, fun j =>
      (hZ _).1.integrable_of_hasCompactSupport (hZ _).2, fun j => hle _, fun j => (ht τ l hl j).1,
        fun j => (ht τ l hl j).2.1⟩, hle 0, ?_⟩⟩
  · exact (hB j a x).trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ j))
  · have h1 : ∏ j : Fin (r + 2), ((∫ a, ‖D.test τ l j.succ ((D.modes j.succ).frequency a)‖
        ∂(D.modes j.succ).measure) * (B' * B' * M')) ≤ ∏ j : Fin (r + 2),
          (A * (B' * B' * M') * l ^ 6 * if j = Fin.last (r + 1) then (1 + τ ^ 2)⁻¹ else 1) := by
      refine Finset.prod_le_prod (fun j _ => mul_nonneg (integral_nonneg fun a => norm_nonneg _)
        (by positivity)) fun j _ => ?_
      refine (mul_le_mul_of_nonneg_right (ht τ l hl j).2.2 (by positivity)).trans_eq ?_
      ring
    refine (mul_le_mul_of_nonneg_left h1 hM').trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq' Finset.univ (Fin.last (r + 1)), if_pos (Finset.mem_univ _), mul_pow,
      ← pow_mul]
    ring

/-- The chain for a product of apertures, up to rapid decay. -/
theorem Admissible.exists_product_bound (h : D.Admissible) (hreg : ∀ j, (D.modes j).Regular)
    {Z : Fin (r + 3) → Point → ℂ} (hZ : ∀ j, Continuous (Z j) ∧ HasCompactSupport (Z j))
    {K : ℝ → Point × Point → ℂ} (hK : ∀ l, Measurable (K l)) (hKb : ∀ l, ∃ c, ∀ z, ‖K l z‖ ≤ c)
    (hgap : ∀ N : ℕ, ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l → FirstGap (D.modes 0)
      (D.modes (0 : Fin (r + 2)).succ) (D.modes (Fin.last (r + 2))) (D.test τ l 0) (K l) (C / l ^ N)
        (Z (0 : Fin (r + 2)).succ) (Z 0)) (N : ℕ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖chainForm D.modes (D.test τ l) (fun x => ∏ i, Z i (x i)) - ∫ z, Z 0 z *
        gapOp (D.modes (Fin.last (r + 2))) (D.test τ l (Fin.last (r + 2))) (fun y =>
          Z (Fin.last (r + 2)) y * sentWave D.modes (D.test τ l) Z (K l) z y) z‖ ≤
            C * (1 + τ ^ 2)⁻¹ / l ^ N := by
  obtain ⟨B, M, C, hC, hP⟩ := h.exists_family_bound hZ
  obtain ⟨C', l₀, hC', hg⟩ := hgap (N + 6 * (r + 2))
  refine ⟨C' * C, max l₀ 1, by positivity, le_max_right _ _, fun τ l hl => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := one_pos.trans_le hl1
  obtain ⟨h1, h2, h3⟩ := hP τ l hl1
  obtain ⟨c, hc⟩ := hKb l
  refine (norm_chain_product_le h1 (hZ 0).1.measurable ((hZ 0).1.integrable_of_hasCompactSupport
    (hZ 0).2) h2 (h.integrable_terms hreg hZ τ l) (hK l) hc (by positivity)
      (hg τ l ((le_max_left _ _).trans hl))).trans ?_
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

end ChainData

end HearingTetrahedra.Wave.RowEvaluation
