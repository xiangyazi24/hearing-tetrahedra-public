import HearingTetrahedra.Wave.RowEvaluation.ImageBounds

/-!
# Linearity and bounds for successive gaps

The composition of the operators of successive gaps is linear and bounded in the supremum norm.
For gaps treated by images the bound grows at most like a power of the frequency.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {B M : ℝ}

/-- The composition is bounded in the supremum norm. -/
theorem norm_pathOp_le : ∀ {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ}, PathBound F t X B M → ∀ {h : Point → ℂ} {H : ℝ}, 0 ≤ H →
      (∀ y, ‖h y‖ ≤ H) → ∀ z, ‖pathOp r F t X h z‖ ≤
        (∏ j, ((∫ a, ‖t j ((F j).frequency a)‖ ∂(F j).measure) * (B * B * M))) * H
  | 0, _, _, _, _, _, _, _, hH, z => by simpa [pathOp] using hH z
  | r + 1, F, t, X, hP, h, H, hH0, hH, z => by
    have hT0 : 0 ≤ ∫ a, ‖t 0 ((F 0).frequency a)‖ ∂(F 0).measure :=
      integral_nonneg fun a => norm_nonneg _
    have hc : 0 ≤ B * B * M := mul_nonneg (mul_nonneg hP.1 hP.1) hP.2
    refine (norm_pathOp_le hP.tail (mul_nonneg (mul_nonneg hT0 hc) hH0)
      (norm_gapOp_le hP.1 (hP.3 0) (hP.8 0) (hP.5 0) (hP.6 0) hH0 hH) z).trans_eq ?_
    rw [Fin.prod_univ_succ]
    ring

/-- The composition is homogeneous. -/
theorem pathOp_mul_const : ∀ {r : ℕ} (F : Fin r → GapModes) (t : Fin r → ℝ → ℂ)
    (X : Fin r → Point → ℂ) (h : Point → ℂ) (b : ℂ) (z : Point),
      pathOp r F t X (fun y => h y * b) z = pathOp r F t X h z * b
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, F, t, X, h, b, z => by
    have h1 : (gapOp (F 0) (t 0) fun y => X 0 y * (h y * b)) =
        fun y => gapOp (F 0) (t 0) (fun y => X 0 y * h y) y * b := by
      funext y
      rw [← gapOp_mul_const]
      simp only [mul_assoc]
    simp only [pathOp]
    rw [h1]
    exact pathOp_mul_const _ _ _ _ b z

/-- The composition is additive on bounded measurable functions. -/
theorem pathOp_add : ∀ {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ}, PathBound F t X B M → ∀ {h h' : Point → ℂ}, Measurable h →
      Measurable h' → ∀ {H : ℝ}, 0 ≤ H → (∀ y, ‖h y‖ ≤ H) → (∀ y, ‖h' y‖ ≤ H) → ∀ z,
        pathOp r F t X (fun y => h y + h' y) z = pathOp r F t X h z + pathOp r F t X h' z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | r + 1, F, t, X, hP, h, h', hm, hm', H, hH0, hH, hH', z => by
    have hT0 : 0 ≤ ∫ a, ‖t 0 ((F 0).frequency a)‖ ∂(F 0).measure :=
      integral_nonneg fun a => norm_nonneg _
    have hc : 0 ≤ B * B * M := mul_nonneg (mul_nonneg hP.1 hP.1) hP.2
    have hi {u : Point → ℂ} (hu : Measurable u) (hb : ∀ y, ‖u y‖ ≤ H) :
        Integrable fun y => X 0 y * u y :=
      (hP.5 0).mul_bdd (c := H) hu.aestronglyMeasurable (ae_of_all _ hb)
    have h1 : (gapOp (F 0) (t 0) fun y => X 0 y * (h y + h' y)) = fun y =>
        gapOp (F 0) (t 0) (fun y => X 0 y * h y) y +
          gapOp (F 0) (t 0) (fun y => X 0 y * h' y) y := by
      funext y
      simp only [mul_add]
      exact gapOp_add (f := fun y => X 0 y * h y) (g := fun y => X 0 y * h' y) hP.1 (hP.3 0)
        (hP.7 0) (hP.8 0) ((hP.4 0).mul hm) (hi hm hH) ((hP.4 0).mul hm') (hi hm' hH') y
    simp only [pathOp]
    rw [h1]
    exact pathOp_add hP.tail (measurable_gapOp (F 0) (hP.7 0) (hP.4 0) hm)
      (measurable_gapOp (F 0) (hP.7 0) (hP.4 0) hm') (mul_nonneg (mul_nonneg hT0 hc) hH0)
      (norm_gapOp_le hP.1 (hP.3 0) (hP.8 0) (hP.5 0) (hP.6 0) hH0 hH)
      (norm_gapOp_le hP.1 (hP.3 0) (hP.8 0) (hP.5 0) (hP.6 0) hH0 hH') z

/-- The composition depends only on the values of the function where the first multiplier does
not vanish, and it is continuous for the supremum norm there. -/
theorem norm_pathOp_sub_le {r : ℕ} {F : Fin (r + 1) → GapModes} {t : Fin (r + 1) → ℝ → ℂ}
    {X : Fin (r + 1) → Point → ℂ} (hP : PathBound F t X B M) {h h' : Point → ℂ}
    (hm : Measurable h) (hm' : Measurable h') {H η : ℝ} (hH : ∀ y, ‖h' y‖ ≤ H) (hη : 0 ≤ η)
    (hd : ∀ y, X 0 y ≠ 0 → ‖h y - h' y‖ ≤ η) (z : Point) :
    ‖pathOp (r + 1) F t X h z - pathOp (r + 1) F t X h' z‖ ≤
      (∏ j, ((∫ a, ‖t j ((F j).frequency a)‖ ∂(F j).measure) * (B * B * M))) * η := by
  let E : Point → ℂ := {y | X 0 y ≠ 0}.indicator fun y => h y - h' y
  have hset : MeasurableSet {y | X 0 y ≠ 0} := (hP.4 0) (measurableSet_singleton 0).compl
  have hE : Measurable E := (hm.sub hm').indicator hset
  have hEb (y : Point) : ‖E y‖ ≤ η := by
    by_cases hy : X 0 y ≠ 0
    · rw [show E y = h y - h' y from indicator_of_mem (s := {y | X 0 y ≠ 0}) hy _]
      exact hd y hy
    · rw [show E y = 0 from indicator_of_notMem (s := {y | X 0 y ≠ 0}) hy _, norm_zero]
      exact hη
  have h1 : pathOp (r + 1) F t X h = pathOp (r + 1) F t X fun y => h' y + E y := by
    have h2 : (fun y => X 0 y * h y) = fun y => X 0 y * (h' y + E y) := by
      funext y
      by_cases hy : X 0 y ≠ 0
      · rw [show E y = h y - h' y from indicator_of_mem (s := {y | X 0 y ≠ 0}) hy _]
        ring
      · rw [not_not.mp hy, zero_mul, zero_mul]
    simp only [pathOp]
    rw [h2]
  have h3 : 0 ≤ max H η := hη.trans (le_max_right _ _)
  rw [h1, pathOp_add hP hm' hE h3 (fun y => (hH y).trans (le_max_left _ _))
    (fun y => (hEb y).trans (le_max_right _ _)), add_sub_cancel_left]
  exact norm_pathOp_le hP hη hEb z

/-- The bounds of successive gaps treated by images. The constant does not depend on the
frequency. -/
theorem exists_image_path_bound {r : ℕ} {W : Fin r → WaveModel} (hW : ∀ j, (W j).ByImages)
    (e : Fin r → Point ≃ᵃⁱ[ℝ] Point) {κ : Fin r → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκc : ∀ j, HasCompactSupport (κ j)) {c : Fin r → Point → ℂ} (hc : ∀ j, Continuous (c j))
    (hcc : ∀ j, HasCompactSupport (c j)) : ∃ B M C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k →
      PathBound (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k) c B M ∧
        ∏ j, ((∫ a, ‖timeTest (κ j) k (((W j).modes (e j)).frequency a)‖
          ∂((W j).modes (e j)).measure) * (B * B * M)) ≤ C * k ^ (6 * r) := by
  choose B hB0 hB using fun j => exists_mode_bound (hW j) (e j)
  choose C hC0 hC using fun j => exists_test_integral (hW j) (e j) (hκ j) (hκc j)
  let B' := ∑ j, B j
  let M' := ∑ j, ∫ x, ‖c j x‖
  have hM (j : Fin r) : 0 ≤ ∫ x, ‖c j x‖ := integral_nonneg fun x => norm_nonneg _
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun j _ => hB0 j
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun j _ => hM j
  refine ⟨B', M', ∏ j, (C j * (B' * B' * M')), Finset.prod_nonneg fun j _ =>
    mul_nonneg (hC0 j) (by positivity), fun k hk => ⟨⟨hB', hM', fun j a x => ?_, fun j => ?_,
      fun j => ?_, fun j => ?_, fun j => ?_, fun j => (hC j k hk).1⟩, ?_⟩⟩
  · exact (hB j a x).trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ j))
  · exact (hc j).measurable
  · exact (hc j).integrable_of_hasCompactSupport (hcc j)
  · exact Finset.single_le_sum (f := fun j => ∫ x, ‖c j x‖) (fun j _ => hM j) (Finset.mem_univ j)
  · exact measurable_timeTest (hκ j).continuous (hκc j) k
  · have h1 : ∏ j, ((∫ a, ‖timeTest (κ j) k (((W j).modes (e j)).frequency a)‖
        ∂((W j).modes (e j)).measure) * (B' * B' * M')) ≤
          ∏ j, (C j * (B' * B' * M') * k ^ 6) := by
      refine Finset.prod_le_prod (fun j _ => mul_nonneg (integral_nonneg fun a => norm_nonneg _)
        (by positivity)) fun j _ => ?_
      calc _ ≤ C j * k ^ 6 * (B' * B' * M') :=
            mul_le_mul_of_nonneg_right (hC j k hk).2 (by positivity)
        _ = _ := by ring
    refine h1.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]

end HearingTetrahedra.Wave.RowEvaluation
