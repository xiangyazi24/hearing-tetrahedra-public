import HearingTetrahedra.Wave.RowEvaluation.LinkEstimates

/-!
# The increase at the base point for an arbitrary first gap

The step function occurs in the weight at the first and at the last mark. Both marks lie at the
base point, and the chain is the integral of the increase of the step function against the wave
sent through the other gaps.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace LinkData

variable {r : ℕ} {D : LinkData r}

/-- The integral over the two marks at the base point with the increase of the step function. -/
def increase (D : LinkData r) (τ l : ℝ) (V : Point × Point → ℂ) : ℂ :=
  ∫ z, D.ap 0 z * gapOp (D.modes (Fin.last (r + 2))) (D.test τ l (Fin.last (r + 2)))
    (fun y => D.ap (Fin.last (r + 2)) y * ((D.height z - D.height y) * V (z, y))) z

/-- The apertures with the height at one mark. -/
def heightAt (D : LinkData r) (i : Fin (r + 3)) : Fin (r + 3) → Point → ℂ :=
  update D.ap i fun y => D.ap i y * D.height y

/-- The apertures with the height at one mark are continuous with compact support. -/
theorem Admissible.heightAt_facts (h : D.Admissible) (i j : Fin (r + 3)) :
    Continuous (D.heightAt i j) ∧ HasCompactSupport (D.heightAt i j) := by
  obtain ⟨ha, _, _, _, hh⟩ := h.complex
  by_cases hj : j = i
  · subst hj
    rw [heightAt, update_self]
    exact ⟨(ha j).1.continuous.mul hh.continuous, (ha j).2.mul_right⟩
  · rw [heightAt, update_of_ne hj]
    exact ⟨(ha j).1.continuous, (ha j).2⟩

/-- The product with the height at one mark. -/
theorem prod_heightAt (D : LinkData r) (i : Fin (r + 3)) (x : Fin (r + 3) → Point) :
    ∏ j, D.heightAt i j (x j) = D.height (x i) * ∏ j, D.ap j (x j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => D.ap j (x j)) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, D.heightAt i j (x j) =
      ∏ j ∈ Finset.univ.erase i, D.ap j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [heightAt, update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, heightAt, update_self]
  ring

/-- The wave sent through the gaps between does not depend on the apertures of the marks at the
base point. -/
theorem sentWave_heightAt (D : LinkData r) {i : Fin (r + 3)}
    (hi : ∀ j : Fin (r + 1), j.castSucc.succ ≠ i) (t : Fin (r + 3) → ℝ → ℂ)
    (K : Point × Point → ℂ) : sentWave D.modes t (D.heightAt i) K =
      sentWave D.modes t D.ap K := by
  have h1 : (fun j : Fin (r + 1) => D.heightAt i j.castSucc.succ) =
      fun j => D.ap j.castSucc.succ := by
    funext j
    rw [heightAt, update_of_ne (hi j)]
  funext z y
  rw [sentWave, sentWave, h1]

/-- The chain with the weight of the carrier is a difference of two products. -/
theorem Admissible.splitForm_weight (h : D.Admissible) (hreg : ∀ j, (D.modes j).Regular)
    (τ l : ℝ) : splitForm D.modes D.jt D.lw (Fin.last (r + 2)) D.weight τ l =
      chainForm D.modes (D.test τ l) (fun x => ∏ i, D.heightAt 0 i (x i)) -
        chainForm D.modes (D.test τ l) fun x => ∏ i, D.heightAt (Fin.last (r + 2)) i (x i) := by
  obtain ⟨hm, R, C, hC, h1, h2⟩ := ChainData.product_facts (h.heightAt_facts 0)
  obtain ⟨hm', R', C', hC', h1', h2'⟩ := ChainData.product_facts
    (h.heightAt_facts (Fin.last (r + 2)))
  have hbox {R₀ : ℝ} (hR : R₀ ≤ max R R') {x : Fin (r + 3) → Point}
      (hx : x ∉ positionBox (r + 2) (max R R')) : x ∉ positionBox (r + 2) R₀ := fun h' =>
    hx fun j hj => Metric.closedBall_subset_closedBall hR (h' j hj)
  have hw : D.weight = fun x => (∏ i, D.heightAt 0 i (x i)) -
      ∏ i, D.heightAt (Fin.last (r + 2)) i (x i) := by
    funext x
    rw [prod_heightAt, prod_heightAt, weight, sub_mul]
  rw [splitForm, hw, chainForm, chainForm, chainForm,
    ← integral_sub (h.integrable_terms hreg (h.heightAt_facts 0) τ l)
      (h.integrable_terms hreg (h.heightAt_facts _) τ l)]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  beta_reduce
  rw [chainCoef_sub hreg hm hm' (R := max R R') (D := max C C')
    (fun x => (h1 x).trans (le_max_left _ _)) (fun x => (h1' x).trans (le_max_right _ _))
    (fun x hx => h2 x (hbox (le_max_left _ _) hx))
    (fun x hx => h2' x (hbox (le_max_right _ _) hx)), mul_sub]
  rfl

/-- The wave sent through the gaps between is measurable and bounded. -/
theorem Admissible.sentWave_facts (h : D.Admissible) {K : Point × Point → ℂ} (hK : Measurable K)
    {c : ℝ} (hc : ∀ z, ‖K z‖ ≤ c) (τ : ℝ) {l : ℝ} (hl : 1 ≤ l) :
    Measurable (fun q : Point × Point => sentWave D.modes (D.test τ l) D.ap K q.1 q.2) ∧
      ∃ v : ℝ, ∀ q : Point × Point, ‖sentWave D.modes (D.test τ l) D.ap K q.1 q.2‖ ≤ v := by
  obtain ⟨ha, _⟩ := h.complex
  obtain ⟨B, M, _, _, hP⟩ := h.exists_family_bound fun j => ⟨(ha j).1.continuous, (ha j).2⟩
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, _⟩ := hP τ l hl
  have hP' : PathBound (fun j : Fin (r + 1) => D.modes j.castSucc.succ)
      (fun j => D.test τ l j.castSucc.succ) (fun j => D.ap j.castSucc.succ) B M :=
    ⟨p1, p2, fun j => p3 j.castSucc, fun j => p4 j.castSucc, fun j => p5 j.castSucc,
      fun j => p6 j.castSucc, fun j => p7 j.castSucc, fun j => p8 j.castSucc⟩
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  exact ⟨measurable_pathOp_param (P := Point) (Φ := fun q => K (q.2, q.1)) hP'
    (hK.comp measurable_swap), _, fun q => norm_pathOp_le hP' hc0 (fun y => hc (y, q.1)) q.2⟩

/-- The chain of a carrier as an increase at the base point, up to rapid decay. -/
theorem Admissible.exists_increase (h : D.Admissible) (hreg : ∀ j, (D.modes j).Regular)
    {K : ℝ → Point × Point → ℂ} (hK : ∀ l, Measurable (K l)) (hKb : ∀ l, ∃ c, ∀ z, ‖K l z‖ ≤ c)
    (hgap : ∀ Z : Point → ℂ, (Z = D.ap 0 ∨ Z = fun y => D.ap 0 y * D.height y) → ∀ N : ℕ,
      ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l → FirstGap (D.modes 0)
        (D.modes (0 : Fin (r + 2)).succ) (D.modes (Fin.last (r + 2))) (D.test τ l 0) (K l)
          (C / l ^ N) (D.ap (0 : Fin (r + 2)).succ) Z) (N : ℕ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖splitForm D.modes D.jt D.lw (Fin.last (r + 2)) D.weight τ l - D.increase τ l
        (fun q => sentWave D.modes (D.test τ l) D.ap (K l) q.1 q.2)‖ ≤
          C * (1 + τ ^ 2)⁻¹ / l ^ N := by
  obtain ⟨ha, _, _, _, hh⟩ := h.complex
  have n1 : (0 : Fin (r + 2)).succ ≠ 0 := Fin.succ_ne_zero _
  have n2 : (0 : Fin (r + 2)).succ ≠ Fin.last (r + 2) := by
    rw [← Fin.succ_last]
    exact fun h => (Fin.last_pos (n := r)).ne (Fin.succ_inj.mp h)
  have n3 : (0 : Fin (r + 3)) ≠ Fin.last (r + 2) := (Fin.last_pos (n := r + 1)).ne
  have n4 (j : Fin (r + 1)) : j.castSucc.succ ≠ Fin.last (r + 2) := by
    rw [← Fin.succ_last]
    exact fun h => (Fin.castSucc_lt_last j).ne (Fin.succ_inj.mp h)
  obtain ⟨C₁, l₁, hC₁, hl₁, h₁⟩ := h.exists_product_bound hreg (h.heightAt_facts 0) hK hKb (by
    rw [heightAt, update_of_ne n1, update_self]
    exact hgap _ (Or.inr rfl)) N
  obtain ⟨C₂, l₂, hC₂, _, h₂⟩ := h.exists_product_bound hreg (h.heightAt_facts (Fin.last (r + 2)))
    hK hKb (by
      rw [heightAt, update_of_ne n2, update_of_ne n3]
      exact hgap _ (Or.inl rfl)) N
  obtain ⟨A, _, ht⟩ := h.exists_test_bound
  obtain ⟨H, _, hH⟩ := h.height_bounded
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound (h.byImages (Fin.last (r + 1)))
    (D.laterPlace (Fin.last (r + 1)))
  refine ⟨C₁ + C₂, max l₁ l₂, by positivity, hl₁.trans (le_max_left _ _), fun τ l hl => ?_⟩
  have hl1 : 1 ≤ l := hl₁.trans ((le_max_left _ _).trans hl)
  obtain ⟨c, hc⟩ := hKb l
  obtain ⟨hV, v, hv⟩ := h.sentWave_facts (hK l) hc τ hl1
  obtain ⟨t1, t2, _⟩ := ht τ l hl1 (Fin.last (r + 1))
  have e₁ := h₁ τ l ((le_max_left _ _).trans hl)
  have e₂ := h₂ τ l ((le_max_right _ _).trans hl)
  rw [sentWave_heightAt D (fun j => Fin.succ_ne_zero _)] at e₁
  rw [sentWave_heightAt D n4] at e₂
  simp only [heightAt, update_self, update_of_ne n3, update_of_ne n3.symm] at e₁ e₂
  have hi (j) : Integrable (D.ap j) := (ha j).1.continuous.integrable_of_hasCompactSupport (ha j).2
  have h3 := integral_increase (F := D.modes (Fin.last (r + 2))) hB0 hB t1 t2
    (ha (Fin.last (r + 2))).1.continuous.measurable (hi _) (hi 0)
    hh.continuous.measurable hH hV hv
  rw [h.splitForm_weight hreg, increase]
  simp only [Fin.succ_last] at h3
  rw [← h3, sub_sub_sub_comm, add_mul, add_div]
  exact (norm_sub_le _ _).trans (add_le_add e₁ e₂)

end LinkData

end HearingTetrahedra.Wave.RowEvaluation
