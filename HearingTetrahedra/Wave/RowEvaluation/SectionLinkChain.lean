import HearingTetrahedra.Wave.RowEvaluation.LinkEdge
import HearingTetrahedra.Wave.RowEvaluation.SectionLink

/-!
# The chain of an isolated closed ray

The data of a closed ray, the apertures and the laws give a chain. Its trace is the integral
over the closed directions, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

namespace SectionLink

variable {r : ℕ} (D : SectionLink r)

/-- The chain with given apertures, laws and step function. The first law `ρ₁` is a cutoff at
the first delay, and the last law `κ₁` is a cutoff at the short delay. -/
def chain (c : Fin (r + 3) → Point → ℝ) (ρ₁ κ₁ : ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (f : ℝ → ℝ) : LinkData r where
  first := D.first
  model := D.model
  place := D.place
  lastPlace := AffineIsometryEquiv.refl ℝ Point
  aperture := c
  law := Fin.cons ρ₁ (Fin.snoc (α := fun _ => ℝ → ℝ) κ κ₁)
  joint := g
  step := f
  base := D.base
  dir := D.frame 0

variable {D}

/-- The laws of the chain. -/
theorem chain_law (c : Fin (r + 3) → Point → ℝ) (ρ₁ κ₁ : ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (f : ℝ → ℝ) : (D.chain c ρ₁ κ₁ κ g f).law 0 = ρ₁ ∧
      (∀ j : Fin (r + 1), (D.chain c ρ₁ κ₁ κ g f).law j.castSucc.succ = κ j) ∧
        (D.chain c ρ₁ κ₁ κ g f).law (Fin.last (r + 2)) = κ₁ := by
  refine ⟨rfl, fun j => ?_, ?_⟩
  · simp only [chain, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [← Fin.succ_last]
    simp only [chain, Fin.cons_succ, Fin.snoc_last]

/-- On the support of the laws the cutoffs are one. -/
theorem linkWeight_eq (c : Fin (r + 3) → Point → ℝ) {ρ₁ κ₁ : ℝ → ℝ} {κ : Fin (r + 1) → ℝ → ℝ}
    {g : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ s : Fin (r + 3) → ℝ, g (s (Fin.last (r + 2)), ∑ j, s j) ≠ 0 →
      (∀ j : Fin (r + 1), κ j (s j.castSucc.succ) ≠ 0) →
        ρ₁ (s 0) = 1 ∧ κ₁ (s (Fin.last (r + 2))) = 1) (z : MarkedPoint (r + 2)) :
    ((linkWeight D.base (D.frame 0) c κ g f z : ℝ) : ℂ) = (D.chain c ρ₁ κ₁ κ g f).weight z.1 *
      ((D.chain c ρ₁ κ₁ κ g f).jt (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) *
        ∏ j, (D.chain c ρ₁ κ₁ κ g f).lw j (z.2 j)) := by
  obtain ⟨h1, h2, h3⟩ := chain_law (D := D) c ρ₁ κ₁ κ g f
  have h4 : ∏ j, (D.chain c ρ₁ κ₁ κ g f).lw j (z.2 j) = ((ρ₁ (z.2 0) *
      ((∏ j : Fin (r + 1), κ j (z.2 j.castSucc.succ)) * κ₁ (z.2 (Fin.last (r + 2)))) : ℝ) : ℂ) := by
    simp only [LinkData.lw]
    rw [← Complex.ofReal_prod, prod_marks fun j => (D.chain c ρ₁ κ₁ κ g f).law j (z.2 j),
      h1, h3]
    simp only [h2]
  have h5 : (D.chain c ρ₁ κ₁ κ g f).weight z.1 = (((f ⟪z.1 0 - D.base, D.frame 0⟫ -
      f ⟪z.1 (Fin.last (r + 2)) - D.base, D.frame 0⟫) * ∏ j, c j (z.1 j) : ℝ) : ℂ) := by
    simp only [LinkData.weight, LinkData.height, LinkData.ap, chain, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_prod]
  have h6 : (D.chain c ρ₁ κ₁ κ g f).jt (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) =
      ((g (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) : ℝ) : ℂ) := rfl
  rw [h4, h5, h6, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [linkWeight]
  by_cases hg : g (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) = 0
  · simp [hg]
  by_cases hκ : ∀ j : Fin (r + 1), κ j (z.2 j.castSucc.succ) ≠ 0
  · obtain ⟨h7, h8⟩ := h z.2 hg hκ
    rw [h7, h8]
    ring
  · push Not at hκ
    obtain ⟨j, hj⟩ := hκ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    ring

/-- The modes of the chain are the modes of the gaps. -/
theorem chain_modes (c : Fin (r + 3) → Point → ℝ) (ρ₁ κ₁ : ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (f : ℝ → ℝ) : (D.chain c ρ₁ κ₁ κ g f).modes = D.modes := by
  funext j
  refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
  · rw [Fin.succ_last, LinkData.modes_last, ← Fin.succ_last]
    simp only [modes, chain, Fin.cons_succ, Fin.snoc_last]
  · rw [LinkData.modes_mid]
    simp only [modes, chain, Fin.cons_succ, Fin.snoc_castSucc]

/-- The cutoffs are one on the support of the laws, if the tolerances are small. -/
theorem cutoffs_one {L : ℝ} (h8 : D.firstDelay + ∑ j, D.delay j = L) {ρ₁ κ₁ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h1 : ∀ s, |s - (D.firstDelay)| ≤ t₁ → ρ₁ s = 1) (h2 : ∀ s, |s - 0| ≤ t₂ → κ₁ s = 1)
    {δ ε η : ℝ} (hδ : (r + 1) * δ ≤ t₁ / 3) (hε : ε ≤ t₁ / 3) (hη : η ≤ t₁ / 3) (hη' : η ≤ t₂)
    {κ : Fin (r + 1) → ℝ → ℝ} (hκ : ∀ j, tsupport (κ j) ⊆ Metric.closedBall (D.delay j) δ)
    {ρ : ℝ → ℝ} (hρ : WindowCutoff ρ L ε) {g : ℝ × ℝ → ℝ}
    (hg : tsupport g ⊆ Ioo 0 η ×ˢ tsupport ρ) (s : Fin (r + 3) → ℝ)
    (hs : g (s (Fin.last (r + 2)), ∑ j, s j) ≠ 0)
    (hs' : ∀ j : Fin (r + 1), κ j (s j.castSucc.succ) ≠ 0) :
    ρ₁ (s 0) = 1 ∧ κ₁ (s (Fin.last (r + 2))) = 1 := by
  obtain ⟨h3, h4⟩ := hg (subset_tsupport g hs)
  have h5 := hρ.support h4
  have h6 : |∑ j : Fin (r + 1), s j.castSucc.succ - ∑ j, D.delay j| ≤ (r + 1) * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => δ) fun j _ => ?_).trans_eq ?_)
    · have h7 := hκ j (subset_tsupport _ (hs' j))
      rwa [Metric.mem_closedBall, Real.dist_eq] at h7
    · simp
  have h7 := sum_marks s
  have h9 := abs_le.mp h6
  simp only [mem_Ioo] at h3 h5
  refine ⟨h1 _ (abs_le.mpr ⟨by linarith [h3.1, h3.2, h5.1, h5.2], by linarith⟩), h2 _ ?_⟩
  rw [sub_zero, abs_of_pos h3.1]
  exact h3.2.le.trans hη'

/-- The chain is admissible. -/
theorem admissible_chain (hmodel : ∀ j, (D.model j).ByImages) {c : Fin (r + 3) → Point → ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j)) {ρ₁ κ₁ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁) (hκ₁ : ContDiff ℝ ∞ κ₁ ∧ HasCompactSupport κ₁)
    {κ : Fin (r + 1) → ℝ → ℝ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j) ∧ HasCompactSupport (κ j))
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {f : ℝ → ℝ} {r₁ : ℝ}
    (hf : StepFunction r₁ f) (hchamber : ∀ y, c (0 : Fin (r + 2)).succ y ≠ 0 →
      D.place 0 y ∈ (D.model 0).images.chamber) :
    (D.chain c ρ₁ κ₁ κ g f).Admissible := by
  obtain ⟨h1, h2, h3⟩ := chain_law (D := D) c ρ₁ κ₁ κ g f
  have hlaw (j : Fin (r + 3)) : ContDiff ℝ ∞ ((D.chain c ρ₁ κ₁ κ g f).law j) ∧
      HasCompactSupport ((D.chain c ρ₁ κ₁ κ g f).law j) := by
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · rwa [h1]
    · rwa [Fin.succ_last, h3]
    · rw [h2]
      exact hκ j
  refine ⟨hmodel, fun j => (hc j).1, fun j => (hc j).2, fun j => (hlaw j).1, fun j => (hlaw j).2,
    hg, hgc, hf.smooth, ?_, hchamber⟩
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := -r₁) (b := r₁)).exists_bound_of_continuousOn
    hf.smooth.continuous.continuousOn
  refine ⟨max H 1, fun t => ?_⟩
  change |f t| ≤ _
  by_cases h4 : t ≤ -r₁
  · rw [hf.zero t h4]
    simp
  by_cases h5 : r₁ ≤ t
  · rw [hf.one t h5]
    simp
  exact (hH t ⟨(not_le.mp h4).le, (not_le.mp h5).le⟩).trans (le_max_left _ _)

end SectionLink

/-- The trace of an admissible chain with a main term. -/
theorem LinkData.Admissible.rapidDecay {r : ℕ} {D : LinkData r} (h : D.Admissible)
    (hreg : ∀ j, (D.modes j).Regular) {ℓ : ℝ → ℝ} {A : ℝ → ℂ} (hℓ : Continuous ℓ)
    (hA : Continuous A) (hAc : HasCompactSupport A) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hγc : HasCompactSupport γ)
    (hmain : ∀ N : ℕ, ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖splitForm D.modes D.jt D.lw (Fin.last (r + 2)) D.weight τ l -
        timeTransform γ τ * ∫ u, wave l (ℓ u) * A u‖ ≤ C * (1 + τ ^ 2)⁻¹ / l ^ N) :
    RapidDecay fun k => chainTrace D.modes (fun z => D.weight z.1 *
      (D.jt (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) * ∏ j, D.lw j (z.2 j))) k -
        1 / (2 * Real.pi) * ∫ u, wave k (ℓ u) * (γ (ℓ u) * A u) := by
  obtain ⟨ha, hl, hg, hgc, hh⟩ := h.complex
  obtain ⟨H, hH0, hH⟩ := h.height_bounded
  obtain ⟨hm, R, C, hC, h1, h2⟩ := ChainData.product_facts fun j =>
    ⟨(ha j).1.continuous, (ha j).2⟩
  refine rapidDecay_chainTrace_split volume hreg hg hgc (fun j => (hl j).1) (fun j => (hl j).2)
    (Fin.last (r + 2)) (R := R) (D := (H + H) * C) ?_ (by positivity) (fun x => ?_) (fun x hx => ?_)
      hℓ hA hAc hγ hγc hmain
  · have hd (j : Fin (r + 3)) : Measurable fun x : Fin (r + 3) → Point => D.height (x j) :=
      hh.continuous.measurable.comp (measurable_pi_apply j)
    exact ((hd 0).sub (hd (Fin.last (r + 2)))).mul hm
  · rw [LinkData.weight, norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hH _) (hH _))) (h1 x) (norm_nonneg _)
      (by positivity)
  · rw [LinkData.weight, h2 x hx, mul_zero]

end HearingTetrahedra.Wave.RowEvaluation
