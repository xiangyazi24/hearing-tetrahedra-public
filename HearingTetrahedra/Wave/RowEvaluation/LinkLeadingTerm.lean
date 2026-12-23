import HearingTetrahedra.Wave.RowEvaluation.LinkFront

/-!
# The main term of a chain with an arbitrary first gap

The first gap is given by a kernel, the later gaps send it to a wave at the base point, and the
two marks at the base point give the first moment of the law of the short delay times a function
of the frequency. Then the chain is this function times the transform of the law of the total
delay, up to rapid decay.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace LinkData

variable {r : ℕ} {D : LinkData r}

/-- The law of the short delay at the dual frequency `τ`. -/
def shortLaw (D : LinkData r) (τ : ℝ) : ℝ → ℂ :=
  splitLaw D.jt D.lw (Fin.last (r + 2)) τ (Fin.last (r + 2))

/-- The facts about the law of the short delay. -/
theorem Admissible.shortLaw_facts (h : D.Admissible)
    (hcut : ∀ s S, D.joint (s, S) ≠ 0 → D.law (Fin.last (r + 2)) s = 1) {η : ℝ}
    (hη : tsupport (D.law (Fin.last (r + 2))) ⊆ Icc (-η) η) (τ : ℝ) :
    Continuous (D.shortLaw τ) ∧ (∃ A, 0 ≤ A ∧ TestBound (D.shortLaw τ) A) ∧
      tsupport (D.shortLaw τ) ⊆ Icc (-η) η ∧
        ∫ s : ℝ, (s : ℂ) * D.shortLaw τ s = timeTransform (lawMoment D.jt) τ := by
  obtain ⟨_, hl, hg, hgc, _⟩ := h.complex
  obtain ⟨A, hA, hb⟩ := exists_splitLaw_bound hg hgc (fun j => (hl j).1) (fun j => (hl j).2)
    (Fin.last (r + 2)) 0
  refine ⟨(h.splitLaw_facts τ _).1, ⟨_, ?_, fun k q => hb τ k q (Fin.last (r + 2))⟩, ?_, ?_⟩
  · rw [if_pos rfl]
    positivity
  · have h1 : support (D.shortLaw τ) ⊆ support (D.law (Fin.last (r + 2))) := fun s hs h' => hs (by
      simp [shortLaw, splitLaw, lw, h'])
    exact (closure_mono h1).trans hη
  · rw [← integral_mul_lawTransform hg.continuous hgc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    beta_reduce
    rw [shortLaw, splitLaw, if_pos rfl]
    by_cases hs : D.law (Fin.last (r + 2)) s = 1
    · rw [lw, hs, Complex.ofReal_one, one_mul]
    · have h1 (S : ℝ) : D.jt (s, S) = 0 := by
        by_contra h2
        exact hs (hcut s S fun h3 => h2 (by simp [jt, h3]))
      simp [lawTransform, timeTransform, h1]

/-- **The chain with an arbitrary first gap.** The kernels `K` are the front of the first gap, the
gaps between send them to the waves `V`, and the base point reads the value `Φ`. -/
theorem Admissible.exists_main (h : D.Admissible) (hreg : ∀ j, (D.modes j).Regular)
    {K V : ℝ → Point × Point → ℂ} (hK : ∀ l, Measurable (K l)) (hKb : ∀ l, ∃ c, ∀ z, ‖K l z‖ ≤ c)
    (hV : ∀ l, Measurable (V l)) (hVb : ∀ l, ∃ c, ∀ z, ‖V l z‖ ≤ c) {y₀ : Point} {δ : ℝ}
    (hfront : HasFront D.first (D.lw 0) K y₀ D.base δ)
    (hs₁ : tsupport (D.aperture (0 : Fin (r + 2)).succ) ⊆ Metric.ball y₀ δ)
    (hs₀ : tsupport (D.aperture 0) ⊆ Metric.ball D.base δ) (hsend : D.Sends K V)
    (hcut : ∀ s S, D.joint (s, S) ≠ 0 → D.law (Fin.last (r + 2)) s = 1) {η : ℝ}
    (hη : tsupport (D.law (Fin.last (r + 2))) ⊆ Icc (-η) η) {Φ : ℝ → ℂ}
    (hbase : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral D.lastPlace (D.aperture 0) (D.ap (Fin.last (r + 2))) D.step D.base D.dir κ k
          (V k) - (∫ s : ℝ, (s : ℂ) * κ s) * Φ k‖ ≤ C / k ^ N * ∫ s, ‖κ s‖) (N : ℕ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖splitForm D.modes D.jt D.lw (Fin.last (r + 2)) D.weight τ l -
        timeTransform (lawMoment D.jt) τ * Φ l‖ ≤ C * (1 + τ ^ 2)⁻¹ / l ^ N := by
  obtain ⟨_, hl, hg, hgc, _⟩ := h.complex
  obtain ⟨C₁, l₁, hC₁, hl₁, e₁⟩ := h.exists_increase hreg hK hKb
    (fun Z hZ N => h.firstGap hfront hs₁ hs₀ Z hZ N) N
  obtain ⟨C₂, l₂, hC₂, _, e₂⟩ := h.exists_transport hK hKb hV hVb hsend N
  obtain ⟨C₃, hC₃, e₃⟩ := hbase N
  obtain ⟨C₄, hC₄, e₄⟩ := exists_splitLaw_integral hg hgc (hl (Fin.last (r + 2))).1.continuous
    (hl (Fin.last (r + 2))).2
  refine ⟨C₁ + C₂ + C₃ * C₄, max l₁ l₂, by positivity, fun τ l hl' => ?_⟩
  have hl1 : 1 ≤ l := hl₁.trans ((le_max_left _ _).trans hl')
  have hl0 : 0 < l := one_pos.trans_le hl1
  obtain ⟨s1, s2, s3, s4⟩ := h.shortLaw_facts hcut hη τ
  have h2 := e₃ (D.shortLaw τ) s1 s2 s3 l hl1
  rw [s4] at h2
  have h3 : ∫ s, ‖D.shortLaw τ s‖ ≤ C₄ * (1 + τ ^ 2)⁻¹ := by
    simpa only [shortLaw, splitLaw, if_true] using e₄ τ
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C₃ / l ^ N))
  have h5 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (e₁ τ l ((le_max_left _ _).trans hl')) (e₂ τ l ((le_max_right _ _).trans hl')))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h5 h4).trans_eq ?_)
  ring

end LinkData

end HearingTetrahedra.Wave.RowEvaluation
