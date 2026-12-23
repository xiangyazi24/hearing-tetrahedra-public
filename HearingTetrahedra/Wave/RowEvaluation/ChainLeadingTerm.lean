import HearingTetrahedra.Wave.RowEvaluation.ChainFront

/-!
# The main term of the chain

The chain with the weight of the carrier is the transform of the law of the total delay times an
oscillatory integral over the closed directions, up to rapid decay with decay in the dual
frequency.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace ChainData

variable {r : ℕ} {D : ChainData r} {ν : Dir → Point} {M : Point × Dir → ℝ} {q : Dir → ℂ}

/-- The law of the short delay at the dual frequency `τ`. -/
def shortLaw (D : ChainData r) (τ : ℝ) : ℝ → ℂ :=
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

/-- The chain of the carrier is the transform of the law of the total delay times the integral
over the closed directions, up to rapid decay. -/
theorem Admissible.exists_main (h : D.Admissible) (hreg : ∀ j, (D.modes j).Regular)
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q)
    {K : Set Dir} (hqK : tsupport q ⊆ K) {y₀ : Point} {δ : ℝ}
    (hfront : HasFront (D.modes 0) (D.lw 0) (edgeKernel ν M q) y₀ D.base δ)
    (hs₁ : tsupport (D.aperture (0 : Fin (r + 2)).succ) ⊆ Metric.ball y₀ δ)
    (hs₀ : tsupport (D.aperture 0) ⊆ Metric.ball D.base δ)
    {g : (j : Fin (r + 1)) → (D.model j).images.Element} {a : Fin (r + 1) → ℝ} {δ' : ℝ}
    (hpath : PassesPath D.model D.place g a D.base D.base ν M K
      (fun j => D.aperture j.castSucc.succ) δ') {G : Point ≃ᵃⁱ[ℝ] Point}
    (hG : ∀ y, pathMotion (r + 1) D.model D.place g y = G y)
    (h0 : ∀ y, D.aperture 0 y ≠ 0 → ‖y - D.base‖ ≤ δ')
    (h1 : ∀ y, D.aperture (Fin.last (r + 2)) y ≠ 0 → ‖y - D.base‖ ≤ δ')
    (hlaw : ∀ j : Fin (r + 1), tsupport (D.lw j.castSucc.succ) ⊆ Metric.closedBall (a j) δ')
    (hone : ∀ j : Fin (r + 1), ∫ s, D.lw j.castSucc.succ s = 1)
    (hcut : ∀ s S, D.joint (s, S) ≠ 0 → D.law (Fin.last (r + 2)) s = 1) {η : ℝ}
    (hη : tsupport (D.law (Fin.last (r + 2))) ⊆ Icc (-η) η) {ℓ : ℝ → ℝ} {A : ℝ → ℂ}
    (hbase : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral D.lastPlace (D.aperture 0) (D.ap (Fin.last (r + 2))) D.step D.base D.dir κ k
          (fun x => dirWave (pullDir G ν) (pullShift G ν M) q k x.1 x.2) -
            ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) *
              ∫ u : ℝ, wave k (ℓ u) * A u)‖ ≤ C / k ^ N * ∫ s, ‖κ s‖) (N : ℕ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l →
      ‖splitForm D.modes D.jt D.lw (Fin.last (r + 2)) D.weight τ l -
        timeTransform (lawMoment D.jt) τ * ∫ u, wave l (ℓ u) * (pathSign D.model g * A u)‖ ≤
          C * (1 + τ ^ 2)⁻¹ / l ^ N := by
  obtain ⟨_, hl, hg, hgc, _⟩ := h.complex
  have hKm (l : ℝ) : Measurable (edgeKernel ν M q l) :=
    ((continuous_dirWave hν hM hq.continuous hqc l).const_mul _).measurable
  have hKb (l : ℝ) : ∃ c, ∀ z, ‖edgeKernel ν M q l z‖ ≤ c :=
    ⟨‖frontConst l‖ * ∫ d, ‖q d‖, fun z => by
      rw [edgeKernel, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dirWave_le _ _ _ _ _ _) (norm_nonneg _)⟩
  obtain ⟨C₁, l₁, hC₁, hl₁, e₁⟩ := h.exists_increase hreg hKm hKb
    (fun Z hZ N => h.firstGap hfront hs₁ hs₀ Z hZ N) N
  obtain ⟨C₂, hC₂, e₂⟩ := h.exists_transport hν hM hq hqc hqK hpath hG h0 h1 hlaw hone N
  obtain ⟨C₃, hC₃, e₃⟩ := hbase (N + 2)
  obtain ⟨C₄, hC₄, e₄⟩ := exists_splitLaw_integral hg hgc (hl (Fin.last (r + 2))).1.continuous
    (hl (Fin.last (r + 2))).2
  let ς : ℂ := pathSign D.model g
  refine ⟨C₁ + C₂ + ‖ς‖ * (C₃ * C₄), l₁, by positivity, fun τ l hl' => ?_⟩
  have hl1 : 1 ≤ l := hl₁.trans hl'
  have hl0 : 0 < l := one_pos.trans_le hl1
  obtain ⟨s1, s2, s3, s4⟩ := h.shortLaw_facts hcut hη τ
  have h2 := e₃ (D.shortLaw τ) s1 s2 s3 l hl1
  rw [s4] at h2
  have h3 : ∫ s, ‖D.shortLaw τ s‖ ≤ C₄ * (1 + τ ^ 2)⁻¹ := by
    simpa only [shortLaw, splitLaw, if_true] using e₄ τ
  let E := baseIntegral D.lastPlace (D.aperture 0) (D.ap (Fin.last (r + 2))) D.step D.base D.dir
    (D.shortLaw τ) l (fun x => dirWave (pullDir G ν) (pullShift G ν M) q l x.1 x.2)
  let T := timeTransform (lawMoment D.jt) τ * ∫ u : ℝ, wave l (ℓ u) * A u
  have h4 : timeTransform (lawMoment D.jt) τ * ∫ u, wave l (ℓ u) * (ς * A u) =
      ς * frontConst l * (((2 * Real.pi / l : ℝ) : ℂ) ^ 2 * T) := by
    have h5 : ∫ u, wave l (ℓ u) * (ς * A u) = ς * ∫ u, wave l (ℓ u) * A u := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      ring
    rw [h5, mul_assoc ς, ← mul_assoc (frontConst l), frontConst_mul l hl0.ne', one_mul]
    simp only [T]
    ring
  have h6 : ‖ς * frontConst l * E - ς * frontConst l * (((2 * Real.pi / l : ℝ) : ℂ) ^ 2 * T)‖ ≤
      ‖ς‖ * (C₃ * C₄) * (1 + τ ^ 2)⁻¹ / l ^ N := by
    rw [← mul_sub, norm_mul, norm_mul]
    have h7 : C₃ / l ^ (N + 2) * ∫ s, ‖D.shortLaw τ s‖ ≤
        C₃ / l ^ (N + 2) * (C₄ * (1 + τ ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_frontConst_le l) (norm_nonneg _))
      (h2.trans h7) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  rw [h4]
  have h8 := add_le_add ((norm_sub_le_norm_sub_add_norm_sub
    _ _ _).trans (add_le_add (e₁ τ l hl') (e₂ τ l hl1))) h6
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (h8.trans_eq ?_)
  ring

end ChainData

end HearingTetrahedra.Wave.RowEvaluation
