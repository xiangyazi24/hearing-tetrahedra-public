import HearingTetrahedra.Wave.RowEvaluation.EndLink
import HearingTetrahedra.Wave.RowEvaluation.GapTranspose
import HearingTetrahedra.Wave.RowEvaluation.PoleEndAperture
import HearingTetrahedra.Wave.RowEvaluation.PoleEndPlane

/-!
# The value of the base integral at the end of a glide band

The base integral of the arrived front is the principal value of the base integrals of the plane
waves and an integral over the hyperplane of the pole. Together they read the value
`poleEndValue`: the derivative of the numerator across the hyperplane, and the density on the
hyperplane times the integral of the transverse profile.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The base integral is linear in constant factors. -/
theorem baseIntegral_mul_const (e : Point ≃ᵃⁱ[ℝ] Point) (c₀ : Point → ℝ) (c : Point → ℂ)
    (f : ℝ → ℝ) (p₀ p : Point) (κ : ℝ → ℂ) (k : ℝ) (u : Point × Point → ℂ) (a : ℂ) :
    baseIntegral e c₀ c f p₀ p κ k (fun x => u x * a) =
      baseIntegral e c₀ c f p₀ p κ k u * a := by
  unfold baseIntegral
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  have h2 : (fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * (u (z, y) * a))) =
      fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) * u (z, y)) * a := by
    funext y
    ring
  rw [h2, gapOp_mul_const]
  ring

variable {r : ℕ} {D : EndLink r} {ξ : Dir → Point} {m : Dir → ℝ} {S S' : Point ≃ₗᵢ[ℝ] Point}
  {χ : Plane × ℝ → Dir} {H : Plane × ℝ → ℂ} {K : ℝ × ℝ → ℂ} {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- **The value of the base integral at the end of a glide band**, for given marks. -/
theorem PoleEndChart.exists_baseValue_of_marks
    (h : PoleEndChart D.frame D.base (pullDir D.turn D.dir) ξ m D.sign D.numer D.plane S S' χ H K
      Ψ ζ ε) (hshift : ∀ z d, pullShift D.turn D.dir D.shift (z, d) = ⟪ξ d, z⟫ + m d)
    (hsign : D.sign = 1 ∨ D.sign = -1) (hn : ContDiff ℝ ∞ D.numer) {a : Dir} {ρ : ℝ}
    (ha : poleCoord D.sign a = 0) (hs : tsupport D.numer ⊆ Metric.closedBall a ρ)
    (hq : Continuous D.plane) (hqc : HasCompactSupport D.plane) {b : Point → ℝ} {α β l : ℝ → ℝ}
    {C g : Point → ℝ} {f : ℝ → ℝ} (hm : PoleEndMarks D.frame D.base b α β l C g f) :
    ∃ η : ℝ, 0 < η ∧ ∀ Φ : ℝ → ℂ, (∀ k : ℝ, 1 ≤ k → Φ k = pathSign D.model D.image *
      frontConst k * poleEndValue D.frame ξ χ H K Ψ (∫ t, α t) k) →
        D.BaseValue b (frameAperture D.frame D.base (crossAperture α β) l) f η Φ := by
  let e := AffineIsometryEquiv.refl ℝ Point
  obtain ⟨η₁, hη₁, h₁⟩ := h.exists_cross_value hm e
  obtain ⟨η₂, hη₂, h₂⟩ := h.exists_plane_value hm e
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun Φ hΦ N => ?_⟩
  obtain ⟨D₁, hD₁, b₁⟩ := h₁ (N + 2)
  obtain ⟨D₂, hD₂, b₂⟩ := h₂ (N + 2)
  obtain ⟨hc, hcc⟩ := hm.frame_facts
  have hbs : ContDiff ℝ ∞ fun y => (frameAperture D.frame D.base (crossAperture α β) l y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hc
  have hbc : HasCompactSupport fun y =>
      (frameAperture D.frame D.base (crossAperture α β) l y : ℂ) :=
    hcc.comp_left (g := Complex.ofReal) rfl
  let σ := pathSign D.model D.image
  refine ⟨‖σ‖ * (D₁ + D₂), by positivity, fun κ hκ hκA hκs k hk => ?_⟩
  obtain ⟨A, hA, hκA⟩ := hκA
  have hk0 : 0 < k := one_pos.trans_le hk
  have hκ₁ : tsupport κ ⊆ Icc (-η₁) η₁ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hκ₂ : tsupport κ ⊆ Icc (-η₂) η₂ :=
    hκs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hκc : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hκs
  obtain ⟨_, _, htest⟩ := exists_test_constant
  have ht := (htest (W := .free) trivial e hκ hκc hA hκA k hk).1
  have hM : ContDiff ℝ ∞ (pullShift D.turn D.dir D.shift) := by
    have h3 : pullShift D.turn D.dir D.shift = exchangedShift ξ m := funext fun z => hshift z.1 z.2
    rw [h3]
    exact contDiff_exchangedShift h.incoming h.shift
  let P : Dir → ℂ := planeResponse e (frameAperture D.frame D.base (crossAperture α β) l)
    (fun y => (b y : ℂ)) f D.base (D.frame 0) ξ (exchangedShift (pullDir D.turn D.dir) m) κ k
  have hP (d : Dir) : planeResponse e b (fun y =>
      (frameAperture D.frame D.base (crossAperture α β) l y : ℂ)) f D.base (D.frame 0)
        (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) κ k d = -P d :=
    planeResponse_transpose e hm.base_smooth hm.base_compact hc hcc hm.marks.step D.base
      (D.frame 0) hshift hκ hκc k d
  have hb := (baseIntegral_poleWave e hm.base_smooth.continuous hm.base_compact hbs.continuous hbc
    hm.marks.step.continuous D.base (D.frame 0) (measurable_timeTest hκ hκc k) ht hk
      hsign h.outgoing hM hn ha hs hq hqc).2
  have e₁ : ∫ d, pairedResponse e b (fun y =>
      (frameAperture D.frame D.base (crossAperture α β) l y : ℂ)) f D.base
        (D.frame 0) D.sign (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift)
        D.numer κ k d = -∫ d, (D.numer d * P d - D.numer (poleReflection D.sign d) *
          P (poleReflection D.sign d)) / (2 * (poleCoord D.sign d : ℂ)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [pairedResponse, hP]
    ring
  have e₂ : ∫ y : ℝ × ℝ, D.plane y * planeResponse e b (fun y =>
      (frameAperture D.frame D.base (crossAperture α β) l y : ℂ)) f D.base (D.frame 0)
        (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) κ k (polePlane D.sign y) =
          -∫ y, D.plane y * P (polePlane D.sign y) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hP]
    ring
  rw [e₁, e₂] at hb
  have h3 := b₁ κ hκ hκ₁ k hk P rfl
  have h4 := b₂ κ hκ hκ₂ k hk P rfl
  have h5 : baseIntegral e b (fun y => (frameAperture D.frame D.base (crossAperture α β) l y : ℂ)) f
      D.base (D.frame 0) κ k (D.arrived k) = baseIntegral e b (fun y =>
        (frameAperture D.frame D.base (crossAperture α β) l y : ℂ)) f D.base (D.frame 0) κ k
          (fun x => poleWave D.sign (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) D.numer
            D.plane k x.1 x.2) * (σ * frontConst k) :=
    baseIntegral_mul_const e _ _ f D.base (D.frame 0) κ k _ _
  change ‖baseIntegral e b (fun y => (frameAperture D.frame D.base (crossAperture α β) l y : ℂ)) f
    D.base (D.frame 0) κ k (D.arrived k) - _‖ ≤ _
  rw [h5, hb, hΦ k hk, poleEndValue]
  generalize (∫ d, (D.numer d * P d - D.numer (poleReflection D.sign d) *
    P (poleReflection D.sign d)) / (2 * (poleCoord D.sign d : ℂ))) = X₁ at h3 ⊢
  generalize (∫ y, D.plane y * P (polePlane D.sign y)) = X₂ at h4 ⊢
  generalize (∫ u : ℝ, wave k (Ψ (0, u)) * (crossDeriv crossUnit H (0, u) *
    ((⟪ξ (χ (0, u)), D.frame 0⟫ : ℝ) : ℂ))) = I₁ at h3 ⊢
  generalize (∫ u : ℝ, wave k (Ψ (0, u)) * (K (0, u) *
    ((⟪ξ (χ (0, u)), D.frame 0⟫ : ℝ) : ℂ))) = I₂ at h4 ⊢
  generalize ((2 * Real.pi / k : ℝ) : ℂ) = w at h3 h4 ⊢
  generalize (∫ s : ℝ, (s : ℂ) * κ s) = μ at h3 h4 ⊢
  generalize ((∫ t, α t : ℝ) : ℂ) = M at h4 ⊢
  have h6 : (-X₁ + -X₂) * (σ * frontConst k) - μ * (pathSign D.model D.image * frontConst k *
      -(w * (w * I₁ + M * I₂))) = -(σ * frontConst k) *
        ((X₁ - w ^ 2 * (μ * I₁)) + (X₂ - w * (μ * (M * I₂)))) := by
    change _ - μ * (σ * _ * _) = _
    ring
  rw [h6, norm_mul, norm_neg, norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_frontConst_le k) (norm_nonneg σ))
    ((norm_add_le _ _).trans (add_le_add h3 h4)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

/-- **The base value at the end of a glide band.** The apertures are chosen before the section. For
every end section with small support the base integral reads `poleEndValue`, with the integral of
the transverse profile. -/
theorem PoleEndChart.exists_baseValue
    (h : PoleEndChart D.frame D.base (pullDir D.turn D.dir) ξ m D.sign D.numer D.plane S S' χ H K
      Ψ ζ ε) (hshift : ∀ z d, pullShift D.turn D.dir D.shift (z, d) = ⟪ξ d, z⟫ + m d)
    (hsign : D.sign = 1 ∨ D.sign = -1) (hn : ContDiff ℝ ∞ D.numer) {a : Dir} {ρ : ℝ}
    (ha : poleCoord D.sign a = 0) (hs : tsupport D.numer ⊆ Metric.closedBall a ρ)
    (hq : Continuous D.plane) (hqc : HasCompactSupport D.plane) {R : ℝ} (hR : 0 < R) :
    ∃ (b b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b D.base R ∧ IsAperture b₁ D.base R ∧
      0 < r₁ ∧ 0 < size ∧ (∀ z ∈ Metric.ball D.base r₁, b z = 1 ∧ b₁ z = 1) ∧
      ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step → ContDiff ℝ ∞ P.profile →
        HasCompactSupport P.profile → EndProfile P inner outer → outer < size →
        P.origin = D.base → (P.frame 1 = D.frame 1 ∨ P.frame 1 = -D.frame 1) →
        (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧ ∀ t, ℓ ≤ t → P.step t = 1) →
        ∃ η : ℝ, 0 < η ∧ ∀ Φ : ℝ → ℂ, (∀ k : ℝ, 1 ≤ k → Φ k = pathSign D.model D.image *
          frontConst k * poleEndValue D.frame ξ χ H K Ψ (∫ t, P.profile t) k) →
            D.BaseValue b (fun z => P.profile (P.across z) * b₁ z) P.step η Φ := by
  obtain ⟨b, b₁, r₁, size, h1, h2, h3, h4, h5, h6⟩ := exists_end_apertures D.frame D.base hR
  refine ⟨b, b₁, r₁, size, h1, h2, h3, h4, h5, fun P inner outer g1 g2 g3 g4 g5 g6 g7 g8 => ?_⟩
  obtain ⟨β, l, C, g, hm, he⟩ := h6 P inner outer g1 g2 g3 g4 g5 g6 g7 g8
  rw [he]
  exact h.exists_baseValue_of_marks hshift hsign hn ha hs hq hqc hm

end HearingTetrahedra.Wave.RowEvaluation
