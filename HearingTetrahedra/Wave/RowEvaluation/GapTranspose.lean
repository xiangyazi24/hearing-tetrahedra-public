import HearingTetrahedra.Wave.PoleMoment.PlaneResponse

/-!
# Exchange of the two marks of a short gap

The kernel of a free gap is symmetric. The two marks at the base point can therefore be
exchanged. The increase of the step function changes its sign, and for a plane wave that is
affine in both positions the two directions change places.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.PoleMoment

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The free half-wave tested with a second function, on the side of the frequencies. -/
private theorem integral_mul_freeWave {φ ψ : Point → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∫ x, φ x * freeWave s ψ x = (((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹ *
      ∫ ξ : Point, wave 1 (-(‖ξ‖ * s)) * (spaceTransform ψ ξ * spaceTransform φ (-ξ)) := by
  obtain ⟨h1, h2⟩ := spaceTransform_facts hψ hψc
  have hw : Continuous (wave 1) := (contDiff_wave 1).continuous
  let G : Point × Point → ℂ := fun z =>
    φ z.1 * (wave 1 (⟪z.2, z.1⟫ - ‖z.2‖ * s) * spaceTransform ψ z.2)
  have hG : Continuous G := (hφ.continuous.comp continuous_fst).mul
    ((hw.comp ((continuous_snd.inner continuous_fst).sub (by fun_prop))).mul
      (h1.comp continuous_snd))
  have hi : Integrable G ((volume : Measure Point).prod volume) := by
    refine ((hφ.continuous.integrable_of_hasCompactSupport hφc).norm.mul_prod h2.norm).mono'
      hG.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [G, norm_mul, norm_wave, one_mul, le_refl]
  have h3 : ∫ x, φ x * freeWave s ψ x = (((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹ *
      ∫ x, ∫ ξ, G (x, ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [G, integral_const_mul]
    change φ x * (_ * ∫ ξ : Point, wave 1 (⟪ξ, x⟫ - ‖ξ‖ * s) * spaceTransform ψ ξ) = _
    ring
  rw [h3, integral_integral_swap (f := fun x ξ => G (x, ξ)) hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [G, spaceTransform, inner_neg_left, neg_neg]
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [sub_eq_add_neg, wave_add]
  ring

/-- The free half-wave is symmetric. -/
theorem integral_mul_freeWave_comm {φ ψ : Point → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∫ x, φ x * freeWave s ψ x = ∫ x, ψ x * freeWave s φ x := by
  rw [integral_mul_freeWave hφ hφc hψ hψc, integral_mul_freeWave hψ hψc hφ hφc]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [norm_neg, neg_neg]
  ring

/-- The free half-wave is jointly bounded and continuous. -/
private theorem freeWave_joint {ψ : Point → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Continuous fun z : Point × ℝ => freeWave z.2 ψ z.1 := by
  obtain ⟨h1, h2⟩ := spaceTransform_facts hψ hψc
  have hw : Continuous (wave 1) := (contDiff_wave 1).continuous
  have h3 : Continuous fun z : Point × ℝ => ∫ ξ : Point,
      wave 1 (⟪ξ, z.1⟫ - ‖ξ‖ * z.2) * spaceTransform ψ ξ := by
    refine continuous_of_dominated (bound := fun ξ => ‖spaceTransform ψ ξ‖) (fun z => ?_)
      (fun z => ae_of_all _ fun ξ => ?_) h2.norm (ae_of_all _ fun ξ => ?_)
    · exact ((hw.comp ((continuous_id.inner continuous_const).sub (by fun_prop))).mul
        h1).aestronglyMeasurable
    · rw [norm_mul, norm_wave, one_mul]
    · exact (hw.comp ((continuous_const.inner continuous_fst).sub (by fun_prop))).mul
        continuous_const
  exact continuous_const.mul h3

/-- **The operator of a free gap is symmetric.** -/
theorem integral_mul_gapOp_comm (e : Point ≃ᵃⁱ[ℝ] Point) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (k : ℝ) {φ ψ : Point → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, φ x * gapOp (WaveModel.free.modes e) (timeTest κ k) ψ x =
      ∫ x, ψ x * gapOp (WaveModel.free.modes e) (timeTest κ k) φ x := by
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have hform {φ ψ : Point → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
      ∫ x, φ x * gapOp (WaveModel.free.modes e) (timeTest κ k) ψ x =
        ∫ s, κ s * (wave k s * ∫ x, φ x * freeWave s ψ x) := by
    let G : Point × ℝ → ℂ := fun z => φ z.1 * (κ z.2 * (wave k z.2 * freeWave z.2 ψ z.1))
    have hG : Continuous G := (hφ.continuous.comp continuous_fst).mul
      ((hκ.comp continuous_snd).mul ((hw.comp continuous_snd).mul (freeWave_joint hψ hψc)))
    have hGc : HasCompactSupport G := by
      refine HasCompactSupport.intro (hφc.isCompact.prod hκc.isCompact) fun z hz => ?_
      by_contra h
      exact hz ⟨subset_tsupport φ fun h1 => h (by simp [G, h1]),
        subset_tsupport κ fun h1 => h (by simp [G, h1])⟩
    have hi : Integrable G ((volume : Measure Point).prod volume) :=
      hG.integrable_of_hasCompactSupport hGc
    simp only [gapOp_free e hκ hκc k hψ hψc, ← integral_const_mul]
    rw [integral_integral_swap (f := fun x s => G (x, s)) hi]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [G]
    ring
  rw [hform hφ hφc hψ hψc, hform hψ hψc hφ hφc]
  simp only [integral_mul_freeWave_comm hφ hφc hψ hψc]

/-- **Exchange of the marks at the base point.** The rest of the phase is affine in the first
position, with the slope `ξ`. -/
theorem planeResponse_transpose (e : Point ≃ᵃⁱ[ℝ] Point) {c₀ c₁ : Point → ℝ}
    (hc₀ : ContDiff ℝ ∞ c₀) (hc₀c : HasCompactSupport c₀) (hc₁ : ContDiff ℝ ∞ c₁)
    (hc₁c : HasCompactSupport c₁) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p₀ p : Point)
    {ν ξ : Dir → Point} {M : Point × Dir → ℝ} {m : Dir → ℝ}
    (hM : ∀ z d, M (z, d) = ⟪ξ d, z⟫ + m d) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (k : ℝ) (d : Dir) :
    planeResponse e c₀ (fun y => (c₁ y : ℂ)) f p₀ p ν M κ k d =
      -planeResponse e c₁ (fun y => (c₀ y : ℂ)) f p₀ p ξ (fun z => ⟪ν z.2, z.1⟫ + m z.2) κ k d := by
  let O := gapOp (WaveModel.free.modes e) (timeTest κ k)
  let g : Point → ℂ := fun x => ((f ⟪x - p₀, p⟫ : ℝ) : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
    (hf.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const))
  let A : (Point → ℝ) → Point → Point → ℂ := fun c μ x => (c x : ℂ) * wave k ⟪μ, x⟫
  have hA {c : Point → ℝ} (hc : ContDiff ℝ ∞ c) (μ : Point) : ContDiff ℝ ∞ (A c μ) :=
    (Complex.ofRealCLM.contDiff.comp hc).mul
      ((contDiff_wave k).comp (contDiff_const.inner ℝ contDiff_id))
  have hAc {c : Point → ℝ} (hc : HasCompactSupport c) (μ : Point) : HasCompactSupport (A c μ) :=
    (hc.comp_left (g := Complex.ofReal) rfl).mul_right
  have hOc {ψ : Point → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
      Continuous (O ψ) := by
    have h1 : O ψ = fun x => ∫ s in tsupport κ, κ s * (wave k s * freeWave s ψ x) := by
      funext x
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
        rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]]
      exact gapOp_free e hκ hκc k hψ hψc x
    rw [h1]
    exact continuous_parametric_integral_of_continuous ((hκ.comp continuous_snd).mul
      (((contDiff_wave k).continuous.comp continuous_snd).mul (freeWave_joint hψ hψc)))
        hκc.isCompact
  have hform {c c' : Point → ℝ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
      (hc' : ContDiff ℝ ∞ c') (hcc' : HasCompactSupport c') (μ μ' : Dir → Point)
      (M' : Point × Dir → ℝ) (hM' : ∀ z, M' (z, d) = ⟪μ d, z⟫ + m d) :
      planeResponse e c (fun y => (c' y : ℂ)) f p₀ p μ' M' κ k d = wave k (m d) *
        ((∫ x, A c (μ d) x * g x * O (A c' (μ' d)) x) -
          ∫ x, A c (μ d) x * O (fun y => A c' (μ' d) y * g y) x) := by
    let ψ := A c' (μ' d)
    have hψ : ContDiff ℝ ∞ ψ := hA hc' _
    have hψc : HasCompactSupport ψ := hAc hcc' _
    have hψg : ContDiff ℝ ∞ fun y => ψ y * g y := hψ.mul hg
    have hψgc : HasCompactSupport fun y => ψ y * g y := hψc.mul_right
    have hO (x : Point) : O (fun y => (c' y : ℂ) * (((f ⟪x - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) *
        wave k (dirPhase μ' M' y x d))) x =
          wave k (⟪μ d, x⟫ + m d) * (g x * O ψ x - O (fun y => ψ y * g y) x) := by
      have h1 : (fun y => (c' y : ℂ) * (((f ⟪x - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) *
          wave k (dirPhase μ' M' y x d))) =
            fun y => (ψ y * g x + ψ y * g y * (-1)) * wave k (⟪μ d, x⟫ + m d) := by
        funext y
        simp only [ψ, A, g, dirPhase, hM', wave_add]
        push_cast
        ring
      have h2 (s : ℝ) : freeWave s (fun y => (ψ y * g x + ψ y * g y * (-1)) *
          wave k (⟪μ d, x⟫ + m d)) x = wave k (⟪μ d, x⟫ + m d) *
            (g x * freeWave s ψ x - freeWave s (fun y => ψ y * g y) x) := by
        rw [freeWave_mul_const, freeWave_add (hψ.mul contDiff_const) hψc.mul_right
          (hψg.mul contDiff_const) hψgc.mul_right, freeWave_mul_const, freeWave_mul_const]
        ring
      have hi {ψ : Point → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
          Integrable fun s => κ s * (wave k s * freeWave s ψ x) :=
        (hκ.mul ((contDiff_wave k).continuous.mul ((freeWave_joint hψ hψc).comp
          (by fun_prop : Continuous fun s : ℝ => (x, s))))).integrable_of_hasCompactSupport
            hκc.mul_right
      simp only [O]
      rw [h1, gapOp_free e hκ hκc k (((hψ.mul contDiff_const).add
        (hψg.mul contDiff_const)).mul contDiff_const) (HasCompactSupport.mul_right
          (HasCompactSupport.add hψc.mul_right hψgc.mul_right)), gapOp_free e hκ hκc k hψ hψc,
        gapOp_free e hκ hκc k hψg hψgc, ← integral_const_mul,
        ← integral_sub ((hi hψ hψc).const_mul _) (hi hψg hψgc), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [h2]
      ring
    have hi {ψ₁ ψ₂ : Point → ℂ} (h1 : ContDiff ℝ ∞ ψ₁) (h1c : HasCompactSupport ψ₁)
        (h2 : ContDiff ℝ ∞ ψ₂) (h2c : HasCompactSupport ψ₂) :
        Integrable fun x => ψ₁ x * O ψ₂ x :=
      (h1.continuous.mul (hOc h2 h2c)).integrable_of_hasCompactSupport h1c.mul_right
    rw [← integral_sub (hi ((hA hc _).mul hg) (hAc hcc _).mul_right hψ hψc)
      (hi (hA hc _) (hAc hcc _) hψg hψgc), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (c x : ℂ) * O _ x = _
    rw [hO]
    simp only [A, wave_add, ψ]
    ring
  rw [hform hc₀ hc₀c hc₁ hc₁c ξ ν M fun z => hM z d,
    hform hc₁ hc₁c hc₀ hc₀c ν ξ (fun z => ⟪ν z.2, z.1⟫ + m z.2) fun z => rfl]
  have s₁ := integral_mul_gapOp_comm e hκ hκc k ((hA hc₀ (ξ d)).mul hg) (hAc hc₀c _).mul_right
    (hA hc₁ (ν d)) (hAc hc₁c _)
  have s₂ := integral_mul_gapOp_comm e hκ hκc k (hA hc₀ (ξ d)) (hAc hc₀c _)
    ((hA hc₁ (ν d)).mul hg) (hAc hc₁c _).mul_right
  change (∫ x, A c₀ (ξ d) x * g x * O (A c₁ (ν d)) x) =
    ∫ x, A c₁ (ν d) x * O (fun y => A c₀ (ξ d) y * g y) x at s₁
  change (∫ x, A c₀ (ξ d) x * O (fun y => A c₁ (ν d) y * g y) x) =
    ∫ x, A c₁ (ν d) x * g x * O (A c₀ (ξ d)) x at s₂
  rw [s₁, s₂]
  ring

end HearingTetrahedra.Wave.RowEvaluation
