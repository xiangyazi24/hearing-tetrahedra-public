import HearingTetrahedra.Wave.RowEvaluation.PoleFlux

/-!
# The value of the flux at a section across a simple pole

The paired integral over the transverse frequencies, the circle coordinate and the marks equals
the integral over the closed directions, up to every power of the frequency and uniformly in the
short time. The density is the derivative of the numerator across the hyperplane of the pole.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The volume of the parameters of the marks is a Haar measure. -/
instance isAddHaarMeasure_fluxParam {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (volume : Measure (FluxParam V)).IsAddHaarMeasure := by
  have h1 : (volume : Measure (V × V)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h2 : (volume : Measure (ℝ × (V × V))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact Measure.prod.instIsAddHaarMeasure volume volume

/-- The numerator, the amplitude of the marks and a cutoff in the short time. -/
def timedAmplitude (H : W × ℝ → ℂ) (T : ℝ × (V × V) → ℂ) (χ : ℝ → ℝ)
    (z : W × (FluxParam V × ℝ)) : ℂ := H (z.1, z.2.1.1) * (T z.2.1.2 * (χ z.2.2 : ℂ))

/-- The derivative of the amplitude across the hyperplane of the pole. -/
theorem crossDeriv_timedAmplitude (e : W) {H : W × ℝ → ℂ} (hH : ContDiff ℝ ∞ H)
    (T : ℝ × (V × V) → ℂ) (χ : ℝ → ℝ) (hG : ContDiff ℝ ∞ (timedAmplitude H T χ))
    (z : W × (FluxParam V × ℝ)) : crossDeriv e (timedAmplitude H T χ) z =
      crossDeriv e H (z.1, z.2.1.1) * (T z.2.1.2 * (χ z.2.2 : ℂ)) := by
  have h1 := ((hG.differentiable (by simp) z).hasFDerivAt).comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  have h2 := (((hH.differentiable (by simp) (z.1, z.2.1.1)).hasFDerivAt).comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2.1.1)).mul_const (T z.2.1.2 * (χ z.2.2 : ℂ))
  have h3 := congrArg (fun L => L e) (h1.unique h2)
  simpa [crossDeriv, mul_comm] using h3

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace V] [BorelSpace V] {e : W} {S S' : V ≃ₗᵢ[ℝ] V} {Ψ ζ : W × ℝ → ℝ} {ν : W × ℝ → V}
  {H : W × ℝ → ℂ} {ε : ℝ} {l : ℝ → ℂ} {C : V → ℂ} {f : ℝ → ℝ} {p : V} {b : V → ℂ}

/-- **The slope of the phase does not contribute.** Near the centre this follows from the
reflection, and away from the centre the phase is not critical. -/
theorem PoleSection.exists_slope_bound (h : PoleSection e S S' Ψ ζ ν H ε)
    (m : SectionMarks l C f p b) (hS : S p = p) (hS' : S' p = p) {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ q : FluxParam V, (0, q.1) ∈ tsupport H →
      q.2 ∈ tsupport (markAmplitude l C f p b) → ∀ s : ℝ, |s| ≤ 2 * η →
        fderiv ℝ (timedPhase Ψ ζ ν) (0, (q, s)) (0, ((1, 0), 0)) = 0 → |q.1| < ε / 4) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
      ‖∫ q : FluxParam V, wave k (timedPhase Ψ ζ ν (0, (q, s))) *
        (((crossDeriv e (timedPhase Ψ ζ ν) (0, (q, s)) : ℝ) : ℂ) *
          (H (0, q.1) * markAmplitude l C f p b q.2))‖ ≤ D / k ^ N := by
  let F := timedPhase Ψ ζ ν
  let T := markAmplitude l C f p b
  have hF : ContDiff ℝ ∞ F := h.smooth
  have hT : ContDiff ℝ ∞ T := m.smooth
  have hε := h.radius
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨η, 2 * η, hη, by linarith⟩
  let βW : ContDiffBump (0 : W) := ⟨1, 2, one_pos, one_lt_two⟩
  let Φ : W × (FluxParam V × ℝ) → ℝ := fun z => F (0, z.2)
  let G : W × (FluxParam V × ℝ) → ℂ := fun z => (βW z.1 : ℂ) *
    (((crossDeriv e F (0, z.2) : ℝ) : ℂ) * (((1 - β z.2.1.1 : ℝ) : ℂ) * (H (0, z.2.1.1) *
      (T z.2.1.2 * (χ z.2.2 : ℂ)))))
  have hΦ : ContDiff ℝ ∞ Φ := hF.comp (by fun_prop)
  have g₁ : ContDiff ℝ ∞ fun z : W × (FluxParam V × ℝ) => βW z.1 :=
    βW.contDiff.comp contDiff_fst
  have g₂ : ContDiff ℝ ∞ fun z : W × (FluxParam V × ℝ) => crossDeriv e F (0, z.2) :=
    (contDiff_crossDeriv e hF).comp (by fun_prop)
  have g₃ : ContDiff ℝ ∞ fun z : W × (FluxParam V × ℝ) => 1 - β z.2.1.1 :=
    contDiff_const.sub (β.contDiff.comp (by fun_prop))
  have g₄ : ContDiff ℝ ∞ fun z : W × (FluxParam V × ℝ) => χ z.2.2 :=
    χ.contDiff.comp (by fun_prop)
  have hG : ContDiff ℝ ∞ G := (Complex.ofRealCLM.contDiff.comp g₁).mul
    ((Complex.ofRealCLM.contDiff.comp g₂).mul ((Complex.ofRealCLM.contDiff.comp g₃).mul
      ((h.density.comp (by fun_prop)).mul ((hT.comp (by fun_prop)).mul
        (Complex.ofRealCLM.contDiff.comp g₄)))))
  let A : Set (FluxParam V) := {q | (0, q.1) ∈ tsupport H ∧ q.2 ∈ tsupport T}
  have hA : IsCompact A := h.compact_params m
  let K : Set (W × (FluxParam V × ℝ)) := Metric.closedBall 0 2 ×ˢ (A ×ˢ Metric.closedBall 0 (2 * η))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (hA.prod (isCompact_closedBall _ _))
  let K' : Set (W × (FluxParam V × ℝ)) := K ∩ {z | ε / 4 ≤ |z.2.1.1|}
  have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const (by fun_prop))
  have hGs : tsupport G ⊆ K' := by
    refine closure_minimal (fun z hz => ?_) hK'.isClosed
    have h1 : βW z.1 ≠ 0 := fun h0 => hz (by simp [G, h0])
    have h2 : H (0, z.2.1.1) ≠ 0 := fun h0 => hz (by simp [G, h0])
    have h3 : T z.2.1.2 ≠ 0 := fun h0 => hz (by simp [G, h0])
    have h4 : χ z.2.2 ≠ 0 := fun h0 => hz (by simp [G, h0])
    refine ⟨⟨?_, ⟨subset_tsupport H h2, subset_tsupport T h3⟩, ?_⟩, ?_⟩
    · exact Metric.ball_subset_closedBall (βW.support_eq ▸ mem_support.mpr h1)
    · exact Metric.ball_subset_closedBall (χ.support_eq ▸ mem_support.mpr h4)
    · by_contra h5
      refine hz ?_
      have h6 : β z.2.1.1 = 1 := β.one_of_mem_closedBall
        (mem_closedBall_zero_iff.mpr (not_le.mp h5).le)
      simp [G, h6]
  have hslope (z : W × (FluxParam V × ℝ)) (v : FluxParam V) :
      fderiv ℝ Φ z (0, (v, 0)) = fderiv ℝ F (0, z.2) (0, (v, 0)) := by
    let j : W × (FluxParam V × ℝ) →L[ℝ] W × (FluxParam V × ℝ) :=
      (0 : W × (FluxParam V × ℝ) →L[ℝ] W).prod (ContinuousLinearMap.snd ℝ W (FluxParam V × ℝ))
    have h1 : HasFDerivAt F (fderiv ℝ F (j z)) (j z) :=
      (hF.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt Φ ((fderiv ℝ F (j z)).comp j) z := h1.comp z j.hasFDerivAt
    rw [h2.fderiv]
    rfl
  have hGc : HasCompactSupport G := hK'.of_isClosed_subset (isClosed_tsupport _) hGs
  obtain ⟨D, hD, hb⟩ := exists_family_near (μ := (volume : Measure (FluxParam V)))
    (a := fun w : W => (βW w : ℂ)) hΦ hG hGc (Complex.ofRealCLM.contDiff.comp βW.contDiff)
      (βW.hasCompactSupport.comp_left (g := Complex.ofReal) rfl) ((1 : ℝ), 0) (fun z hz h0 => by
        obtain ⟨⟨-, h1, h2⟩, h3⟩ := hGs hz
        rw [hslope] at h0
        have h4 := hsmall z.2.1 h1.1 h1.2 z.2.2 (mem_closedBall_zero_iff.mp h2) h0
        exact absurd h3 (not_le.mpr h4)) N
  refine ⟨D, hD, fun s hs k hk => ?_⟩
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have hχ : χ s = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hs)
  let g : (ℝ → ℝ) → FluxParam V → ℂ := fun a q => wave k (F (0, (q, s))) *
    (((crossDeriv e F (0, (q, s)) : ℝ) : ℂ) * ((a q.1 : ℂ) * (H (0, q.1) * T q.2)))
  have hgc {a : ℝ → ℝ} (ha : Continuous a) : Continuous (g a) :=
    (hw.comp (hF.continuous.comp (by fun_prop))).mul ((Complex.continuous_ofReal.comp
      ((contDiff_crossDeriv e hF).continuous.comp (by fun_prop))).mul
        ((Complex.continuous_ofReal.comp (ha.comp continuous_fst)).mul
          ((h.density.continuous.comp (by fun_prop)).mul (hT.continuous.comp continuous_snd))))
  have hgi {a : ℝ → ℝ} (ha : Continuous a) : Integrable (g a) := by
    refine (hgc ha).integrable_of_hasCompactSupport (HasCompactSupport.intro hA fun q hq => ?_)
    by_contra h0
    exact hq ⟨subset_tsupport H fun h1 => h0 (by simp [g, h1]),
      subset_tsupport T fun h1 => h0 (by simp [g, h1])⟩
  have hβ' : Continuous fun u => 1 - β u := continuous_const.sub β.continuous
  -- near the centre the integrand is the sum of two odd functions
  let D : ℝ → V := fun u => crossDeriv e ν (0, u)
  let α : ℝ → V := fun u => (1 / 2 : ℝ) • (D u - S (D (-u)))
  let τ : ℝ → V := fun u => (1 / 2 : ℝ) • (D u + S (D (-u)))
  have hD : Continuous D := (contDiff_crossDeriv e h.dir).continuous.comp (by fun_prop)
  have hSD : Continuous fun u => S (D (-u)) := S.continuous.comp (hD.comp continuous_neg)
  have hα : Continuous α := (hD.sub hSD).const_smul _
  have hτ : Continuous τ := (hD.add hSD).const_smul _
  let Λ : FluxParam V → V →L[ℝ] ℝ := fun q => fderiv ℝ radialNorm (ν (0, q.1) - q.2.2.2)
  have hΛ : Continuous Λ := (contDiff_radialNorm.continuous_fderiv (by simp)).comp
    ((h.dir.continuous.comp (by fun_prop)).sub (by fun_prop))
  let A₁ : FluxParam V → ℝ := fun q => q.2.1 * crossDeriv e ζ (0, q.1) + crossDeriv e Ψ (0, q.1) -
    s * Λ q (α q.1)
  let A₂ : FluxParam V → ℝ := fun q => -(s * Λ q (τ q.1))
  have hA₁ : Continuous A₁ := ((Continuous.mul (by fun_prop)
    ((contDiff_crossDeriv e h.slope).continuous.comp (by fun_prop))).add
      ((contDiff_crossDeriv e h.length).continuous.comp (by fun_prop))).sub
        (continuous_const.mul (hΛ.clm_apply (hα.comp continuous_fst)))
  have hA₂ : Continuous A₂ :=
    (continuous_const.mul (hΛ.clm_apply (hτ.comp continuous_fst))).neg
  let E : FluxParam V → ℂ := fun q => (β q.1 : ℂ) * (H (0, q.1) * T q.2)
  have hE : Continuous E := (Complex.continuous_ofReal.comp (β.continuous.comp
    continuous_fst)).mul ((h.density.continuous.comp (by fun_prop)).mul
      (hT.continuous.comp continuous_snd))
  let G' : (FluxParam V → ℝ) → FluxParam V → ℂ := fun a q =>
    wave k (F (0, (q, s))) * ((a q : ℂ) * E q)
  have hGc' {a : FluxParam V → ℝ} (ha : Continuous a) : Continuous (G' a) :=
    (hw.comp (hF.continuous.comp (by fun_prop))).mul ((Complex.continuous_ofReal.comp ha).mul hE)
  have hGi {a : FluxParam V → ℝ} (ha : Continuous a) : Integrable (G' a) := by
    refine (hGc' ha).integrable_of_hasCompactSupport (HasCompactSupport.intro hA fun q hq => ?_)
    by_contra h0
    exact hq ⟨subset_tsupport H fun h1 => h0 (by simp [G', E, h1]),
      subset_tsupport T fun h1 => h0 (by simp [G', E, h1])⟩
  have hnear {q : FluxParam V} (hq : E q ≠ 0) : |q.1| < ε ∧ (0, q.1) ∈ tsupport H := by
    have h0 : β q.1 ≠ 0 := fun h1 => hq (by simp [E, h1])
    have h1 := mem_ball_zero_iff.mp (β.support_eq ▸ mem_support.mpr h0 : q.1 ∈ Metric.ball 0 _)
    rw [Real.norm_eq_abs] at h1
    have h2 : β.rOut = ε / 2 := rfl
    exact ⟨by linarith, subset_tsupport H fun h1 => hq (by simp [E, h1])⟩
  have hFval (q : FluxParam V) (hq : (0, q.1) ∈ tsupport H) : F (0, (q, s)) =
      Ψ (0, q.1) + (⟪q.2.2.1, q.2.2.2⟫ + -(s * radialNorm (ν (0, q.1) - q.2.2.2))) := by
    simp only [F, timedPhase, fluxPhase, h.slope_closed q.1 hq, mul_zero, zero_add]
  have hdiv : ∀ x y : V, (1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) • (x + y) = x := fun x y => by module
  have hodd₁ : ∫ q, G' A₁ q = 0 := by
    refine integral_eq_zero_of_odd (Or.inr rfl) S (hGc' hA₁) fun q => ?_
    have e1 : (markReflection (-1) S q).1 = -q.1 := neg_one_mul q.1
    have e4 : T (markReflection (-1) S q).2 = T q.2 := m.amplitude_map hS q.2.1 q.2.2.1 q.2.2.2
    have e5 : (markReflection (-1) S q).2.2.2 = S q.2.2.2 := rfl
    have e6 : (markReflection (-1) S q).2.2.1 = S q.2.2.1 := rfl
    have e7 : (markReflection (-1) S q).2.1 = q.2.1 := rfl
    have hEq (hq : |q.1| < ε) : E (markReflection (-1) S q) = E q := by
      simp only [E, e1, e4, β.neg, h.density_even q.1 hq]
    by_cases hq : E q = 0
    · have h1 : E (markReflection (-1) S q) = 0 := by
        by_contra h2
        have h3 := (hnear h2).1
        rw [e1, abs_neg] at h3
        exact h2 ((hEq h3).trans hq)
      simp only [G', hq, h1, mul_zero, neg_zero]
    obtain ⟨hu, hs1⟩ := hnear hq
    have hs2 : (0, (markReflection (-1) S q).1) ∈ tsupport H :=
      (hnear (by rw [hEq hu]; exact hq)).2
    have h1 : F (0, (markReflection (-1) S q, s)) = F (0, (q, s)) := by
      rw [hFval _ hs2, hFval _ hs1, e1, e5, e6, h.length_even _ hu, h.dir_even _ hu, ← map_sub,
        radialNorm_map, S.inner_map_map]
    have h2 : α (-q.1) = -S (α q.1) := by
      simp only [α, neg_neg, map_smul, map_sub, h.involution]
      module
    have h3 : Λ (markReflection (-1) S q) (α (-q.1)) = -Λ q (α q.1) := by
      simp only [Λ]
      rw [e1, e5, h.dir_even _ hu, ← map_sub, h2, map_neg, fderiv_radialNorm_map]
    have h4 : A₁ (markReflection (-1) S q) = -A₁ q := by
      simp only [A₁]
      rw [e1, h3, e7, h.slope_odd _ hu, h.length_odd _ hu]
      ring
    simp only [G', h1, h4, hEq hu]
    push_cast
    ring
  have hodd₂ : ∫ q, G' A₂ q = 0 := by
    refine integral_eq_zero_of_odd (Or.inl rfl) S' (hGc' hA₂) fun q => ?_
    have e1 : (markReflection 1 S' q).1 = q.1 := one_mul q.1
    have e4 : T (markReflection 1 S' q).2 = T q.2 := m.amplitude_map hS' q.2.1 q.2.2.1 q.2.2.2
    have e5 : (markReflection 1 S' q).2.2.2 = S' q.2.2.2 := rfl
    have e6 : (markReflection 1 S' q).2.2.1 = S' q.2.2.1 := rfl
    have hEq : E (markReflection 1 S' q) = E q := by simp only [E, e1, e4]
    by_cases hq : E q = 0
    · simp only [G', hEq, hq, mul_zero, neg_zero]
    obtain ⟨hu, hs1⟩ := hnear hq
    have h0 : ν (0, q.1) - S' q.2.2.2 = S' (ν (0, q.1) - q.2.2.2) := by
      rw [map_sub, h.dir_second _ hu]
    have h1 : F (0, (markReflection 1 S' q, s)) = F (0, (q, s)) := by
      rw [hFval _ (by rwa [e1]), hFval _ hs1, e1, e5, e6, h0, radialNorm_map, S'.inner_map_map]
    have h2 : τ q.1 = S' (-τ q.1) := by
      rw [map_neg]
      simp only [τ, D, map_smul, h.dir_odd _ hu, smul_neg, neg_neg]
    have h3 : Λ (markReflection 1 S' q) (τ q.1) = -Λ q (τ q.1) := by
      simp only [Λ]
      rw [e1, e5, h0]
      conv_lhs => rw [h2]
      rw [fderiv_radialNorm_map, map_neg]
    have h4 : A₂ (markReflection 1 S' q) = -A₂ q := by
      simp only [A₂]
      rw [e1, h3]
      ring
    simp only [G', h1, h4, hEq]
    push_cast
    ring
  have hodd : ∫ q, g β q = 0 := by
    have h1 : ∫ q, g β q = (∫ q, G' A₁ q) + ∫ q, G' A₂ q := by
      rw [← integral_add (hGi hA₁) (hGi hA₂)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have h2 : crossDeriv e F (0, (q, s)) = A₁ q + A₂ q := by
        have h3 : Λ q (D q.1) = Λ q (α q.1) + Λ q (τ q.1) := by
          rw [← map_add]
          exact congrArg _ (hdiv _ _).symm
        rw [crossDeriv_timedPhase h.length h.slope h.dir]
        change _ - s * Λ q (D q.1) = _
        rw [h3]
        simp only [A₁, A₂]
        ring
      simp only [g, G', E, h2]
      push_cast
      ring
    rw [h1, hodd₁, hodd₂, add_zero]
  have hfar : ∫ q, g (fun u => 1 - β u) q = ∫ q, wave k (Φ (0, (q, s))) * G (0, (q, s)) := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h1 : βW 0 = 1 := βW.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp only [g, Φ, G, h1, hχ, Complex.ofReal_one, one_mul, mul_one]
  have hsum : ∫ q : FluxParam V, wave k (F (0, (q, s))) * (((crossDeriv e F (0, (q, s)) : ℝ) : ℂ) *
      (H (0, q.1) * T q.2)) = ∫ q, g (fun u => 1 - β u) q := by
    rw [← add_zero (∫ q, g (fun u => 1 - β u) q), ← hodd, ← integral_add (hgi hβ')
      (hgi β.continuous)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [g]
    push_cast
    ring
  change ‖∫ q : FluxParam V, wave k (F (0, (q, s))) * (((crossDeriv e F (0, (q, s)) : ℝ) : ℂ) *
      (H (0, q.1) * T q.2))‖ ≤ _
  rw [hsum, hfar]
  exact (hb s k hk).2 0

/-- The numerator, the amplitude of the marks, without a cutoff in the short time. -/
def pairedAmplitude (H : W × ℝ → ℂ) (T : ℝ × (V × V) → ℂ) (z : W × (FluxParam V × ℝ)) : ℂ :=
  H (z.1, z.2.1.1) * T z.2.1.2

/-- **The flux across a simple pole.** -/
theorem PoleSection.exists_pole_flux (h : PoleSection e S S' Ψ ζ ν H ε)
    (m : SectionMarks l C f p b) (hS : S p = p) (hS' : S' p = p) {a : W → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) {R : ℝ} (hR : 0 < R) (hone : ∀ y, ‖y‖ < R → a y = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ η → ∀ k : ℝ, 1 ≤ k →
      Integrable (poleFamilyTerm e a (timedPhase Ψ ζ ν)
        (pairedAmplitude H (markAmplitude l C f p b)) k s)
          ((volume : Measure (FluxParam V)).prod volume) ∧
      ‖(∫ z, poleFamilyTerm e a (timedPhase Ψ ζ ν) (pairedAmplitude H (markAmplitude l C f p b))
          k s z ∂((volume : Measure (FluxParam V)).prod volume)) -
        ((2 * Real.pi / k : ℝ) : ℂ) ^ (finrank ℝ W + finrank ℝ V) * ((s : ℂ) * wave k (-s) *
          ∫ u : ℝ, wave k (Ψ (0, u)) *
            (crossDeriv e H (0, u) * ((⟪ν (0, u), p⟫ : ℝ) : ℂ)))‖ ≤ D / k ^ N := by
  let F := timedPhase Ψ ζ ν
  let T := markAmplitude l C f p b
  have hF : ContDiff ℝ ∞ F := h.smooth
  have hT : ContDiff ℝ ∞ T := m.smooth
  obtain ⟨η₁, hη₁, hsmall⟩ := h.exists_small_time m hR h.radius
  obtain ⟨η₂, hη₂, hclosed⟩ := exists_closed_flux m h.length h.slope h.dir
  let η := min (η₁ / 2) η₂
  have hη : 0 < η := lt_min (by positivity) hη₂
  have hη1 : 2 * η ≤ η₁ := by linarith [min_le_left (η₁ / 2) η₂]
  refine ⟨η, hη, fun N => ?_⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨η, 2 * η, hη, by linarith⟩
  let G := timedAmplitude H T χ
  have hG : ContDiff ℝ ∞ G := (h.density.comp (by fun_prop)).mul ((hT.comp (by fun_prop)).mul
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (by fun_prop))))
  let j : ((W × ℝ) × (ℝ × (V × V))) × ℝ → W × (FluxParam V × ℝ) :=
    fun z => (z.1.1.1, ((z.1.1.2, z.1.2), z.2))
  have hK : IsCompact (j '' ((tsupport H ×ˢ tsupport T) ×ˢ Metric.closedBall 0 (2 * η))) :=
    ((h.compact.isCompact.prod m.compact.isCompact).prod (isCompact_closedBall _ _)).image
      (by fun_prop)
  have hGs : tsupport G ⊆ j '' ((tsupport H ×ˢ tsupport T) ×ˢ Metric.closedBall 0 (2 * η)) := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    refine ⟨(((z.1, z.2.1.1), z.2.1.2), z.2.2), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact subset_tsupport H fun h0 => hz (by simp [G, timedAmplitude, h0])
    · exact subset_tsupport T fun h0 => hz (by simp [G, timedAmplitude, h0])
    · exact Metric.ball_subset_closedBall (χ.support_eq ▸ mem_support.mpr fun h0 =>
        hz (by simp [G, timedAmplitude, h0]))
  obtain ⟨D₁, hD₁, b₁⟩ := exists_pole_matching (volume : Measure (FluxParam V)) hF hG
    (hK.of_isClosed_subset (isClosed_tsupport _) hGs) ha hac hR hone h.normal ((1 : ℝ), 0)
    (fun x hx h0 => by
      obtain ⟨⟨⟨y, t⟩, s⟩, ⟨⟨hy, ht⟩, hs⟩, hj⟩ := hGs hx
      obtain ⟨h1, h2⟩ := Prod.mk.inj hj
      subst h2
      simp only at h1
      have h3 : (0, y.2) ∈ tsupport H := by rw [← h1]; exact hy
      exact (hsmall (y.2, t) h3 ht s ((mem_closedBall_zero_iff.mp hs).trans hη1) h0).1) N
  obtain ⟨D₂, hD₂, b₂⟩ := h.exists_slope_bound m hS hS' hη (fun q hq ht s hs h0 =>
    (hsmall q hq ht s (hs.trans hη1) h0).2) (N + 1)
  let h₁ : ℝ → ℂ := fun u => crossDeriv e H (0, u)
  have hline : Continuous fun u : ℝ => ((0 : W), u) := by fun_prop
  have hh₁ : Continuous h₁ := (contDiff_crossDeriv e h.density).continuous.comp hline
  have hsupp (u : ℝ) (hu : h₁ u ≠ 0) : (0, u) ∈ tsupport H :=
    tsupport_crossDeriv e H (subset_tsupport _ hu)
  have hh₁c : HasCompactSupport h₁ := HasCompactSupport.intro
    (h.compact.isCompact.image continuous_snd) fun u hu => by
      by_contra h0
      exact hu ⟨(0, u), hsupp u h0, rfl⟩
  obtain ⟨D₃, hD₃, b₃⟩ := hclosed h₁ hh₁ hh₁c
    (fun u hu => ⟨h.unit_support (hsupp u hu), h.slope_closed u (hsupp u hu)⟩) N
  refine ⟨D₁ + (2 * Real.pi) ^ finrank ℝ W * (D₂ + D₃), by positivity, fun s hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have hχ : χ s = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hs)
  have hterm : poleFamilyTerm e a F (pairedAmplitude H T) k s = poleFamilyTerm e a F G k s := by
    funext z
    simp only [poleFamilyTerm, pairedAmplitude, G, timedAmplitude, hχ, Complex.ofReal_one, mul_one]
  obtain ⟨hi, e₁⟩ := b₁ s k hk
  have e₂ := b₂ s hs k hk
  have e₃ := b₃ s (hs.trans (min_le_right _ _)) k hk
  change Integrable (poleFamilyTerm e a F (pairedAmplitude H T) k s) _ ∧
    ‖(∫ z, poleFamilyTerm e a F (pairedAmplitude H T) k s z ∂_) - _‖ ≤ _
  rw [hterm]
  refine ⟨hi, ?_⟩
  let g₁ : FluxParam V → ℂ := fun q => wave k (F (0, (q, s))) *
    (((crossDeriv e F (0, (q, s)) : ℝ) : ℂ) * (H (0, q.1) * T q.2))
  let g₂ : FluxParam V → ℂ := fun q => wave k (F (0, (q, s))) * (h₁ q.1 * T q.2)
  have hA : IsCompact {q : FluxParam V | (0, q.1) ∈ tsupport H ∧ q.2 ∈ tsupport T} :=
    h.compact_params m
  have hwF : Continuous fun q : FluxParam V => wave k (F (0, (q, s))) :=
    hw.comp (hF.continuous.comp (by fun_prop))
  have i₁ : Integrable g₁ := by
    refine (hwF.mul ((Complex.continuous_ofReal.comp ((contDiff_crossDeriv e
      hF).continuous.comp (by fun_prop))).mul ((h.density.continuous.comp (by fun_prop)).mul
        (hT.continuous.comp continuous_snd)))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hA fun q hq => ?_)
    by_contra h0
    exact hq ⟨subset_tsupport H fun h1 => h0 (by simp [h1]),
      subset_tsupport T fun h1 => h0 (by simp [h1])⟩
  have i₂ : Integrable g₂ := by
    refine (hwF.mul ((hh₁.comp continuous_fst).mul (hT.continuous.comp
      continuous_snd))).integrable_of_hasCompactSupport (HasCompactSupport.intro hA fun q hq => ?_)
    by_contra h0
    exact hq ⟨hsupp _ fun h1 => h0 (by simp [h1]), subset_tsupport T fun h1 => h0 (by simp [h1])⟩
  have hsplit : ∫ q : FluxParam V, wave k (F (0, (q, s))) * crossAmplitude e F G k (0, (q, s)) =
      Complex.I * k * (∫ q, g₁ q) + ∫ q, g₂ q := by
    rw [← integral_const_mul, ← integral_add (i₁.const_mul _) i₂]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [crossAmplitude, G]
    rw [crossDeriv_timedAmplitude e h.density T χ hG]
    simp only [timedAmplitude, g₁, g₂, h₁, hχ, Complex.ofReal_one, mul_one]
    ring
  rw [hsplit] at e₁
  change ‖∫ q, g₁ q‖ ≤ _ at e₂
  change ‖(∫ q, g₂ q) - _‖ ≤ _ at e₃
  have hc : ‖((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W‖ ≤ (2 * Real.pi) ^ finrank ℝ W := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk) _
  have e₄ : ‖Complex.I * k * (∫ q, g₁ q)‖ ≤ D₂ / k ^ N := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    refine (mul_le_mul_of_nonneg_left e₂ hk0.le).trans_eq ?_
    rw [pow_succ]
    field_simp
  rw [pow_add]
  generalize ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W = c at *
  generalize ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V = c' at *
  generalize (s : ℂ) * wave k (-s) * _ = Y at *
  generalize (∫ q, g₂ q) = X₂ at *
  generalize Complex.I * k * (∫ q, g₁ q) = X₁ at *
  generalize (∫ z, poleFamilyTerm e a F G k s z ∂_) = X at *
  have h5 : X - c * c' * Y = (X - c * (X₁ + X₂)) + c * (X₁ + (X₂ - c' * Y)) := by ring
  rw [h5, add_div]
  refine (norm_add_le _ _).trans (add_le_add e₁ ?_)
  rw [norm_mul, mul_div_assoc, add_div]
  exact mul_le_mul hc ((norm_add_le _ _).trans (add_le_add e₄ e₃)) (norm_nonneg _) (by positivity)

end HearingTetrahedra.Wave.RowEvaluation
