import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nonstationary phase, uniformly in parameters

The phase and the amplitude depend smoothly on a parameter `p` and on the variable of
integration `q`. If the derivative of the phase in a direction `v p` does not vanish on the
support of the amplitude, the integral over `q` decays faster than every power of the frequency,
uniformly in `p`.
-/

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The derivative in the second variable, in a direction that depends on the first. -/
def sliceDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : P → Q)
    (f : P × Q → F) (z : P × Q) : F := fderiv ℝ f z (0, v z.1)

/-- The unimodular oscillation with frequency `K`. -/
def wave (K t : ℝ) : ℂ := Complex.exp (Complex.I * ((K * t : ℝ) : ℂ))

/-- The oscillation has modulus one. -/
theorem norm_wave (K t : ℝ) : ‖wave K t‖ = 1 := by
  rw [wave, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The oscillation is smooth. -/
theorem contDiff_wave (K : ℝ) : ContDiff ℝ ∞ (wave K) := by
  unfold wave
  exact (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp

/-- The derivative of the oscillation. -/
theorem hasDerivAt_wave (K t : ℝ) : HasDerivAt (wave K) (Complex.I * K * wave K t) t := by
  have h1 : HasDerivAt (fun t : ℝ => K * t) K t := by
    simpa using (hasDerivAt_id t).const_mul K
  have h2 := (h1.ofReal_comp.const_mul Complex.I).cexp
  refine h2.congr_deriv ?_
  unfold wave
  ring

/-- The derivative in the second variable is smooth. -/
theorem contDiff_sliceDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : P → Q}
    (hv : ContDiff ℝ ∞ v) {f : P × Q → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sliceDeriv v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const.prodMk (hv.comp contDiff_fst))

/-- The derivative in the second variable does not enlarge the support. -/
theorem tsupport_sliceDeriv_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : P → Q) (f : P × Q → F) : tsupport (sliceDeriv v f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra h
  apply hz
  rw [sliceDeriv, fderiv_of_notMem_tsupport ℝ h]
  rfl

/-- The derivative of a slice. -/
theorem fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : P → Q)
    {f : P × Q → F} (hf : ContDiff ℝ ∞ f) (p : P) (q : Q) :
    fderiv ℝ (fun q => f (p, q)) q (v p) = sliceDeriv v f (p, q) := by
  have h1 := (hf.differentiable (by simp) (p, q)).hasFDerivAt
  have h2 := h1.comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) p q)
  have h3 : fderiv ℝ (fun q => f (p, q)) q = _ := h2.fderiv
  rw [h3]
  simp [sliceDeriv]

omit [NormedSpace ℝ P] [NormedSpace ℝ Q] in
/-- A slice of a compactly supported function has compact support. -/
theorem hasCompactSupport_slice {F : Type*} [Zero F] {f : P × Q → F}
    (hf : HasCompactSupport f) (p : P) : HasCompactSupport fun q => f (p, q) := by
  apply HasCompactSupport.intro (hf.isCompact.image continuous_snd)
  intro q hq
  by_contra h
  exact hq ⟨(p, q), subset_tsupport f h, rfl⟩

/-- The amplitude divided by the derivative of the phase. -/
def quotient (ψ : P × Q → ℝ) (v : P → Q) (g : P × Q → ℂ) (z : P × Q) : ℂ :=
  g z * ((sliceDeriv v ψ z : ℝ) : ℂ)⁻¹

/-- The quotient is smooth when the denominator does not vanish on the support. -/
theorem contDiff_quotient {ψ : P × Q → ℝ} {v : P → Q} {g : P × Q → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hv : ContDiff ℝ ∞ v) (hg : ContDiff ℝ ∞ g) (hn : ∀ z ∈ tsupport g, sliceDeriv v ψ z ≠ 0) :
    ContDiff ℝ ∞ (quotient ψ v g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport g
  · have hd : ContDiff ℝ ∞ fun z => ((sliceDeriv v ψ z : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_sliceDeriv hv hψ)
    exact hg.contDiffAt.mul (hd.contDiffAt.inv (Complex.ofReal_ne_zero.mpr (hn z hz)))
  · have h0 : quotient ψ v g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [quotient, hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The quotient does not enlarge the support. -/
theorem tsupport_quotient_subset (ψ : P × Q → ℝ) (v : P → Q) (g : P × Q → ℂ) :
    tsupport (quotient ψ v g) ⊆ tsupport g := by
  apply closure_mono
  intro z hz h
  exact hz (by simp [quotient, h])

variable [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
  (μ : Measure Q) [μ.IsAddHaarMeasure]

/-- One integration by parts in the second variable. -/
theorem integral_wave_step {ψ : P × Q → ℝ} {v : P → Q} {g : P × Q → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hv : ContDiff ℝ ∞ v) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hn : ∀ z ∈ tsupport g, sliceDeriv v ψ z ≠ 0) (p : P) (K : ℝ) :
    Complex.I * K * ∫ q, wave K (ψ (p, q)) * g (p, q) ∂μ =
      -∫ q, wave K (ψ (p, q)) * sliceDeriv v (quotient ψ v g) (p, q) ∂μ := by
  have hs : ContDiff ℝ ∞ fun q : Q => (p, q) := contDiff_const.prodMk contDiff_id
  have hb := contDiff_quotient hψ hv hg hn
  have hbc : HasCompactSupport (quotient ψ v g) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_quotient_subset ψ v g)
  have hbs : ContDiff ℝ ∞ fun q => quotient ψ v g (p, q) := hb.comp hs
  have hbsc : HasCompactSupport fun q => quotient ψ v g (p, q) := hasCompactSupport_slice hbc p
  have hw : ContDiff ℝ ∞ fun q => wave K (ψ (p, q)) := (contDiff_wave K).comp (hψ.comp hs)
  have hdw (q : Q) : fderiv ℝ (fun q => wave K (ψ (p, q))) q (v p) =
      Complex.I * K * wave K (ψ (p, q)) * ((sliceDeriv v ψ (p, q) : ℝ) : ℂ) := by
    have h1 : HasFDerivAt (fun q => ψ (p, q)) (fderiv ℝ (fun q => ψ (p, q)) q) q :=
      ((hψ.comp hs).differentiable (by simp) q).hasFDerivAt
    have h2 := (hasDerivAt_wave K (ψ (p, q))).hasFDerivAt.comp q h1
    have h3 : fderiv ℝ (fun q => wave K (ψ (p, q))) q = _ := h2.fderiv
    rw [h3, ← fderiv_slice v hψ p q]
    simp [mul_comm]
  have hint : ∀ f : Q → ℂ, Continuous f → HasCompactSupport f → Integrable f μ :=
    fun f h h' => h.integrable_of_hasCompactSupport h'
  have hdc : Continuous fun q => fderiv ℝ (fun q => quotient ψ v g (p, q)) q (v p) :=
    (hbs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc' : Continuous fun q => fderiv ℝ (fun q => wave K (ψ (p, q))) q (v p) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v p)
    (f := fun q => wave K (ψ (p, q))) (g := fun q => quotient ψ v g (p, q))
    (hint _ (hdc'.mul hbs.continuous) hbsc.mul_left)
    (hint _ (hw.continuous.mul hdc) (hbsc.fderiv_apply ℝ (v p)).mul_left)
    (hint _ (hw.continuous.mul hbs.continuous) hbsc.mul_left)
    (fun q _ => hw.differentiable (by simp) q) (fun q _ => hbs.differentiable (by simp) q)
  simp only [fderiv_slice v hb p] at h
  rw [h, neg_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [hdw]
  by_cases hz : (p, q) ∈ tsupport g
  · have h0 : ((sliceDeriv v ψ (p, q) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn _ hz)
    unfold quotient
    field_simp
  · simp [quotient, image_eq_zero_of_notMem_tsupport hz]

omit [NormedSpace ℝ P] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- A smooth compactly supported amplitude has uniformly bounded slice integrals. -/
theorem exists_slice_bound {g : P × Q → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (w : Q → ℂ), (∀ q, ‖w q‖ = 1) →
      ‖∫ q, w q * g (p, q) ∂μ‖ ≤ C := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  have hS : IsCompact (Prod.snd '' tsupport g) := hc.isCompact.image continuous_snd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * μ.real (Prod.snd '' tsupport g), by positivity, fun p w hw => ?_⟩
  have h0 : ∀ q, q ∉ Prod.snd '' tsupport g → w q * g (p, q) = 0 := by
    intro q hq
    rw [image_eq_zero_of_notMem_tsupport fun h => hq ⟨(p, q), h, rfl⟩, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun q _ => ?_
  rw [norm_mul, hw, one_mul]
  exact hM _

/-- Uniform nonstationary phase: if the phase has a nonzero derivative in the direction
`v p` on the support of the amplitude, every power of the frequency is gained, uniformly
in the parameter. -/
theorem exists_uniform_decay {ψ : P × Q → ℝ} {v : P → Q} (hψ : ContDiff ℝ ∞ ψ)
    (hv : ContDiff ℝ ∞ v) (N : ℕ) : ∀ {g : P × Q → ℂ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ z ∈ tsupport g, sliceDeriv v ψ z ≠ 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (K : ℝ), 0 < K →
        ‖∫ q, wave K (ψ (p, q)) * g (p, q) ∂μ‖ ≤ C / K ^ N := by
  induction N with
  | zero =>
    intro g hg hc _
    obtain ⟨C, hC, h⟩ := exists_slice_bound μ hg.continuous hc
    exact ⟨C, hC, fun p K _ => by simpa using h p _ fun q => norm_wave K _⟩
  | succ N ih =>
    intro g hg hc hn
    have hsub := (tsupport_sliceDeriv_subset v (quotient ψ v g)).trans
      (tsupport_quotient_subset ψ v g)
    obtain ⟨C, hC, h⟩ := ih (contDiff_sliceDeriv hv (contDiff_quotient hψ hv hg hn))
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub)
      (fun z hz => hn z (hsub hz))
    refine ⟨C, hC, fun p K hK => ?_⟩
    have hstep := congrArg norm (integral_wave_step μ hψ hv hg hc hn p K)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hK, norm_neg] at hstep
    have h1 := h p K hK
    rw [← hstep] at h1
    rw [pow_succ, ← div_div, le_div_iff₀ hK, mul_comm]
    exact h1

end HearingTetrahedra.Wave.RowEvaluation
