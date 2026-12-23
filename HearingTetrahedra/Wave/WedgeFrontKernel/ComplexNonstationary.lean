import HearingTetrahedra.Wave.RowEvaluation.LocalMatching

/-!
# Nonstationary phase with a complex phase

An oscillatory integral with a complex phase of nonnegative imaginary part decays faster than
every power of the frequency, uniformly in parameters, if at every point of the support of the
amplitude some derivative of the phase in the variable of integration does not vanish.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The oscillation with a complex phase. -/
def phaseExp (K : ℝ) (w : ℂ) : ℂ := Complex.exp (Complex.I * K * w)

/-- The oscillation is bounded if the phase has nonnegative imaginary part. -/
theorem norm_phaseExp_le {K : ℝ} (hK : 0 ≤ K) {w : ℂ} (hw : 0 ≤ w.im) : ‖phaseExp K w‖ ≤ 1 := by
  rw [phaseExp, Complex.norm_exp, Real.exp_le_one_iff]
  have h : (Complex.I * K * w).re = -(K * w.im) := by simp
  rw [h]
  exact neg_nonpos.mpr (mul_nonneg hK hw)

/-- The oscillation is smooth. -/
theorem contDiff_phaseExp (K : ℝ) : ContDiff ℝ ∞ (phaseExp K) := by
  unfold phaseExp
  exact (contDiff_const.mul contDiff_id).cexp

variable {P Q ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Fintype ι]

/-- The derivative of a function in a fixed direction of the second variable. -/
abbrev partialAt (e : Q) (f : P × Q → ℂ) : P × Q → ℂ := sliceDeriv (fun _ : P => e) f

/-- The squared length of the gradient along a finite family of directions. -/
def gradientSquare (e : ι → Q) (Φ : P × Q → ℂ) (z : P × Q) : ℂ :=
  ∑ i, conj (partialAt (e i) Φ z) * partialAt (e i) Φ z

/-- The components of the amplitude along the conjugate gradient. -/
def gradientQuotient (e : ι → Q) (Φ g : P × Q → ℂ) (i : ι) (z : P × Q) : ℂ :=
  g z * (conj (partialAt (e i) Φ z) * (gradientSquare e Φ z)⁻¹)

/-- The squared length does not vanish when some derivative does not vanish. -/
theorem gradientSquare_ne_zero {e : ι → Q} {Φ : P × Q → ℂ} {z : P × Q}
    (h : ∃ i, partialAt (e i) Φ z ≠ 0) : gradientSquare e Φ z ≠ 0 := by
  have h1 : gradientSquare e Φ z = ((∑ i, ‖partialAt (e i) Φ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [gradientSquare, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  obtain ⟨i, hi⟩ := h
  rw [h1]
  refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩

/-- The components are smooth. -/
theorem contDiff_gradientQuotient {e : ι → Q} {Φ g : P × Q → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hg : ContDiff ℝ ∞ g) (hn : ∀ z ∈ tsupport g, ∃ i, partialAt (e i) Φ z ≠ 0) (i : ι) :
    ContDiff ℝ ∞ (gradientQuotient e Φ g i) := by
  have hd (j : ι) : ContDiff ℝ ∞ (partialAt (e j) Φ) := contDiff_sliceDeriv contDiff_const hΦ
  have hc (j : ι) : ContDiff ℝ ∞ fun z => conj (partialAt (e j) Φ z) :=
    Complex.conjCLE.contDiff.comp (hd j)
  have hS : ContDiff ℝ ∞ (gradientSquare e Φ) := by
    unfold gradientSquare
    exact ContDiff.sum fun j _ => (hc j).mul (hd j)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport g
  · exact hg.contDiffAt.mul ((hc i).contDiffAt.mul
      (hS.contDiffAt.inv (gradientSquare_ne_zero (hn z hz))))
  · have h0 : gradientQuotient e Φ g i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [gradientQuotient, hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The components do not enlarge the support. -/
theorem tsupport_gradientQuotient_subset (e : ι → Q) (Φ g : P × Q → ℂ) (i : ι) :
    tsupport (gradientQuotient e Φ g i) ⊆ tsupport g := by
  apply closure_mono
  intro z hz h
  exact hz (by simp [gradientQuotient, h])

/-- The amplitude after one integration by parts. -/
def nextAmplitude (e : ι → Q) (Φ g : P × Q → ℂ) (z : P × Q) : ℂ :=
  ∑ i, partialAt (e i) (gradientQuotient e Φ g i) z

/-- The amplitude after one integration by parts is smooth. -/
theorem contDiff_nextAmplitude {e : ι → Q} {Φ g : P × Q → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hg : ContDiff ℝ ∞ g) (hn : ∀ z ∈ tsupport g, ∃ i, partialAt (e i) Φ z ≠ 0) :
    ContDiff ℝ ∞ (nextAmplitude e Φ g) := by
  unfold nextAmplitude
  exact ContDiff.sum fun i _ =>
    contDiff_sliceDeriv contDiff_const (contDiff_gradientQuotient hΦ hg hn i)

/-- One integration by parts does not enlarge the support. -/
theorem tsupport_nextAmplitude_subset (e : ι → Q) (Φ g : P × Q → ℂ) :
    tsupport (nextAmplitude e Φ g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  by_contra h
  apply hz
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : z ∉ tsupport (partialAt (e i) (gradientQuotient e Φ g i)) := fun h2 =>
    h (tsupport_gradientQuotient_subset e Φ g i (tsupport_sliceDeriv_subset _ _ h2))
  exact image_eq_zero_of_notMem_tsupport h1

variable [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
  (μ : Measure Q) [μ.IsAddHaarMeasure]

/-- Integration by parts in one direction. -/
theorem integral_phaseExp_part {Φ a : P × Q → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (e : Q) (p : P) (K : ℝ) :
    Integrable (fun q => phaseExp K (Φ (p, q)) * partialAt e a (p, q)) μ ∧
    Integrable (fun q => phaseExp K (Φ (p, q)) * (a (p, q) * partialAt e Φ (p, q))) μ ∧
    ∫ q, phaseExp K (Φ (p, q)) * partialAt e a (p, q) ∂μ =
      -(Complex.I * K * ∫ q, phaseExp K (Φ (p, q)) * (a (p, q) * partialAt e Φ (p, q)) ∂μ) := by
  have hs : ContDiff ℝ ∞ fun q : Q => (p, q) := contDiff_const.prodMk contDiff_id
  have has : ContDiff ℝ ∞ fun q => a (p, q) := ha.comp hs
  have hac : HasCompactSupport fun q => a (p, q) := hasCompactSupport_slice hc p
  have hw : ContDiff ℝ ∞ fun q => phaseExp K (Φ (p, q)) := (contDiff_phaseExp K).comp (hΦ.comp hs)
  have hdw (q : Q) : fderiv ℝ (fun q => phaseExp K (Φ (p, q))) q e =
      Complex.I * K * phaseExp K (Φ (p, q)) * partialAt e Φ (p, q) := by
    have h1 : HasFDerivAt (fun q => Φ (p, q)) (fderiv ℝ (fun q => Φ (p, q)) q) q :=
      ((hΦ.comp hs).differentiable (by simp) q).hasFDerivAt
    have h2 := (h1.const_mul (Complex.I * K)).cexp
    have h3 : fderiv ℝ (fun q => phaseExp K (Φ (p, q))) q = _ := h2.fderiv
    have h4 := fderiv_slice (fun _ : P => e) hΦ p q
    rw [h3, partialAt, ← h4]
    simp only [smul_apply, smul_eq_mul, phaseExp]
    ring
  have hda (q : Q) : fderiv ℝ (fun q => a (p, q)) q e = partialAt e a (p, q) :=
    fderiv_slice (fun _ : P => e) ha p q
  have hint : ∀ f : Q → ℂ, Continuous f → HasCompactSupport f → Integrable f μ :=
    fun f h h' => h.integrable_of_hasCompactSupport h'
  have hdc : Continuous fun q => fderiv ℝ (fun q => a (p, q)) q e :=
    (has.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc' : Continuous fun q => fderiv ℝ (fun q => phaseExp K (Φ (p, q))) q e :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi1 := hint _ (hw.continuous.mul hdc) (hac.fderiv_apply ℝ e).mul_left
  have hi2 := hint _ (hdc'.mul has.continuous) hac.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := e)
    (f := fun q => phaseExp K (Φ (p, q))) (g := fun q => a (p, q)) hi2 hi1
    (hint _ (hw.continuous.mul has.continuous) hac.mul_left)
    (fun q _ => hw.differentiable (by simp) q) (fun q _ => has.differentiable (by simp) q)
  simp only [hda] at h hi1
  have hD : Continuous fun q => partialAt e Φ (p, q) :=
    ((contDiff_sliceDeriv (contDiff_const (c := e)) hΦ).comp hs).continuous
  refine ⟨hi1, hint _ (hw.continuous.mul (has.continuous.mul hD)) hac.mul_right.mul_left, ?_⟩
  rw [h, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [hdw]
  ring

/-- One integration by parts along the conjugate gradient. -/
theorem integral_phaseExp_step {e : ι → Q} {Φ g : P × Q → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hn : ∀ z ∈ tsupport g, ∃ i, partialAt (e i) Φ z ≠ 0) (p : P) (K : ℝ) :
    ∫ q, phaseExp K (Φ (p, q)) * nextAmplitude e Φ g (p, q) ∂μ =
      -(Complex.I * K * ∫ q, phaseExp K (Φ (p, q)) * g (p, q) ∂μ) := by
  have h (i : ι) := integral_phaseExp_part μ hΦ (contDiff_gradientQuotient hΦ hg hn i)
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_gradientQuotient_subset e Φ g i)) (e i) p K
  have h1 : ∫ q, phaseExp K (Φ (p, q)) * nextAmplitude e Φ g (p, q) ∂μ =
      ∑ i, ∫ q, phaseExp K (Φ (p, q)) * partialAt (e i) (gradientQuotient e Φ g i) (p, q) ∂μ := by
    rw [← integral_finsetSum _ fun i _ => (h i).1]
    simp only [nextAmplitude, Finset.mul_sum]
  rw [h1, Finset.sum_congr rfl fun i _ => (h i).2.2, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => (h i).2.1]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  rw [← Finset.mul_sum]
  congr 1
  by_cases hz : (p, q) ∈ tsupport g
  · have h2 := gradientSquare_ne_zero (hn _ hz)
    calc _ = g (p, q) * (gradientSquare e Φ (p, q))⁻¹ * gradientSquare e Φ (p, q) := by
          rw [gradientSquare, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [gradientQuotient, gradientSquare]
          ring
      _ = _ := by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  · simp [gradientQuotient, image_eq_zero_of_notMem_tsupport hz]

/-- Nonstationary phase with a complex phase, uniformly in the parameter. -/
theorem exists_complex_decay {e : ι → Q} {Φ : P × Q → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (N : ℕ) :
    ∀ {g : P × Q → ℂ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ z ∈ tsupport g, ∃ i, partialAt (e i) Φ z ≠ 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (K : ℝ), 0 < K →
        (∀ q, (p, q) ∈ tsupport g → 0 ≤ (Φ (p, q)).im) →
        ‖∫ q, phaseExp K (Φ (p, q)) * g (p, q) ∂μ‖ ≤ C / K ^ N := by
  induction N with
  | zero =>
    intro g hg hc _
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hc
    have hS : IsCompact (Prod.snd '' tsupport g) := hc.isCompact.image continuous_snd
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine ⟨M * μ.real (Prod.snd '' tsupport g), by positivity, fun p K hK him => ?_⟩
    have h0 : ∀ q, q ∉ Prod.snd '' tsupport g → phaseExp K (Φ (p, q)) * g (p, q) = 0 := by
      intro q hq
      rw [image_eq_zero_of_notMem_tsupport fun h => hq ⟨(p, q), h, rfl⟩, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, pow_zero, div_one]
    refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun q _ => ?_
    by_cases hz : (p, q) ∈ tsupport g
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseExp_le hK.le (him q hz))).trans (hM _)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
      exact hM0
  | succ N ih =>
    intro g hg hc hn
    have hsub := tsupport_nextAmplitude_subset e Φ g
    obtain ⟨C, hC, h⟩ := ih (contDiff_nextAmplitude hΦ hg hn)
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub) (fun z hz => hn z (hsub hz))
    refine ⟨C, hC, fun p K hK him => ?_⟩
    have h1 := h p K hK fun q hq => him q (hsub hq)
    rw [integral_phaseExp_step μ hΦ hg hc hn p K, norm_neg, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK] at h1
    rw [pow_succ, ← div_div, le_div_iff₀ hK, mul_comm]
    exact h1

end HearingTetrahedra.Wave.WedgeFrontKernel
