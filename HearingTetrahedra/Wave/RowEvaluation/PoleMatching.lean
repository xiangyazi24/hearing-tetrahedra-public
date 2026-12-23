import HearingTetrahedra.Wave.RowEvaluation.PoleFamilyMatching
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matching of a superposition with a simple pole

The density of the superposition has a simple pole on the hyperplane `⟪w, e⟫ = 0` of the
transverse frequencies, and the aperture is even in the direction `e`. The difference of the
values at `w` and at its reflection is the integral of the derivative along the segment between
them. So the pole disappears, and the matching for smooth amplitudes applies on every point of
the segment. The value contains the derivative of the plane waves and of the numerator across
the hyperplane.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W Q P : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The point whose component along the unit vector `e` is multiplied by `θ`. -/
def stretch (e : W) (θ : ℝ) (w : W) : W := w + ((θ - 1) * ⟪w, e⟫) • e

/-- The factor one gives the point itself. -/
theorem stretch_one (e w : W) : stretch e 1 w = w := by simp [stretch]

/-- The origin is fixed. -/
theorem stretch_zero (e : W) (θ : ℝ) : stretch e θ 0 = 0 := by simp [stretch]

/-- The factor minus one gives the reflection, which is an isometry. -/
theorem norm_stretch_neg_one {e : W} (he : ‖e‖ = 1) (w : W) : ‖stretch e (-1) w‖ = ‖w‖ := by
  have h1 : ‖stretch e (-1) w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [stretch, norm_add_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- The norm of the stretched point for factors of modulus at most two. -/
theorem norm_stretch_le {e : W} (he : ‖e‖ = 1) {θ : ℝ} (hθ : |θ| ≤ 2) (w : W) :
    ‖stretch e θ w‖ ≤ 4 * ‖w‖ := by
  have h1 : |⟪w, e⟫| ≤ ‖w‖ := by simpa [he] using abs_real_inner_le_norm w e
  have h2 : |θ - 1| ≤ 3 := by
    obtain ⟨h3, h4⟩ := abs_le.mp hθ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg ⟪w, e⟫, abs_nonneg (θ - 1), norm_nonneg w]

/-- The derivative of a map along a line on which it is affine. -/
theorem fderiv_apply_of_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E → F} {z : E} (hS : DifferentiableAt ℝ S z)
    {h : E} {h' : F} (hl : ∀ t : ℝ, S (z + t • h) = S z + t • h') : fderiv ℝ S z h = h' := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have h2 : HasFDerivAt S (fderiv ℝ S z) (z + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]
    exact hS.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => S z + t • h') h' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h').const_add (S z)
  have h5 : S ∘ (fun t : ℝ => z + t • h) = fun t => S z + t • h' := funext hl
  rw [h5] at h3
  exact h3.unique h4

/-- The derivative along `e` in the first variable. -/
def crossDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (e : W) (f : W × U → F) (z : W × U) : F :=
  fderiv ℝ f z (e, 0)

/-- The derivative along `e` is smooth. -/
theorem contDiff_crossDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (e : W) {f : W × U → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (crossDeriv e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivative does not enlarge the support. -/
theorem tsupport_crossDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (e : W) (f : W × U → F) :
    tsupport (crossDeriv e f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  by_contra h
  exact hz (by rw [crossDeriv, fderiv_of_notMem_tsupport ℝ h]; rfl)

/-- The derivative of a plane wave times its amplitude, without the plane wave. -/
def crossAmplitude {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (e : W) (Φ : W × U → ℝ)
    (G : W × U → ℂ) (k : ℝ) (z : W × U) : ℂ :=
  Complex.I * k * (((crossDeriv e Φ z : ℝ) : ℂ) * G z) + crossDeriv e G z

/-- The difference quotient across the hyperplane of the pole is the mean of the derivatives. -/
theorem pole_quotient {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {e : W}
    {Φ : W × U → ℝ} {G : W × U → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) (k : ℝ) (u : U)
    {w : W} (hw : ⟪w, e⟫ ≠ 0) :
    (wave k (Φ (w, u)) * G (w, u) - wave k (Φ (stretch e (-1) w, u)) * G (stretch e (-1) w, u)) /
      (2 * (⟪w, e⟫ : ℂ)) = 1 / 2 * ∫ θ in (-1 : ℝ)..1, wave k (Φ (stretch e θ w, u)) *
        crossAmplitude e Φ G k (stretch e θ w, u) := by
  let L : ℝ → ℂ := fun θ => wave k (Φ (stretch e θ w, u)) *
    crossAmplitude e Φ G k (stretch e θ w, u)
  have hs : Continuous fun θ : ℝ => (stretch e θ w, u) := by
    unfold stretch
    fun_prop
  have hL : Continuous L := by
    refine ((contDiff_wave k).continuous.comp (hΦ.continuous.comp hs)).mul ?_
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp
      ((contDiff_crossDeriv e hΦ).continuous.comp hs)).mul (hG.continuous.comp hs))).add
        ((contDiff_crossDeriv e hG).continuous.comp hs)
  have hd (θ : ℝ) : HasDerivAt (fun θ => wave k (Φ (stretch e θ w, u)) * G (stretch e θ w, u))
      ((⟪w, e⟫ : ℂ) * L θ) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => (stretch e θ w, u)) (⟪w, e⟫ • (e, (0 : U))) θ := by
      have h2 : HasDerivAt (fun θ : ℝ => stretch e θ w) (⟪w, e⟫ • e) θ := by
        have h3 := (((hasDerivAt_id θ).sub_const 1).mul_const ⟪w, e⟫).smul_const e
        simpa [stretch] using h3.const_add w
      simpa using h2.prodMk (hasDerivAt_const θ u)
    have h2 := (hΦ.differentiable (by simp) (stretch e θ w, u)).hasFDerivAt.comp_hasDerivAt θ h1
    have h3 := (hG.differentiable (by simp) (stretch e θ w, u)).hasFDerivAt.comp_hasDerivAt θ h1
    have h4 := (hasDerivAt_wave k (Φ (stretch e θ w, u))).scomp θ h2
    refine (h4.mul h3).congr_deriv ?_
    simp only [map_smul, L, crossAmplitude, crossDeriv, smul_eq_mul, Complex.real_smul, comp_apply,
      Complex.ofReal_mul]
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((continuous_const.mul hL).intervalIntegrable (-1) 1)
  rw [intervalIntegral.integral_const_mul, stretch_one] at h1
  have h2 : (⟪w, e⟫ : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [← h1]
  change _ = 1 / 2 * ∫ θ in (-1 : ℝ)..1, L θ
  field_simp

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- The transform of the aperture times the difference quotient of the plane waves across the
hyperplane of the pole. -/
def poleFamilyTerm (e : W) (a : W → ℂ) (Φ : W × (Q × P) → ℝ) (G : W × (Q × P) → ℂ) (k : ℝ) (p : P)
    (z : Q × W) : ℂ :=
  apertureTransform a k z.2 * ((wave k (Φ (z.2, (z.1, p))) * G (z.2, (z.1, p)) -
    wave k (Φ (stretch e (-1) z.2, (z.1, p))) * G (stretch e (-1) z.2, (z.1, p))) /
      (2 * (⟪z.2, e⟫ : ℂ)))

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- The hyperplane of the pole is a null set. -/
theorem ae_inner_ne_zero (μ : Measure Q) [SFinite μ] {e : W} (he : ‖e‖ = 1) :
    ∀ᵐ z ∂(μ.prod (volume : Measure W)), ⟪z.2, e⟫ ≠ 0 := by
  have h1 : ∀ᵐ w : W, ⟪w, e⟫ ≠ 0 := by
    let S : Submodule ℝ W := LinearMap.ker (innerSL ℝ e).toLinearMap
    have hS : S ≠ ⊤ := by
      intro h
      have h2 : e ∈ S := h ▸ Submodule.mem_top
      have h3 : ⟪e, e⟫ = 0 := h2
      rw [real_inner_self_eq_norm_sq, he] at h3
      norm_num at h3
    refine measure_mono_null (fun w hw => ?_) (Measure.addHaar_submodule volume S hS)
    have h2 : ⟪w, e⟫ = 0 := not_not.mp hw
    change ⟪e, w⟫ = 0
    rw [real_inner_comm, h2]
  exact Measure.quasiMeasurePreserving_snd.ae h1

variable [FiniteDimensional ℝ P] {Φ : W × (Q × P) → ℝ} {G : W × (Q × P) → ℂ} {a : W → ℂ}

/-- The point on the segment between a frequency and its reflection. -/
private def segmentMap (e : W) (z : W × (Q × (ℝ × P))) : W × (Q × P) :=
  (stretch e z.2.2.1 z.1, (z.2.1, z.2.2.2))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] [FiniteDimensional ℝ P] in
private theorem contDiff_segmentMap (e : W) :
    ContDiff ℝ ∞ (segmentMap e : W × (Q × (ℝ × P)) → W × (Q × P)) := by
  have h1 : ContDiff ℝ ∞ fun z : W × (Q × (ℝ × P)) => ⟪z.1, e⟫ :=
    contDiff_fst.inner ℝ contDiff_const
  exact (contDiff_fst.add ((ContDiff.mul (by fun_prop) h1).smul contDiff_const)).prodMk
    (by fun_prop)

/-- The matching along the segments, for one of the two amplitudes. -/
private theorem exists_segment_matching (μ : Measure Q) [μ.IsAddHaarMeasure]
    (hΦ : ContDiff ℝ ∞ Φ) {g : W × (Q × P) → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {R : ℝ} (hR : 0 < R)
    (hone : ∀ y, ‖y‖ < R → a y = 1) {e : W} (he : ‖e‖ = 1) (v : Q)
    (hcrit : ∀ x, (0, x) ∈ tsupport g → fderiv ℝ Φ (0, x) (0, (v, 0)) = 0 →
      4 * ‖(fderiv ℝ Φ (0, x)).comp (ContinuousLinearMap.inl ℝ W (Q × P))‖ < R)
    (β : ContDiffBump (0 : W)) (β' : ContDiffBump (0 : ℝ)) (hβ' : β'.rOut ≤ 2) :
    ContDiff ℝ ∞ (fun z => Φ (segmentMap e z)) ∧
    ContDiff ℝ ∞ (fun z => ((β z.1 * β' z.2.2.1 : ℝ) : ℂ) * g (segmentMap e z)) ∧
    HasCompactSupport (fun z => ((β z.1 * β' z.2.2.1 : ℝ) : ℂ) * g (segmentMap e z)) ∧
    ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℝ × P) (k : ℝ), 1 ≤ k →
      ‖(∫ z, familyTerm a (fun z => Φ (segmentMap e z))
        (fun z => ((β z.1 * β' z.2.2.1 : ℝ) : ℂ) * g (segmentMap e z)) k p z ∂(μ.prod volume)) -
        ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W * ∫ q, wave k (Φ (0, (q, p.2))) *
          ((β' p.1 : ℂ) * g (0, (q, p.2))) ∂μ‖ ≤ D / k ^ N := by
  let S : W × (Q × (ℝ × P)) → W × (Q × P) := segmentMap e
  have hS : ContDiff ℝ ∞ S := contDiff_segmentMap e
  let B : W × (Q × (ℝ × P)) → ℂ := fun z => ((β z.1 * β' z.2.2.1 : ℝ) : ℂ) * g (S z)
  have hB : ContDiff ℝ ∞ B := (Complex.ofRealCLM.contDiff.comp
    ((β.contDiff.comp contDiff_fst).mul (β'.contDiff.comp (by fun_prop)))).mul (hg.comp hS)
  have hBs : tsupport B ⊆ {z | S z ∈ tsupport g ∧ |z.2.2.1| ≤ 2} := by
    refine closure_minimal (fun z hz => ⟨subset_tsupport g fun h => hz (by simp [B, h]), ?_⟩)
      (((isClosed_tsupport g).preimage hS.continuous).inter
        (isClosed_le (f := fun z : W × (Q × (ℝ × P)) => |z.2.2.1|) (by fun_prop) continuous_const))
    have h1 : β' z.2.2.1 ≠ 0 := fun h => hz (by simp [B, h])
    have h2 := mem_ball_zero_iff.mp (β'.support_eq ▸ mem_support.mpr h1)
    exact h2.le.trans hβ'
  have hBc : HasCompactSupport B := by
    refine HasCompactSupport.intro (((isCompact_closedBall (0 : W) β.rOut).prod
      ((isCompact_closedBall (0 : ℝ) β'.rOut).prod hgc.isCompact)).image
        (by fun_prop : Continuous fun x : W × (ℝ × (W × (Q × P))) =>
          (x.1, (x.2.2.2.1, (x.2.1, x.2.2.2.2))))) fun z hz => ?_
    by_contra h
    refine hz ⟨(z.1, (z.2.2.1, S z)), ⟨?_, ?_, ?_⟩, rfl⟩
    · have h1 : β z.1 ≠ 0 := fun h1 => h (by simp [B, h1])
      exact Metric.ball_subset_closedBall (β.support_eq ▸ mem_support.mpr h1)
    · have h1 : β' z.2.2.1 ≠ 0 := fun h1 => h (by simp [B, h1])
      exact Metric.ball_subset_closedBall (β'.support_eq ▸ mem_support.mpr h1)
    · exact subset_tsupport g fun h1 => h (by simp [B, h1])
  have hS0 (x : Q × (ℝ × P)) : S (0, x) = (0, (x.1, x.2.2)) := by
    simp only [S, segmentMap, stretch_zero]
  refine ⟨hΦ.comp hS, hB, hBc, fun N => ?_⟩
  have hfd (z : W × (Q × (ℝ × P))) : fderiv ℝ (fun z => Φ (S z)) z =
      (fderiv ℝ Φ (S z)).comp (fderiv ℝ S z) :=
    ((hΦ.differentiable (by simp) (S z)).hasFDerivAt.comp z
      (hS.differentiable (by simp) z).hasFDerivAt).fderiv
  obtain ⟨D, hD, h⟩ := exists_family_matching μ (P := ℝ × P) (hΦ.comp hS) hB hBc ha hac hR hone v
    (fun x hx h0 => by
      obtain ⟨h1, h2⟩ := hBs hx
      have h3 : fderiv ℝ S (0, x) (0, (v, 0)) = (0, (v, 0)) := by
        refine fderiv_apply_of_affine (hS.differentiable (by simp) _) fun t => ?_
        simp [S, segmentMap, stretch]
      have h4 (w : W) : fderiv ℝ S (0, x) (w, 0) = (stretch e x.2.1 w, 0) := by
        refine fderiv_apply_of_affine (hS.differentiable (by simp) _) fun t => ?_
        simp only [S, segmentMap, stretch, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
          zero_add, inner_zero_left, mul_zero, zero_smul, real_inner_smul_left, smul_add, smul_smul]
        congr 3
        ring
      have h5 : fderiv ℝ Φ (S (0, x)) (0, (v, 0)) = 0 := by
        have h6 : fderiv ℝ (fun z => Φ (S z)) (0, x) (0, (v, 0)) = 0 := h0
        rwa [hfd, ContinuousLinearMap.comp_apply, h3] at h6
      rw [hS0] at h1 h5
      refine lt_of_le_of_lt ?_ (hcrit _ h1 h5)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      change ‖fderiv ℝ (fun z => Φ (S z)) (0, x) (w, 0)‖ ≤ _
      rw [hfd, ContinuousLinearMap.comp_apply, h4, hS0]
      refine (((fderiv ℝ Φ (0, (x.1, x.2.2))).comp
        (ContinuousLinearMap.inl ℝ W (Q × P))).le_opNorm (stretch e x.2.1 w)).trans ?_
      calc _ ≤ ‖(fderiv ℝ Φ (0, (x.1, x.2.2))).comp (ContinuousLinearMap.inl ℝ W (Q × P))‖ *
              (4 * ‖w‖) := by
            gcongr
            exact norm_stretch_le he h2 w
        _ = _ := by ring) N
  refine ⟨D, hD, fun p k hk => ?_⟩
  have h1 := h p k hk
  have h2 : β (0 : W) = 1 := β.one_of_mem_closedBall (by simp [β.rIn_pos.le])
  have h3 : ∫ q, wave k (Φ (S (0, (q, p)))) * B (0, (q, p)) ∂μ =
      ∫ q, wave k (Φ (0, (q, p.2))) * ((β' p.1 : ℂ) * g (0, (q, p.2))) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [B, hS0, h2, one_mul]
  exact h3 ▸ h1

/-- **Matching with a simple pole.** The aperture is one on the ball of radius `R`. At `w = 0` the
stationary positions of the points of the support where the phase is critical in the direction `v`
lie in the ball of radius `R / 4`. The value contains the derivative across the hyperplane of the
pole. -/
theorem exists_pole_matching (μ : Measure Q) [μ.IsAddHaarMeasure] (hΦ : ContDiff ℝ ∞ Φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) {R : ℝ} (hR : 0 < R) (hone : ∀ y, ‖y‖ < R → a y = 1) {e : W}
    (he : ‖e‖ = 1) (v : Q)
    (hcrit : ∀ x, (0, x) ∈ tsupport G → fderiv ℝ Φ (0, x) (0, (v, 0)) = 0 →
      4 * ‖(fderiv ℝ Φ (0, x)).comp (ContinuousLinearMap.inl ℝ W (Q × P))‖ < R) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : P) (k : ℝ), 1 ≤ k →
      Integrable (poleFamilyTerm e a Φ G k p) (μ.prod volume) ∧
      ‖(∫ z, poleFamilyTerm e a Φ G k p z ∂(μ.prod volume)) -
        ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W *
          ∫ q, wave k (Φ (0, (q, p))) * crossAmplitude e Φ G k (0, (q, p)) ∂μ‖ ≤ D / k ^ N := by
  obtain ⟨ρ, hρ⟩ := (hGc.isCompact.image continuous_fst).isBounded.exists_norm_le
  let β : ContDiffBump (0 : W) := ⟨|ρ| + 1, |ρ| + 2, by positivity, by linarith⟩
  let β' : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g₁ : W × (Q × P) → ℂ := fun z => ((crossDeriv e Φ z : ℝ) : ℂ) * G z
  let g₂ : W × (Q × P) → ℂ := crossDeriv e G
  have hg₁ : ContDiff ℝ ∞ g₁ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_crossDeriv e hΦ)).mul hG
  have hg₂ : ContDiff ℝ ∞ g₂ := contDiff_crossDeriv e hG
  have hs₁ : tsupport g₁ ⊆ tsupport G := tsupport_mul_subset_right
  have hs₂ : tsupport g₂ ⊆ tsupport G := tsupport_crossDeriv e G
  have hc₁ : HasCompactSupport g₁ := hGc.mul_left
  have hc₂ : HasCompactSupport g₂ := hGc.of_isClosed_subset (isClosed_tsupport _) hs₂
  obtain ⟨hΦ', hB₁, hBc₁, m₁⟩ := exists_segment_matching μ hΦ hg₁ hc₁ ha hac hR hone he v
    (fun x hx => hcrit x (hs₁ hx)) β β' le_rfl
  obtain ⟨-, hB₂, hBc₂, m₂⟩ := exists_segment_matching μ hΦ hg₂ hc₂ ha hac hR hone he v
    (fun x hx => hcrit x (hs₂ hx)) β β' le_rfl
  obtain ⟨D₁, hD₁, b₁⟩ := m₁ (N + 1)
  obtain ⟨D₂, hD₂, b₂⟩ := m₂ N
  refine ⟨D₁ + D₂, by positivity, fun p k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let Φ' : W × (Q × (ℝ × P)) → ℝ := fun z => Φ (segmentMap e z)
  let B₁ : W × (Q × (ℝ × P)) → ℂ := fun z =>
    ((β z.1 * β' z.2.2.1 : ℝ) : ℂ) * g₁ (segmentMap e z)
  let B₂ : W × (Q × (ℝ × P)) → ℂ := fun z =>
    ((β z.1 * β' z.2.2.1 : ℝ) : ℂ) * g₂ (segmentMap e z)
  let F : ℝ × (Q × W) → ℂ := fun x => Complex.I * k * familyTerm a Φ' B₁ k (x.1, p) x.2 +
    familyTerm a Φ' B₂ k (x.1, p) x.2
  -- the terms are jointly continuous with compact support
  have hjoint {B : W × (Q × (ℝ × P)) → ℂ} (hB : Continuous B) (hBc : HasCompactSupport B) :
      Continuous (fun x : ℝ × (Q × W) => familyTerm a Φ' B k (x.1, p) x.2) ∧
        HasCompactSupport (fun x : ℝ × (Q × W) => familyTerm a Φ' B k (x.1, p) x.2) := by
    have h1 : Continuous fun x : ℝ × (Q × W) => (x.2.2, (x.2.1, (x.1, p))) := by fun_prop
    refine ⟨((continuous_apertureTransform ha.continuous hac k).comp (by fun_prop)).mul
      ((hw.comp (hΦ'.continuous.comp h1)).mul (hB.comp h1)), ?_⟩
    refine HasCompactSupport.intro (hBc.isCompact.image
      (by fun_prop : Continuous fun z : W × (Q × (ℝ × P)) => (z.2.2.1, (z.2.1, z.1))))
        fun x hx => ?_
    have h2 : (x.2.2, (x.2.1, (x.1, p))) ∉ tsupport B := fun h2 => hx ⟨_, h2, rfl⟩
    simp [familyTerm, image_eq_zero_of_notMem_tsupport h2]
  obtain ⟨c₁, d₁⟩ := hjoint hB₁.continuous hBc₁
  obtain ⟨c₂, d₂⟩ := hjoint hB₂.continuous hBc₂
  have hFc : Continuous F := (continuous_const.mul c₁).add c₂
  have hFs : HasCompactSupport F := (d₁.mul_left (f := fun _ => Complex.I * (k : ℂ))).add d₂
  have hFi : Integrable F ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (μ.prod volume)) :=
    hFc.integrable_of_hasCompactSupport hFs
  -- the terms with the pole are means over the segments
  have hpt : ∀ᵐ z ∂(μ.prod (volume : Measure W)), poleFamilyTerm e a Φ G k p z =
      1 / 2 * ∫ θ in Ioc (-1 : ℝ) 1, F (θ, z) := by
    filter_upwards [ae_inner_ne_zero μ he] with z hz
    let L : ℝ → ℂ := fun θ => wave k (Φ (stretch e θ z.2, (z.1, p))) *
      crossAmplitude e Φ G k (stretch e θ z.2, (z.1, p))
    have h1 : ∫ θ in Ioc (-1 : ℝ) 1, F (θ, z) =
        apertureTransform a k z.2 * β z.2 * ∫ θ in Ioc (-1 : ℝ) 1, L θ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      have h2 : β' θ = 1 := β'.one_of_mem_closedBall
        (mem_closedBall_zero_iff.mpr (abs_le.mpr ⟨hθ.1.le, hθ.2⟩))
      simp only [F, familyTerm, Φ', B₁, B₂, segmentMap, L, crossAmplitude, g₁, g₂, h2, mul_one]
      ring
    have h2 := pole_quotient hΦ hG k (z.1, p) hz
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h2
    rw [h1, poleFamilyTerm]
    by_cases h3 : ‖z.2‖ ≤ |ρ| + 1
    · have h4 : β z.2 = 1 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h3)
      rw [h2, h4]
      push_cast
      ring
    · have h4 (w : W) (hw' : |ρ| + 1 < ‖w‖) : G (w, (z.1, p)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h5 => ?_
        have h6 := hρ w ⟨_, h5, rfl⟩
        linarith [le_abs_self ρ]
      have h5 := h4 z.2 (not_le.mp h3)
      have h6 := h4 (stretch e (-1) z.2) (by rw [norm_stretch_neg_one he]; exact not_le.mp h3)
      rw [h5, h6] at h2 ⊢
      simp only [mul_zero, sub_self, zero_div] at h2 ⊢
      have h7 : ∫ θ in Ioc (-1 : ℝ) 1, L θ = 0 := by
        have h8 := h2.symm
        exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
      rw [h7]
      ring
  let T : ℝ → ℂ := fun θ => ∫ z, F (θ, z) ∂(μ.prod volume)
  have hT : ∫ z, poleFamilyTerm e a Φ G k p z ∂(μ.prod volume) =
      1 / 2 * ∫ θ in Ioc (-1 : ℝ) 1, T θ := by
    rw [integral_congr_ae hpt, integral_const_mul]
    exact congrArg _ (integral_integral_swap (f := fun θ z => F (θ, z)) hFi).symm
  let c := ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ W
  let X : ℂ := ∫ q, wave k (Φ (0, (q, p))) * crossAmplitude e Φ G k (0, (q, p)) ∂μ
  let X₁ : ℂ := ∫ q, wave k (Φ (0, (q, p))) * g₁ (0, (q, p)) ∂μ
  let X₂ : ℂ := ∫ q, wave k (Φ (0, (q, p))) * g₂ (0, (q, p)) ∂μ
  have hslice {g : W × (Q × P) → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      Integrable (fun q => wave k (Φ (0, (q, p))) * g (0, (q, p))) μ := by
    have h1 : Continuous fun q : Q => ((0 : W), (q, p)) := by fun_prop
    refine ((hw.comp (hΦ.continuous.comp h1)).mul
      (hg.continuous.comp h1)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hgc.isCompact.image
      (by fun_prop : Continuous fun x : W × (Q × P) => x.2.1)) fun q hq => ?_
    have h2 : ((0 : W), (q, p)) ∉ tsupport g := fun h2 => hq ⟨_, h2, rfl⟩
    simp [image_eq_zero_of_notMem_tsupport h2]
  have hX : X = Complex.I * k * X₁ + X₂ := by
    simp only [X, X₁, X₂]
    rw [← integral_const_mul, ← integral_add ((hslice hg₁ hc₁).const_mul _) (hslice hg₂ hc₂)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [crossAmplitude, g₁, g₂]
    ring
  have hTb (θ : ℝ) (hθ : θ ∈ Ioc (-1 : ℝ) 1) : ‖T θ - c * X‖ ≤ (D₁ + D₂) / k ^ N := by
    have h2 : β' θ = 1 := β'.one_of_mem_closedBall
      (mem_closedBall_zero_iff.mpr (abs_le.mpr ⟨hθ.1.le, hθ.2⟩))
    have h3 := b₁ (θ, p) k hk
    have h4 := b₂ (θ, p) k hk
    simp only [h2, Complex.ofReal_one, one_mul] at h3 h4
    have hi {B : W × (Q × (ℝ × P)) → ℂ} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
        Integrable (familyTerm a Φ' B k (θ, p)) (μ.prod volume) := by
      obtain ⟨h5, h6⟩ := familyTerm_facts hΦ'.continuous hB.continuous hBc ha.continuous hac k
        (θ, p)
      exact h5.integrable_of_hasCompactSupport h6
    have h5 : T θ = Complex.I * k * (∫ z, familyTerm a Φ' B₁ k (θ, p) z ∂(μ.prod volume)) +
        ∫ z, familyTerm a Φ' B₂ k (θ, p) z ∂(μ.prod volume) := by
      simp only [T, F]
      rw [integral_add ((hi hB₁ hBc₁).const_mul _) (hi hB₂ hBc₂), integral_const_mul]
    have h6 : T θ - c * X = Complex.I * k *
        ((∫ z, familyTerm a Φ' B₁ k (θ, p) z ∂(μ.prod volume)) - c * X₁) +
          ((∫ z, familyTerm a Φ' B₂ k (θ, p) z ∂(μ.prod volume)) - c * X₂) := by
      rw [h5, hX]
      ring
    rw [h6, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ h4)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    refine (mul_le_mul_of_nonneg_left h3 hk0.le).trans_eq ?_
    rw [pow_succ]
    field_simp
  have hTi : Integrable T (volume.restrict (Ioc (-1 : ℝ) 1)) := hFi.integral_prod_left
  have hconst : c * X = 1 / 2 * ∫ _ in Ioc (-1 : ℝ) 1, c * X := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
      Complex.real_smul]
    push_cast
    ring
  refine ⟨(hFi.integral_prod_right.const_mul (1 / 2)).congr (hpt.mono fun z hz => hz.symm), ?_⟩
  change ‖_ - c * X‖ ≤ _
  rw [hT, hconst, ← mul_sub, ← integral_sub hTi (integrable_const _), norm_mul]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (-1 : ℝ) 1)
    (by simp) hTb
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)] at h1
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith

end HearingTetrahedra.Wave.RowEvaluation
