import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.ImageBounds

/-!
# The cap gap at the apex

The modes of a wedge cut by the plane orthogonal to its edge are the odd part of the wedge
modes in the axial variable. For weights supported above the cut, the tested half-wave of the
product model is therefore the wedge half-wave of the weight minus that of the reflected
weight. So the front of the cap gap is minus the wedge front at the reflected end point,
when the direct wedge front is silent in the time window.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The reflection which changes the sign of one coordinate. -/
def flipCoord (i : Fin 3) : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The coordinates of a reflected point. -/
theorem flipCoord_apply (i j : Fin 3) (x : Point) :
    flipCoord i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [flipCoord, h]

/-- The reflection is its own inverse. -/
theorem flipCoord_flipCoord (i : Fin 3) (x : Point) : flipCoord i (flipCoord i x) = x := by
  ext j
  by_cases h : j = i <;> simp [flipCoord_apply, h]

/-- The coefficient of a joint weight on a pair of modes. -/
def pairCoeff (f g : Point → ℂ) (W : Point × Point → ℂ) : ℂ :=
  ∫ z : Point × Point, f z.1 * conj (g z.2) * W z

/-- The integrand of a coefficient is integrable when the weight is continuous with compact
support. -/
theorem integrable_pairCoeff {F : GapModes} (hF : F.Regular) (a b : ModeIndex)
    {W : Point × Point → ℂ} (hW : Continuous W) (hc : HasCompactSupport W) :
    Integrable (fun z : Point × Point => F.mode a z.1 * conj (F.mode b z.2) * W z) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Point × Point)
  let B : Set Point := Metric.closedBall 0 R
  have hfin : IsFiniteMeasure ((volume : Measure Point).restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have h1 : Integrable (F.mode a) (volume.restrict B) := (hF.memLp a R).integrable one_le_two
  have h2 : Integrable (fun y => conj (F.mode b y)) (volume.restrict B) :=
    ((hF.memLp b R).star).integrable one_le_two
  have h3 := h1.mul_prod h2
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hW
  have h4 : IntegrableOn
      (fun z : Point × Point => F.mode a z.1 * conj (F.mode b z.2) * W z) (B ×ˢ B) :=
    Integrable.mul_bdd h3 hW.aestronglyMeasurable (ae_of_all _ hM)
  refine h4.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  have h5 : W z = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    have h6 := hR h
    have h7 : max (dist z.1 0) (dist z.2 0) ≤ R := h6
    exact ⟨(le_max_left _ _).trans h7, (le_max_right _ _).trans h7⟩
  rw [h5, mul_zero]

/-- A coefficient is bounded by the sum of the masses of its mode on a ball. -/
theorem norm_pairCoeff_le {F : GapModes} (hF : F.Regular) (a : ModeIndex) {R M : ℝ}
    {W : Point × Point → ℂ} (hM : ∀ z, ‖W z‖ ≤ M)
    (hs : support W ⊆ Metric.closedBall (0 : Point) R ×ˢ Metric.closedBall (0 : Point) R) :
    ‖pairCoeff (F.mode a) (F.mode a) W‖ ≤
      M * volume.real (Metric.closedBall (0 : Point) R) * F.mass R a := by
  let B : Set Point := Metric.closedBall 0 R
  have hfin : IsFiniteMeasure ((volume : Measure Point).restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : Integrable (F.mode a) (volume.restrict B) := (hF.memLp a R).integrable one_le_two
  have h2 := h1.norm.mul_prod h1.norm
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h2
  have h3 : pairCoeff (F.mode a) (F.mode a) W =
      ∫ z in B ×ˢ B, F.mode a z.1 * conj (F.mode a z.2) * W z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have h4 : W z = 0 := by
      by_contra h
      exact hz (hs h)
    rw [h4, mul_zero]
  have h5 : ‖pairCoeff (F.mode a) (F.mode a) W‖ ≤
      M * (∫ x in B, ‖F.mode a x‖) ^ 2 := by
    rw [h3]
    refine (norm_integral_le_of_norm_le (g := fun z => M * (‖F.mode a z.1‖ * ‖F.mode a z.2‖))
      (Integrable.const_mul h2 M) (ae_of_all _ fun z => ?_)).trans_eq ?_
    · rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM z) (by positivity)
    · rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (fun x => ‖F.mode a x‖) fun x => ‖F.mode a x‖, sq]
  have h6 : (∫ x in B, ‖F.mode a x‖) ^ 2 ≤ volume.real B * F.mass R a := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict B) (f := F.mode a)
      (g := fun _ : Point => (1 : ℂ)) Real.HolderConjugate.two_two
      (by simpa using hF.memLp a R) (memLp_const 1)
    simp only [norm_one, mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow, one_pow,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h
    have h7 : 0 ≤ ∫ x in B, ‖F.mode a x‖ := integral_nonneg fun x => norm_nonneg _
    have h8 : 0 ≤ F.mass R a := integral_nonneg fun x => by positivity
    have h9 := pow_le_pow_left₀ h7 h 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => by positivity),
      Real.sq_sqrt measureReal_nonneg] at h9
    exact h9.trans_eq (mul_comm _ _)
  exact h5.trans ((mul_le_mul_of_nonneg_left h6 hM0).trans_eq (mul_assoc _ _ _).symm)

/-- The tested coefficients are integrable over the spectrum. -/
theorem integrable_tested {F : GapModes} (hF : F.Regular) {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) (l : ℝ) {W : Point × Point → ℂ} (hW : Continuous W)
    (hc : HasCompactSupport W) :
    Integrable (fun a => timeTest κ l (F.frequency a) * pairCoeff (F.mode a) (F.mode a) W)
      F.measure := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Point × Point)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hW
  obtain ⟨A, hA, hb⟩ := exists_timeTest_bound hκ hκc
  have hs : support W ⊆ Metric.closedBall (0 : Point) R ×ˢ Metric.closedBall (0 : Point) R := by
    rw [closedBall_prod_same]
    exact (subset_tsupport W).trans hR
  have hmeas : StronglyMeasurable fun a => pairCoeff (F.mode a) (F.mode a) W := by
    refine StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : ModeIndex × (Point × Point) =>
        F.mode p.1 p.2.1 * conj (F.mode p.1 p.2.2) * W p.2) ?_
    have h1 : Measurable fun p : ModeIndex × (Point × Point) => F.mode p.1 p.2.1 :=
      F.measurable_mode.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun p : ModeIndex × (Point × Point) => F.mode p.1 p.2.2 :=
      F.measurable_mode.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact ((h1.mul (Complex.continuous_conj.measurable.comp h2)).mul
      (hW.measurable.comp measurable_snd)).stronglyMeasurable
  have htm : Measurable fun a => timeTest κ l (F.frequency a) := by
    have h1 : Continuous fun p : ℝ × ℝ => κ p.2 * wave 1 ((l - p.1) * p.2) := by
      have := hκ.continuous
      unfold wave
      fun_prop
    have h2 : Measurable fun q => timeTest κ l q :=
      (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    exact h2.comp F.measurable_frequency
  refine ((hF.trace R).const_mul (A * (2 * (1 + l ^ 2)) ^ 3 *
    (M * volume.real (Metric.closedBall (0 : Point) R)))).mono'
    (htm.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) (ae_of_all _ fun a => ?_)
  set q := F.frequency a
  have h1 : ((1 + (l - q) ^ 2) ^ 3)⁻¹ ≤ (2 * (1 + l ^ 2)) ^ 3 * ((1 + q ^ 2) ^ 3)⁻¹ := by
    have h2 : 1 + q ^ 2 ≤ 2 * (1 + l ^ 2) * (1 + (l - q) ^ 2) := by
      nlinarith [sq_nonneg (2 * l - q), mul_nonneg (sq_nonneg l) (sq_nonneg (l - q))]
    have h3 := pow_le_pow_left₀ (by positivity) h2 3
    rw [mul_pow] at h3
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h3.trans_eq (mul_comm _ _)
  have hm : 0 ≤ F.mass R a := integral_nonneg fun x => by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [norm_mul]
  refine (mul_le_mul ((hb l q).trans (mul_le_mul_of_nonneg_left h1 hA))
    (norm_pairCoeff_le hF a hM hs) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- A reflection of the spectrum preserves the radial measure. -/
theorem measurePreserving_flipSpectrum :
    MeasurePreserving (Prod.map (flipCoord 1) (id : ℕ → ℕ)) (radialMeasure univ)
      (radialMeasure univ) := by
  unfold radialMeasure
  refine MeasurePreserving.prod ?_ (MeasurePreserving.id _)
  set P : Set Point := univ ∩ {ξ | 0 < ξ 0 ∧ ξ 2 ∈ Icc (0 : ℝ) 1} with hP
  have hPm : MeasurableSet P := by
    rw [hP, univ_inter]
    exact (measurableSet_lt measurable_const
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable).inter
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable measurableSet_Icc)
  have hpre : flipCoord 1 ⁻¹' P = P := by
    ext ξ
    simp [hP, flipCoord_apply]
  have h1 : MeasurePreserving (flipCoord 1) (volume.restrict P) (volume.restrict P) := by
    have h := (flipCoord 1).measurePreserving.restrict_preimage hPm
    rwa [hpre] at h
  refine ⟨h1.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply h1.measurable hs, withDensity_apply _ (h1.measurable hs),
    withDensity_apply _ hs]
  have h2 := h1.setLIntegral_comp_preimage hs
    (f := fun ξ : Point => ENNReal.ofReal (ξ 0))
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.ennreal_ofReal
  simpa [flipCoord_apply] using h2

/-- An integral over the whole spectrum is the integral over positive axial frequencies of the
function plus its reflection. -/
theorem integral_radial_fold {f : ModeIndex → ℂ} (hf : Integrable f (radialMeasure univ)) :
    ∫ a, f a ∂radialMeasure univ =
      ∫ a, (f a + f (flipCoord 1 a.1, a.2)) ∂radialMeasure {ξ | 0 < ξ 1} := by
  let σ : ModeIndex → ModeIndex := Prod.map (flipCoord 1) id
  let s : Set ModeIndex := {a | 0 < a.1 1}
  have hcoord : Measurable fun a : ModeIndex => a.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable.comp measurable_fst
  have hs : MeasurableSet s := measurableSet_lt measurable_const hcoord
  have hrestrict : radialMeasure {ξ | 0 < ξ 1} = (radialMeasure univ).restrict s := by
    have h1 : s = {ξ : Point | 0 < ξ 1} ×ˢ (univ : Set ℕ) := by
      ext a
      simp [s]
    have h2 : MeasurableSet {ξ : Point | 0 < ξ 1} :=
      measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
    unfold radialMeasure
    rw [h1, ← Measure.prod_restrict, Measure.restrict_univ, restrict_withDensity h2,
      Measure.restrict_restrict h2, univ_inter]
  have hσ := measurePreserving_flipSpectrum
  have hemb : MeasurableEmbedding σ := by
    have h : σ = MeasurableEquiv.prodCongr (flipCoord 1).toHomeomorph.toMeasurableEquiv
        (MeasurableEquiv.refl ℕ) := rfl
    rw [h]
    exact MeasurableEquiv.measurableEmbedding _
  have hnull : radialMeasure univ {a | a.1 1 = 0} = 0 := by
    have h0 : volume {ξ : Point | ξ 1 = 0} = 0 := by
      have h := Measure.addHaar_submodule (volume : Measure Point)
        (LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1 : Point →L[ℝ] ℝ).toLinearMap)
        (fun h => by
          have h1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ LinearMap.ker
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1 : Point →L[ℝ] ℝ).toLinearMap := by
            rw [h]
            trivial
          simp at h1)
      exact h
    have h1 : {a : ModeIndex | a.1 1 = 0} = {ξ : Point | ξ 1 = 0} ×ˢ (univ : Set ℕ) := by
      ext a
      simp
    unfold radialMeasure
    rw [h1, Measure.prod_prod]
    have h2 : ((volume.restrict (univ ∩ {ξ : Point | 0 < ξ 0 ∧ ξ 2 ∈ Icc (0 : ℝ) 1})).withDensity
        fun ξ => ENNReal.ofReal (ξ 0)) {ξ | ξ 1 = 0} = 0 :=
      withDensity_absolutelyContinuous _ _ (Measure.restrict_le_self.absolutelyContinuous h0)
    rw [h2, zero_mul]
  have hfσ : Integrable (fun a => f (σ a)) (radialMeasure univ) :=
    hσ.integrable_comp_of_integrable hf
  have hc : ∫ a in sᶜ, f a ∂radialMeasure univ = ∫ a in s, f (σ a) ∂radialMeasure univ := by
    have h1 : (sᶜ : Set ModeIndex) =ᵐ[radialMeasure univ] σ ⁻¹' s := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun a ha => ?_) hnull
        have h2 : a.1 1 ≤ 0 := not_lt.mp ha.1
        have h3 : ¬0 < -(a.1 1) := by simpa [σ, s, flipCoord_apply] using ha.2
        exact le_antisymm h2 (by linarith)
      · have h2 : σ ⁻¹' s \ sᶜ = ∅ := by
          refine eq_empty_of_forall_notMem fun a ha => ha.2 fun h => ?_
          have h3 : 0 < -(a.1 1) := by simpa [σ, s, flipCoord_apply] using ha.1
          have h4 : 0 < a.1 1 := h
          linarith
        rw [h2, measure_empty]
    have h3 (a : ModeIndex) : σ (σ a) = a := Prod.ext (flipCoord_flipCoord 1 a.1) rfl
    have h2 : ∫ a in σ ⁻¹' s, f a ∂radialMeasure univ =
        ∫ a in s, f (σ a) ∂radialMeasure univ := by
      rw [← hσ.setIntegral_preimage_emb hemb (fun a => f (σ a)) s]
      exact integral_congr_ae (ae_of_all _ fun a => congrArg f (h3 a).symm)
    rw [setIntegral_congr_set h1]
    exact h2
  rw [hrestrict, ← integral_add_compl hs hf, hc]
  exact (integral_add hf.integrableOn hfσ.integrableOn).symm

/-- The wedge modes at a reflected point are the modes with the reflected axial frequency. -/
theorem wedgeMode_flip (β : ℝ) (a : ModeIndex) (x : Point) :
    wedgeMode β a (flipCoord 2 x) = wedgeMode β (flipCoord 1 a.1, a.2) x := by
  have h1 : planePart (flipCoord 2 x) = planePart x := by
    simp [planePart, flipCoord_apply]
  have h2 : flipCoord 2 x ∈ wedgeSet β ↔ x ∈ wedgeSet β := by
    simp only [wedgeSet, mem_ofPred_eq, h1]
  have h3 : wedgeFactor β (flipCoord 1 a.1, a.2) x = wedgeFactor β a (flipCoord 2 x) := by
    simp [wedgeFactor, h1, flipCoord_apply]
  have h4 : wedgeFactor β (flipCoord 1 a.1, a.2) x = wedgeFactor β a x := by
    simp [wedgeFactor, flipCoord_apply]
  by_cases hx : x ∈ wedgeSet β
  · rw [wedgeMode, wedgeMode, indicator_of_mem (h2.mpr hx), indicator_of_mem hx, ← h3, h4]
    simp [flipCoord_apply]
  · rw [wedgeMode, wedgeMode, indicator_of_notMem (mt h2.mp hx), indicator_of_notMem hx]

/-- Above the cut, a product mode is the difference of the two wedge modes, up to the factor
of the normalization. -/
theorem wedgeMode_sub_wedgeMode (β : ℝ) (a : ModeIndex) {x : Point} (hx : 0 < x 2) :
    wedgeMode β a x - wedgeMode β (flipCoord 1 a.1, a.2) x =
      Complex.I * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ((2 / Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * edgeProductMode β a x := by
  have h4 : wedgeFactor β (flipCoord 1 a.1, a.2) x = wedgeFactor β a x := by
    simp [wedgeFactor, flipCoord_apply]
  have h5 : x ∈ edgeProductSet β ↔ x ∈ wedgeSet β := ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hc : (Real.sqrt (2 / Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (div_pos two_pos Real.pi_pos))
  by_cases h : x ∈ wedgeSet β
  · rw [wedgeMode, wedgeMode, edgeProductMode, indicator_of_mem h, indicator_of_mem h,
      indicator_of_mem (h5.mpr h), h4]
    have h6 : (flipCoord 1 a.1) 1 = -(a.1 1) := by simp [flipCoord_apply]
    have h7 : Complex.exp (Complex.I * ((a.1 1 * x 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-(a.1 1) * x 2 : ℝ) : ℂ)) =
          2 * Complex.I * ((Real.sin (a.1 1 * x 2) : ℝ) : ℂ) := by
      rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
        neg_mul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [h6, ← mul_sub, h7]
    push_cast
    field_simp
  · rw [wedgeMode, wedgeMode, edgeProductMode, indicator_of_notMem h, indicator_of_notMem h,
      indicator_of_notMem (mt h5.mp h), sub_zero, mul_zero]

/-- The coefficient of the product model is the sum over both signs of the axial frequency of
the wedge coefficient of the weight minus the reflected weight. -/
theorem pairCoeff_edgeProduct {β : ℝ} (hβ : ((WaveModel.wedge β).modes
      (AffineIsometryEquiv.refl ℝ Point)).Regular) (a : ModeIndex)
    {W : Point × Point → ℂ} (hW : Continuous W) (hc : HasCompactSupport W)
    (hup : ∀ z, W z ≠ 0 → 0 < z.1 2 ∧ 0 < z.2 2) :
    pairCoeff (edgeProductMode (max β 0) a) (edgeProductMode (max β 0) a) W =
      (pairCoeff (wedgeMode (max β 0) a) (wedgeMode (max β 0) a) W -
        pairCoeff (wedgeMode (max β 0) a) (wedgeMode (max β 0) a)
          (fun z => W (z.1, flipCoord 2 z.2))) +
      (pairCoeff (wedgeMode (max β 0) (flipCoord 1 a.1, a.2))
          (wedgeMode (max β 0) (flipCoord 1 a.1, a.2)) W -
        pairCoeff (wedgeMode (max β 0) (flipCoord 1 a.1, a.2))
          (wedgeMode (max β 0) (flipCoord 1 a.1, a.2))
          (fun z => W (z.1, flipCoord 2 z.2))) := by
  set b : ModeIndex := (flipCoord 1 a.1, a.2) with hb
  set w := wedgeMode (max β 0) with hw
  have hint (p q : ModeIndex) : Integrable fun z : Point × Point =>
      w p z.1 * conj (w q z.2) * W z := integrable_pairCoeff hβ p q hW hc
  have hbb : (flipCoord 1 b.1, b.2) = a := Prod.ext (flipCoord_flipCoord 1 a.1) rfl
  have hflip (p q : ModeIndex) (hq : (flipCoord 1 p.1, p.2) = q) :
      pairCoeff (w p) (w p) (fun z => W (z.1, flipCoord 2 z.2)) = pairCoeff (w p) (w q) W := by
    let E : Point × Point → Point × Point := Prod.map id (flipCoord 2)
    have hmp : MeasurePreserving E ((volume : Measure Point).prod volume)
        ((volume : Measure Point).prod volume) :=
      (MeasurePreserving.id _).prod (flipCoord 2).measurePreserving
    have hemb : MeasurableEmbedding E :=
      ((Homeomorph.refl Point).prodCongr (flipCoord 2).toHomeomorph).measurableEmbedding
    have h := hmp.integral_comp hemb fun z : Point × Point =>
      w p z.1 * conj (w p (flipCoord 2 z.2)) * W z
    rw [← Measure.volume_eq_prod] at h
    simp only [E, Prod.map_fst, Prod.map_snd, id_eq, flipCoord_flipCoord] at h
    refine h.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [hw, wedgeMode_flip, hq]
  rw [hflip a b rfl, hflip b a hbb]
  unfold pairCoeff
  rw [← integral_sub (hint a a) (hint a b), ← integral_sub (hint b b) (hint b a),
    ← integral_add]
  rotate_left
  · exact (hint a a).sub (hint a b)
  · exact (hint b b).sub (hint b a)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : W z = 0
  · simp only [hz, mul_zero, sub_zero, add_zero]
  obtain ⟨h1, h2⟩ := hup z hz
  have e1 := wedgeMode_sub_wedgeMode (max β 0) a h1
  have e2 := congrArg conj (wedgeMode_sub_wedgeMode (max β 0) a h2)
  have hk : Complex.I * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ((2 / Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
      conj (Complex.I * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ((2 / Real.sqrt (2 / Real.pi) : ℝ) : ℂ)) = 1 := by
    have hπ := Real.pi_pos
    have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * (2 / Real.sqrt (2 / Real.pi)) = 1 := by
      have h4 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi) = 2 := by
        rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 by
          field_simp, Real.sqrt_sq two_pos.le]
      have h5 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h6 : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [inv_mul_eq_div, div_div, mul_comm (Real.sqrt (2 / Real.pi)), h4, div_self two_ne_zero]
    have h7 : Complex.I * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ((2 / Real.sqrt (2 / Real.pi) : ℝ) : ℂ) = Complex.I := by
      rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, h3, Complex.ofReal_one, mul_one]
    rw [h7, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  rw [map_sub, map_mul] at e2
  rw [← hb, ← hw] at e1 e2
  linear_combination (-(edgeProductMode (max β 0) a z.1 *
    conj (edgeProductMode (max β 0) a z.2) * W z)) * hk -
    (Complex.I * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ((2 / Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * edgeProductMode (max β 0) a z.1 * W z) * e2 -
    (conj (w a z.2) - conj (w b z.2)) * W z * e1

/-- The direct wedge front between the two sides of the cap is silent in the time window of the
law `κ`: its wave arrives before the reflected one. -/
def CapDirectSilent (β : ℝ) (κ : ℝ → ℂ) (y₀ z₀ : Point) (δ : ℝ) : Prop :=
  HasFront ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) κ (fun _ _ => 0) y₀ z₀ δ

/-- The front of the cap gap is minus the wedge front at the reflected end point. -/
theorem hasFront_edgeProduct {β δ : ℝ} {κ : ℝ → ℂ} {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point}
    (hreg : ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).Regular)
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hy : δ ≤ y₀ 2) (hz : δ ≤ z₀ 2)
    (direct : CapDirectSilent β κ y₀ z₀ δ)
    (reflected : HasFront ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) κ K
      y₀ (flipCoord 2 z₀) δ) :
    HasFront ((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)) κ
      (fun l z => -K l (z.1, flipCoord 2 z.2)) y₀ z₀ δ := by
  intro N
  obtain ⟨C₁, l₁, hC₁, h1⟩ := direct N
  obtain ⟨C₂, l₂, hC₂, h2⟩ := reflected N
  refine ⟨C₁ + C₂, max (max l₁ l₂) 0, add_nonneg hC₁ hC₂, fun l hl W hW hs => ?_⟩
  have hl1 : l₁ ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl2 : l₂ ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hl0 : 0 ≤ l := (le_max_right _ _).trans hl
  have hc : HasCompactSupport W :=
    ((isCompact_closedBall y₀ δ).prod (isCompact_closedBall z₀ δ)).of_isClosed_subset
      (isClosed_tsupport W) (hs.trans (prod_mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall))
  have habove (w w₀ : Point) (h : δ ≤ w₀ 2) (hw : w ∈ Metric.ball w₀ δ) : 0 < w 2 := by
    have h3 : |w 2 - w₀ 2| ≤ dist w w₀ := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (w - w₀) 2
    have h4 := (abs_le.mp (h3.trans (Metric.mem_ball.mp hw).le)).1
    have h5 := h3.trans_lt (Metric.mem_ball.mp hw)
    have h6 := (abs_lt.mp h5).1
    linarith
  have hup : ∀ z, W z ≠ 0 → 0 < z.1 2 ∧ 0 < z.2 2 := fun z hzW => by
    obtain ⟨h3, h4⟩ := hs (subset_tsupport W hzW)
    exact ⟨habove _ _ hy h3, habove _ _ hz h4⟩
  let E : Point × Point → Point × Point := Prod.map id (flipCoord 2)
  have hmp : MeasurePreserving E ((volume : Measure Point).prod volume)
      ((volume : Measure Point).prod volume) :=
    (MeasurePreserving.id _).prod (flipCoord 2).measurePreserving
  have hemb : MeasurableEmbedding E :=
    ((Homeomorph.refl Point).prodCongr (flipCoord 2).toHomeomorph).measurableEmbedding
  have hint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Point × Point → V) :
      ∫ z : Point × Point, G (z.1, flipCoord 2 z.2) = ∫ z, G z := by
    rw [Measure.volume_eq_prod]
    exact hmp.integral_comp hemb G
  set Wr : Point × Point → ℂ := fun z => W (z.1, flipCoord 2 z.2) with hWr
  have hEc : Continuous E := continuous_fst.prodMk ((flipCoord 2).continuous.comp continuous_snd)
  have hWrs : ContDiff ℝ ∞ Wr :=
    hW.comp (contDiff_fst.prodMk ((flipCoord 2).toContinuousLinearEquiv.contDiff.comp
      contDiff_snd))
  have hWrt : tsupport Wr ⊆ Metric.ball y₀ δ ×ˢ Metric.ball (flipCoord 2 z₀) δ := by
    refine (closure_minimal (t := E ⁻¹' tsupport W) (fun z hzW => subset_tsupport W hzW)
      ((isClosed_tsupport W).preimage hEc)).trans fun z hzW => ?_
    obtain ⟨h3, h4⟩ := hs hzW
    refine ⟨h3, ?_⟩
    have h5 := (flipCoord 2).dist_map (flipCoord 2 z.2) z₀
    rw [flipCoord_flipCoord] at h5
    rw [Metric.mem_ball, h5]
    exact h4
  have hWrc : HasCompactSupport Wr :=
    ((isCompact_closedBall y₀ δ).prod (isCompact_closedBall (flipCoord 2 z₀) δ)).of_isClosed_subset
      (isClosed_tsupport Wr) (hWrt.trans (prod_mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall))
  have e1 := h1 l hl1 W hW hs
  have e2 := h2 l hl2 Wr hWrs hWrt
  have hnorm : ∫ z, ‖Wr z‖ = ∫ z, ‖W z‖ := hint fun z => ‖W z‖
  have hker : ∫ z, K l z * Wr z = ∫ z, K l (z.1, flipCoord 2 z.2) * W z := by
    rw [← hint fun z => K l (z.1, flipCoord 2 z.2) * W z]
    simp only [flipCoord_flipCoord, hWr, Prod.mk.eta]
  simp only [zero_mul, integral_zero, sub_zero] at e1
  rw [hnorm, hker] at e2
  set F := (WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point) with hF
  set f : ModeIndex → ℂ := fun a => timeTest κ l (F.frequency a) *
    (pairCoeff (F.mode a) (F.mode a) W - pairCoeff (F.mode a) (F.mode a) Wr) with hf
  have i1 := integrable_tested hreg hκ hκc l hW.continuous hc
  have i2 := integrable_tested hreg hκ hκc l hWrs.continuous hWrc
  have hfi : Integrable f F.measure := by
    refine (i1.sub i2).congr (ae_of_all _ fun a => ?_)
    simp only [Pi.sub_apply, hf, mul_sub]
  have hfold : ∫ a, timeTest κ l (((WaveModel.edgeProduct β).modes
        (AffineIsometryEquiv.refl ℝ Point)).frequency a) *
      pairCoeff (((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a)
        (((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a) W
        ∂((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).measure =
      ∫ a, f a ∂F.measure := by
    have h3 := integral_radial_fold (f := f) hfi
    refine Eq.trans ?_ h3.symm
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    have h4 : axialFrequency (flipCoord 1 a.1, a.2) = axialFrequency a := by
      simp [axialFrequency, flipCoord_apply]
    have h5 := pairCoeff_edgeProduct hreg a hW.continuous hc hup
    change timeTest κ l (axialFrequency a) *
        pairCoeff (edgeProductMode (max β 0) a) (edgeProductMode (max β 0) a) W =
      timeTest κ l (axialFrequency a) *
          (pairCoeff (wedgeMode (max β 0) a) (wedgeMode (max β 0) a) W -
            pairCoeff (wedgeMode (max β 0) a) (wedgeMode (max β 0) a) Wr) +
        timeTest κ l (axialFrequency (flipCoord 1 a.1, a.2)) *
          (pairCoeff (wedgeMode (max β 0) (flipCoord 1 a.1, a.2))
              (wedgeMode (max β 0) (flipCoord 1 a.1, a.2)) W -
            pairCoeff (wedgeMode (max β 0) (flipCoord 1 a.1, a.2))
              (wedgeMode (max β 0) (flipCoord 1 a.1, a.2)) Wr)
    rw [h4, h5, mul_add]
  have hsplit : ∫ a, f a ∂F.measure =
      (∫ a, timeTest κ l (F.frequency a) * pairCoeff (F.mode a) (F.mode a) W ∂F.measure) -
        ∫ a, timeTest κ l (F.frequency a) * pairCoeff (F.mode a) (F.mode a) Wr ∂F.measure := by
    rw [← integral_sub i1 i2]
    simp only [hf, mul_sub]
  change ‖(∫ a, timeTest κ l (((WaveModel.edgeProduct β).modes
        (AffineIsometryEquiv.refl ℝ Point)).frequency a) *
      pairCoeff (((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a)
        (((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a) W
        ∂((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point)).measure) -
      ∫ z, -K l (z.1, flipCoord 2 z.2) * W z‖ ≤ (C₁ + C₂) / l ^ N * ∫ z, ‖W z‖
  rw [hfold, hsplit]
  simp only [neg_mul, integral_neg]
  unfold pairCoeff
  rw [sub_neg_eq_add, sub_add]
  refine (norm_sub_le _ _).trans ?_
  rw [add_div, add_mul]
  exact add_le_add e1 e2

end HearingTetrahedra.Wave.RowEvaluation
