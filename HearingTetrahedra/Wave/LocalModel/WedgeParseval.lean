import HearingTetrahedra.Wave.LocalModel.WedgeParsevalCoordinates
import HearingTetrahedra.Wave.LocalModel.WedgeParsevalSlices
import HearingTetrahedra.Wave.LocalModel.HankelRadialParseval
import HearingTetrahedra.Wave.LocalModel.WedgeComparison

/-!
# The Parseval identity for the modes of a wedge and of a cut wedge

The coefficient of a test function against a mode is the axial transform of the radial Hankel
transform of its angular sine coefficient. The three Parseval identities therefore give the
Parseval identity of the mode family.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal ComplexConjugate Distributions
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.LocalModel

private instance : SFinite hankelRadialMeasure := by
  unfold hankelRadialMeasure
  infer_instance

private theorem lintegral_hankelRadial {u : ℝ → ℂ} (hu : Continuous u)
    (hi : IntegrableOn (fun r => ‖u r‖ ^ 2 * r) (Ioi (0 : ℝ))) :
    (∫⁻ r, ‖u r‖ₑ ^ 2 ∂hankelRadialMeasure) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), ‖u r‖ ^ 2 * r) := by
  unfold hankelRadialMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop : Measurable fun r : ℝ =>
      ENNReal.ofReal r) (hu.measurable.enorm.pow_const 2),
    ofReal_integral_eq_lintegral_ofReal hi]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [Pi.mul_apply, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, mul_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (sq_nonneg _) (le_of_lt (show (0 : ℝ) < r from hr))

private theorem coordinate_bounds (r θ z : ℝ) :
    |r| ≤ ‖radialPoint r θ z‖ ∧ |z| ≤ ‖radialPoint r θ z‖ := by
  have h : ‖radialPoint r θ z‖ ^ 2 = r ^ 2 + z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + z ^ 2 = _
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  constructor <;>
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) <;>
    rw [h] <;>
    nlinarith [sq_nonneg r, sq_nonneg z]

private theorem continuous_radialPoint :
    Continuous fun p : ℝ × ℝ × ℝ => radialPoint p.1 p.2.1 p.2.2 := by
  unfold radialPoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The identity of squared norms for a family of separated modes on a wedge, given the
Parseval identity of the axial factor. -/
theorem lintegral_coefficient_wedge (F : GapModes) {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi)
    (A Z : Set ℝ) (hA : MeasurableSet A) (S : Set Point)
    (hS : ∀ ξ, ξ ∈ S ↔ ξ 1 ∈ Z) (hm : F.measure = radialMeasure S) (k : ℝ → ℝ → ℂ)
    (hP : ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u →
      (∫⁻ ζ in Z, ‖∫ z in A, k ζ z * u z‖ₑ ^ 2) = ∫⁻ z in A, ‖u z‖ₑ ^ 2)
    (hzero : ∀ a y, Complex.arg (planePart y) ∉ Ioo 0 β → F.mode a y = 0)
    (hbd : ∀ a R, ∃ B, ∀ y : Point, ‖y‖ ≤ R → ‖F.mode a y‖ ≤ B)
    (hmode : ∀ ρ ζ t j r θ z, 0 < ρ → 0 < r → θ ∈ Ioo 0 β →
      conj (F.mode (radialIndex ρ ζ t j) (radialPoint r θ z)) =
        (normalizedWedgeSine β j θ : ℂ) * (besselJ ((j + 1) * (Real.pi / β)) (ρ * r) : ℂ) *
          A.indicator (k ζ) z)
    (f : Point → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫⁻ a, ‖F.coefficient f a‖ₑ ^ 2 ∂F.measure) =
      ∫⁻ x in wedgeSet β ∩ {x | x 2 ∈ A}, ‖f x‖ₑ ^ 2 := by
  obtain ⟨R, hR0, hR⟩ := hfc.exists_pos_le_norm
  have hfR (x : Point) (hx : R < ‖x‖) : f x = 0 := hR x hx.le
  have hfr (r θ z : ℝ) (h : R < |r| ∨ R < |z|) : f (radialPoint r θ z) = 0 := by
    refine hfR _ ?_
    rcases h with h | h
    · exact h.trans_le (coordinate_bounds r θ z).1
    · exact h.trans_le (coordinate_bounds r θ z).2
  set ν : ℕ → ℝ := fun j => (j + 1) * (Real.pi / β) with hνdef
  have hν (j : ℕ) : 0 < ν j := by
    have := Real.pi_pos
    positivity
  have he (j : ℕ) : Continuous (normalizedWedgeSine β j) := by
    unfold normalizedWedgeSine
    fun_prop
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℝ → ℝ → ℂ, g = fun j r z =>
      ∫ θ in Ioo 0 β, (normalizedWedgeSine β j θ : ℂ) * f (radialPoint r θ z) := ⟨_, rfl⟩
  have hgc (j : ℕ) : Continuous fun p : ℝ × ℝ => g j p.1 p.2 := by
    have h : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) =>
        (normalizedWedgeSine β j θ : ℂ) * f (radialPoint p.1 θ p.2)) := by
      refine (Complex.continuous_ofReal.comp ((he j).comp continuous_snd)).mul (hf.comp ?_)
      exact continuous_radialPoint.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (q.1.1, q.2, q.1.2))
    have h' := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) h 0 β
    refine h'.congr fun p => ?_
    rw [hgdef, intervalIntegral.integral_of_le hβ0.le, integral_Ioc_eq_integral_Ioo]
  have hg0 (j : ℕ) (r z : ℝ) (h : R < |r| ∨ R < |z|) : g j r z = 0 := by
    simp [hgdef, hfr r _ z h]
  have hgr (j : ℕ) (r z : ℝ) (h : R < r) : g j r z = 0 :=
    hg0 j r z (.inl (h.trans_le (le_abs_self r)))
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℝ → ℝ → ℂ,
      H = fun j ρ z => radialHankel (ν j) (fun r => g j r z) ρ := ⟨_, rfl⟩
  have hHc (j : ℕ) : Continuous fun p : ℝ × ℝ => H j p.1 p.2 := by
    have h : Continuous fun p : ℝ × ℝ => ∫ r in Icc 0 R,
        (clampedBesselJ (ν j) (p.1 * r) : ℂ) * (g j r p.2 * (r : ℂ)) := by
      apply continuous_parametric_integral_of_continuous _ isCompact_Icc
      have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => clampedBesselJ (ν j) (q.1.1 * q.2) :=
        (continuous_clampedBesselJ (hν j)).comp (by fun_prop)
      have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => g j q.2 q.1.2 :=
        (hgc j).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2))
      exact (Complex.continuous_ofReal.comp h1).mul
        (h2.mul (Complex.continuous_ofReal.comp continuous_snd))
    refine h.congr fun p => ?_
    simp only [hHdef, radialHankel]
    rw [integral_Icc_eq_integral_Ioc]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun r hr => ?_
    have : R < r := lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩
    simp [hgr j r p.2 this]
  have hH0 (j : ℕ) (ρ z : ℝ) (h : R < |z|) : H j ρ z = 0 := by
    simp [hHdef, radialHankel, hg0 j _ z (.inr h)]
  -- the coefficient in cylindrical coordinates
  have hcoef (ρ ζ t : ℝ) (j : ℕ) (hρ : 0 < ρ) :
      F.coefficient f (radialIndex ρ ζ t j) = ∫ z in A, k ζ z * H j ρ z := by
    set a := radialIndex ρ ζ t j with ha
    set K : Point → ℂ := fun y => conj (F.mode a y) * f y with hK
    have hKi : Integrable K := by
      obtain ⟨B, hB⟩ := hbd a R
      have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
      have hKm : AEStronglyMeasurable K volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (F.measurable_mode.comp measurable_prodMk_left).aestronglyMeasurable).mul
          hf.aestronglyMeasurable
      refine (hfi.norm.const_mul B).mono' hKm (.of_forall fun y => ?_)
      rcases le_or_gt ‖y‖ R with h | h
      · simp only [hK, norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hB y h) (norm_nonneg _)
      · simp [hK, hfR y h]
    have hKc : Integrable (fun q : ℝ × ℂ => K (cylinderEquiv q)) :=
      (measurePreserving_cylinderEquiv.integrable_comp_emb
        cylinderEquiv.measurableEmbedding).2 hKi
    have h1 : F.coefficient f a = ∫ z, ∫ w, K (cylinderEquiv (z, w)) := by
      change (∫ y, K y) = _
      rw [← measurePreserving_cylinderEquiv.integral_comp cylinderEquiv.measurableEmbedding K]
      exact integral_prod _ hKc
    have h2 (z : ℝ) : (∫ w, K (cylinderEquiv (z, w))) =
        A.indicator (fun z => k ζ z * H j ρ z) z := by
      set box : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 β with hbox
      have hboxm : MeasurableSet box := measurableSet_Ioi.prod measurableSet_Ioo
      have hsub : box ⊆ Complex.polarCoord.target := by
        rw [Complex.polarCoord_target]
        intro p hp
        exact ⟨hp.1, (neg_lt_zero.mpr Real.pi_pos).trans hp.2.1, hp.2.2.trans hβ⟩
      rw [← Complex.integral_comp_polarCoord_symm]
      have htm : MeasurableSet Complex.polarCoord.target :=
        Complex.polarCoord.open_target.measurableSet
      have hTT : polarCoord.target = Complex.polarCoord.target :=
        polarCoord_target.trans Complex.polarCoord_target.symm
      rw [hTT, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero htm hsub]
      swap
      · intro p hp
        have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
          have h := Complex.polarCoord.right_inv hp.1
          rw [Complex.polarCoord_apply] at h
          exact congrArg Prod.snd h
        have h0 : 0 < p.1 := by
          have h := hp.1
          rw [Complex.polarCoord_target] at h
          exact h.1
        have hn : p.2 ∉ Ioo 0 β := fun h => hp.2 ⟨h0, h⟩
        have hz : F.mode a (cylinderEquiv (z, Complex.polarCoord.symm p)) = 0 := by
          refine hzero a _ ?_
          rw [planePart_cylinderEquiv, harg]
          exact hn
        simp only [hK, hz, map_zero, zero_mul, smul_zero]
      set h : ℝ × ℝ → ℂ := fun p => (clampedBesselJ (ν j) (ρ * p.1) : ℂ) *
        (((normalizedWedgeSine β j p.2 : ℂ) * f (radialPoint p.1 p.2 z)) * (p.1 : ℂ)) with hh
      have hhc : Continuous h := by
        have h1 : Continuous fun p : ℝ × ℝ => clampedBesselJ (ν j) (ρ * p.1) :=
          (continuous_clampedBesselJ (hν j)).comp (by fun_prop)
        have h2 : Continuous fun p : ℝ × ℝ => f (radialPoint p.1 p.2 z) :=
          hf.comp (continuous_radialPoint.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
            (p.1, p.2, z)))
        exact (Complex.continuous_ofReal.comp h1).mul
          (((Complex.continuous_ofReal.comp ((he j).comp continuous_snd)).mul h2).mul
            (Complex.continuous_ofReal.comp continuous_fst))
      have hhi : IntegrableOn h box (volume : Measure (ℝ × ℝ)) := by
        refine (hhc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 R ×ˢ Icc 0 β))
          ).of_forall_sdiff_eq_zero hboxm fun p hp => ?_
        have : R < p.1 := by
          refine lt_of_not_ge fun hle => hp.2 ⟨⟨le_of_lt hp.1.1, hle⟩, ?_⟩
          exact Ioo_subset_Icc_self hp.1.2
        simp [hh, hfr p.1 p.2 z (.inl (this.trans_le (le_abs_self _)))]
      have h3 : (∫ p in box, p.1 • K (cylinderEquiv (z, Complex.polarCoord.symm p))) =
          ∫ p in box, A.indicator (k ζ) z * h p := by
        refine setIntegral_congr_fun hboxm fun p hp => ?_
        have h0 : 0 < p.1 := hp.1
        simp only [hK, hh]
        rw [cylinderEquiv_polar, ha, hmode ρ ζ t j p.1 p.2 z hρ h0 hp.2,
          clampedBesselJ_of_nonneg (mul_pos hρ h0).le, Complex.real_smul]
        ring
      rw [h3, integral_const_mul, hbox, Measure.volume_eq_prod,
        setIntegral_prod h (by rwa [← Measure.volume_eq_prod])]
      have h4 : (∫ r in Ioi (0 : ℝ), ∫ θ in Ioo 0 β, h (r, θ)) = H j ρ z := by
        simp only [hHdef, radialHankel]
        refine integral_congr_ae (.of_forall fun r => ?_)
        simp only [hh, hgdef]
        rw [integral_const_mul, integral_mul_const]
      rw [h4]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [h1]
    simp only [h2]
    exact integral_indicator hA
  -- the spectral side
  have hcm : Measurable fun a => ‖F.coefficient f a‖ₑ ^ 2 := by
    have h : StronglyMeasurable fun p : ModeIndex × Point => conj (F.mode p.1 p.2) * f p.2 :=
      ((Complex.continuous_conj.measurable.comp F.measurable_mode).mul
        (hf.measurable.comp measurable_snd)).stronglyMeasurable
    exact (h.integral_prod_right' (ν := volume)).measurable.enorm.pow_const 2
  have ht (ρ ζ t : ℝ) (j : ℕ) (hρ : 0 < ρ) : ‖F.coefficient f (radialIndex ρ ζ t j)‖ₑ ^ 2 =
      ‖F.coefficient f (radialIndex ρ ζ 0 j)‖ₑ ^ 2 := by
    rw [hcoef ρ ζ t j hρ, hcoef ρ ζ 0 j hρ]
  rw [hm, lintegral_radialMeasure hS hcm ht]
  obtain ⟨axial, haxial⟩ : ∃ axial : ℕ → ℝ → ℝ → ℝ≥0∞,
      axial = fun j ρ ζ => ‖∫ z in A, k ζ z * H j ρ z‖ₑ ^ 2 := ⟨_, rfl⟩
  have hZj (j : ℕ) (ρ : ℝ) : (∫⁻ ζ, axial j ρ ζ ∂volume.restrict Z) =
      ∫⁻ z, ‖H j ρ z‖ₑ ^ 2 ∂volume.restrict A := by
    simp only [haxial]
    refine hP (fun z => H j ρ z)
      ((hHc j).comp (by fun_prop : Continuous fun z : ℝ => (ρ, z))) ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun z hz => hH0 j ρ z ?_
    exact lt_of_not_ge fun h => hz (abs_le.1 h)
  have hsl := wedge_parseval_from_slices (μr := hankelRadialMeasure) (μz := volume.restrict A)
    (μa := volume.restrict (Ioo 0 β)) (μl := hankelRadialMeasure) (μs := volume.restrict Z)
    (fun z r θ => ‖f (radialPoint r θ z)‖ₑ ^ 2) (fun j z r => ‖g j r z‖ₑ ^ 2)
    (fun j ρ z => ‖H j ρ z‖ₑ ^ 2) axial
    (fun j => (((hgc j).comp continuous_swap).measurable.enorm.pow_const 2))
    (fun j => ((hHc j).measurable.enorm.pow_const 2))
    (fun z r => by
      have hc : Continuous fun θ => f (radialPoint r θ z) :=
        hf.comp (continuous_radialPoint.comp (by fun_prop : Continuous fun θ : ℝ => (r, θ, z)))
      simp only [hgdef]
      exact tsum_enorm_sq_wedgeSine hβ0 hc)
    (fun j z => by
      have hgz : Continuous fun r => g j r z :=
        (hgc j).comp (by fun_prop : Continuous fun r : ℝ => (r, z))
      have hp := hankel_radial_parseval (hν j) (f := fun r => g j r z) hgz.continuousOn
        ⟨R, fun r hr => hgr j r z hr⟩
      have heq (ρ : ℝ) (hρ : ρ ∈ Ioi (0 : ℝ)) :
          (∫ r in Ioi (0 : ℝ), (besselJ (ν j) (ρ * r) : ℂ) * g j r z * (r : ℂ)) = H j ρ z := by
        simp only [hHdef, radialHankel]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [clampedBesselJ_of_nonneg (mul_pos hρ hr).le, mul_assoc]
      have heq2 (ρ : ℝ) (hρ : ρ ∈ Ioi (0 : ℝ)) :
          ‖∫ r in Ioi (0 : ℝ), (besselJ (ν j) (ρ * r) : ℂ) * g j r z * (r : ℂ)‖ ^ 2 * ρ =
            ‖H j ρ z‖ ^ 2 * ρ := by
        rw [heq ρ hρ]
      have hgi : IntegrableOn (fun r => ‖g j r z‖ ^ 2 * r) (Ioi (0 : ℝ)) := by
        refine ((hgz.norm.pow 2).mul continuous_id).integrableOn_Icc
          (a := 0) (b := R) |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
        have : R < r := lt_of_not_ge fun h => hr.2 ⟨le_of_lt hr.1, h⟩
        simp [hgr j r z this]
      have hHz : Continuous fun ρ => H j ρ z :=
        (hHc j).comp (by fun_prop : Continuous fun ρ : ℝ => (ρ, z))
      rw [lintegral_hankelRadial hHz (hp.1.congr_fun heq2 measurableSet_Ioi),
        lintegral_hankelRadial hgz hgi,
        ← setIntegral_congr_fun measurableSet_Ioi heq2, hp.2])
    hZj
  have hdm : Measurable fun r : ℝ => ENNReal.ofReal r := by fun_prop
  have hleft (j : ℕ) : (∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal ρ * ∫⁻ ζ in Z, ‖F.coefficient f (radialIndex ρ ζ 0 j)‖ₑ ^ 2) =
      ∫⁻ ρ, ∫⁻ ζ, axial j ρ ζ ∂volume.restrict Z ∂hankelRadialMeasure := by
    have hmeas : Measurable fun ρ => ∫⁻ ζ, axial j ρ ζ ∂volume.restrict Z := by
      simp only [hZj]
      exact ((hHc j).measurable.enorm.pow_const 2).lintegral_prod_right'
    unfold hankelRadialMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hmeas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    rw [Pi.mul_apply]
    congr 1
    refine lintegral_congr fun ζ => ?_
    rw [hcoef ρ ζ 0 j hρ, haxial]
  rw [tsum_congr hleft, hsl, lintegral_wedge_cylinder β A (hf.measurable.enorm.pow_const 2)]
  refine lintegral_congr fun z => ?_
  have hin : Measurable fun p : ℝ × ℝ => ‖f (radialPoint p.1 p.2 z)‖ₑ ^ 2 :=
    (hf.comp (continuous_radialPoint.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2, z)))).measurable.enorm.pow_const 2
  rw [lintegral_hankelSector hβ, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hpolar (p : ℝ × ℝ) :
      cylinderEquiv (z, Complex.polarCoord.symm p) = radialPoint p.1 p.2 z :=
    cylinderEquiv_polar p.1 p.2 z
  simp only [hpolar]
  rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ‖f (radialPoint p.1 p.2 z)‖ₑ ^ 2)
    ((hdm.comp measurable_fst).mul hin).aemeasurable]
  unfold hankelRadialMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hdm
    (g := fun r => ∫⁻ θ in Ioo 0 β, ‖f (radialPoint r θ z)‖ₑ ^ 2) hin.lintegral_prod_right']
  refine lintegral_congr fun r => ?_
  rw [Pi.mul_apply]
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

private theorem parseval_of_lintegral (F : GapModes) {U : Opens Point}
    (h : ∀ f : Point → ℂ, Continuous f → HasCompactSupport f →
      (∫⁻ a, ‖F.coefficient f a‖ₑ ^ 2 ∂F.measure) = ∫⁻ x in (U : Set Point), ‖f x‖ₑ ^ 2) :
    ParsevalOn F U := by
  intro f
  have hf : Continuous f := f.contDiff.continuous
  have hfc : HasCompactSupport f := f.hasCompactSupport
  have hsq (w : ℂ) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hi : IntegrableOn (fun x => ‖f x‖ ^ 2) (U : Set Point) :=
    ((hf.memLp_of_hasCompactSupport (p := 2) (μ := volume) hfc).integrable_norm_pow
      two_ne_zero).integrableOn
  have hR : (∫⁻ x in (U : Set Point), ‖f x‖ₑ ^ 2) =
      ENNReal.ofReal (∫ x in (U : Set Point), ‖f x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
    simp only [hsq]
  have hcm : Measurable fun a => F.coefficient f a := by
    have hm : StronglyMeasurable fun p : ModeIndex × Point => conj (F.mode p.1 p.2) * f p.2 :=
      ((Complex.continuous_conj.measurable.comp F.measurable_mode).mul
        (hf.measurable.comp measurable_snd)).stronglyMeasurable
    exact (hm.integral_prod_right' (ν := volume)).measurable
  have hL : (∫⁻ a, ENNReal.ofReal (‖F.coefficient f a‖ ^ 2) ∂F.measure) =
      ENNReal.ofReal (∫ x in (U : Set Point), ‖f x‖ ^ 2) := by
    simp only [← hsq]
    rw [h f hf hfc, hR]
  have hmeas : AEStronglyMeasurable (fun a => ‖F.coefficient f a‖ ^ 2) F.measure :=
    (hcm.norm.pow_const 2).aestronglyMeasurable
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _), hL]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hmeas, hL,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem wedgeFactor_bound (β : ℝ) (hβ : 0 < β) (a : ModeIndex) (R : ℝ) :
    ∃ B, ∀ y : Point, ‖y‖ ≤ R → |wedgeFactor β a y| ≤ B := by
  have hν : (0 : ℝ) < (a.2 + 1) * (Real.pi / β) := by
    have := Real.pi_pos
    positivity
  have hc : Continuous fun y : Point =>
      clampedBesselJ ((a.2 + 1) * (Real.pi / β)) (|a.1 0| * ‖planePart y‖) := by
    refine (continuous_clampedBesselJ hν).comp (continuous_const.mul ?_)
    unfold planePart
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨Real.sqrt (2 / β) * max C 0, fun y hy => ?_⟩
  have h := hC y (by simpa using hy)
  rw [clampedBesselJ_of_nonneg (by positivity), Real.norm_eq_abs] at h
  unfold wedgeFactor
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2 / β) * max C 0 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (Real.sqrt_nonneg _))
        (Real.abs_sin_le_one _) (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))
    _ = _ := mul_one _

/-- The Bessel modes of a wedge of opening below `π` satisfy the Parseval identity on
test functions. -/
theorem parsevalOn_wedge {β : ℝ} (hβ : (WaveModel.wedge β).Valid) :
    ParsevalOn (standardModes (.wedge β)) (modelOpens hβ) := by
  have hβ0 : 0 < β := hβ.1
  have hmodeq (a : ModeIndex) (y : Point) :
      (standardModes (.wedge β)).mode a y = wedgeMode β a y := by
    change wedgeMode (max β 0) a y = _
    rw [max_eq_left hβ0.le]
  refine parseval_of_lintegral _ fun f hf hfc => ?_
  have hU : (modelOpens hβ : Set Point) = wedgeSet β ∩ {x | x 2 ∈ (univ : Set ℝ)} := by
    change wedgeSet β = _
    simp
  rw [hU]
  refine lintegral_coefficient_wedge _ hβ0 hβ.2 univ univ MeasurableSet.univ
    univ (fun _ => by simp) rfl
    (fun ζ z => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (-(Complex.I * ((ζ * z : ℝ) : ℂ))))
    (fun u hu huc => ?_) (fun a y hy => ?_) (fun a R => ?_)
    (fun ρ ζ t j r θ z hρ hr hθ => ?_) f hf hfc
  · simp only [Measure.restrict_univ, mul_assoc, integral_const_mul]
    exact lintegral_enorm_sq_axialFourier (hu.integrable_of_hasCompactSupport huc)
      (hu.memLp_of_hasCompactSupport huc)
  · rw [hmodeq, wedgeMode, indicator_of_notMem (show y ∉ wedgeSet β from hy)]
  · obtain ⟨B, hB⟩ := wedgeFactor_bound β hβ0 a R
    refine ⟨‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ * B, fun y hy => ?_⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
    rw [hmodeq, wedgeMode]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB y hy) (norm_nonneg _)
  · rw [hmodeq, wedgeMode_radialPoint hr hθ hβ.2 hρ, indicator_univ]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      neg_mul]

/-- The modes of a wedge of opening below `π` cut by the plane orthogonal to its edge
satisfy the Parseval identity on test functions. -/
theorem parsevalOn_edgeProduct {β : ℝ} (hβ : (WaveModel.edgeProduct β).Valid) :
    ParsevalOn (standardModes (.edgeProduct β)) (modelOpens hβ) := by
  have hβ0 : 0 < β := hβ.1
  have hmodeq (a : ModeIndex) (y : Point) :
      (standardModes (.edgeProduct β)).mode a y = edgeProductMode β a y := by
    change edgeProductMode (max β 0) a y = _
    rw [max_eq_left hβ0.le]
  refine parseval_of_lintegral _ fun f hf hfc => ?_
  have hU : (modelOpens hβ : Set Point) = wedgeSet β ∩ {x | x 2 ∈ Ioi (0 : ℝ)} := rfl
  rw [hU]
  refine lintegral_coefficient_wedge _ hβ0 hβ.2 (Ioi 0) (Ioi 0) measurableSet_Ioi
    {ξ | 0 < ξ 1} (fun _ => Iff.rfl) rfl
    (fun ζ z => ((Real.sqrt (2 / Real.pi) * Real.sin (ζ * z) : ℝ) : ℂ))
    (fun u hu huc => lintegral_enorm_sq_sineTransform hu huc)
    (fun a y hy => ?_) (fun a R => ?_) (fun ρ ζ t j r θ z hρ hr hθ => ?_) f hf hfc
  · rw [hmodeq, edgeProductMode,
      indicator_of_notMem (show y ∉ edgeProductSet β from fun h => hy h.1)]
  · obtain ⟨B, hB⟩ := wedgeFactor_bound β hβ0 a R
    refine ⟨Real.sqrt (2 / Real.pi) * B, fun y hy => ?_⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
    rw [hmodeq, edgeProductMode]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (2 / Real.pi) * B * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB y hy) (Real.sqrt_nonneg _))
          (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB0)
      _ = _ := mul_one _
  · rw [hmodeq]
    by_cases hz : 0 < z
    · rw [edgeProductMode_radialPoint hr hθ hβ.2 hz hρ,
        indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
      simp only [map_mul, Complex.conj_ofReal]
    · have hn : radialPoint r θ z ∉ edgeProductSet β := fun h => hz h.2
      rw [edgeProductMode, indicator_of_notMem hn, map_zero,
        indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz), mul_zero]

end HearingTetrahedra.Wave.LocalModel
