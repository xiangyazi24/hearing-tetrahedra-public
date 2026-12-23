import HearingTetrahedra.Wave.RowEvaluation.BandPieceAverage
import HearingTetrahedra.Wave.RowEvaluation.BandPiecePlane
import HearingTetrahedra.Wave.RowEvaluation.BandPieceStep

/-!
# The chain of a glide with a separated weight

For one mark the trace is computed in the frame of the band. The marks of a longer chain are removed
one after the other.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ} {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
  {L : ℝ}

/-- The coordinate normal to the plane of the band. -/
def normalCoord (E : OrthonormalBasis (Fin 3) ℝ Point) (p x : Point) : ℝ := ⟪x - p, E 2⟫

/-- The point with given coordinates in the frame of the band. -/
def bandPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (q : (ℝ × ℝ) × ℝ) : Point :=
  p + (bandShift E q.1 + q.2 • E 2)

/-- The point is determined by its coordinates. -/
theorem bandPoint_coord (E : OrthonormalBasis (Fin 3) ℝ Point) (p x : Point) :
    bandPoint E p (bandCoord E p x, normalCoord E p x) = x := by
  have h := E.sum_repr' (x - p)
  rw [Fin.sum_univ_three] at h
  simp only [bandPoint, bandShift, bandCoord, normalCoord]
  rw [real_inner_comm (E 0), real_inner_comm (E 1), real_inner_comm (E 2), h]
  abel

/-- The coordinates of a point in the frame. -/
theorem coord_bandPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (q : (ℝ × ℝ) × ℝ) :
    bandCoord E p (bandPoint E p q) = q.1 ∧ normalCoord E p (bandPoint E p q) = q.2 := by
  have h : bandPoint E p q - p = q.1.1 • E 0 + q.1.2 • E 1 + q.2 • E 2 := by
    simp only [bandPoint, bandShift]
    abel
  constructor
  · refine Prod.ext ?_ ?_
    · simp only [bandCoord, h, inner_add_left, real_inner_smul_left, frame_inner]
      simp
    · simp only [bandCoord, h, inner_add_left, real_inner_smul_left, frame_inner]
      simp
  · simp only [normalCoord, h, inner_add_left, real_inner_smul_left, frame_inner]
    simp

/-- The points of the frame depend continuously on the coordinates. -/
theorem continuous_bandPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) :
    Continuous (bandPoint E p) := by
  unfold bandPoint bandShift
  fun_prop

/-- The coordinates as a homeomorphism. -/
def frameHomeomorph (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) :
    (ℝ × ℝ) × ℝ ≃ₜ Point where
  toFun := bandPoint E p
  invFun x := (bandCoord E p x, normalCoord E p x)
  left_inv q := Prod.ext (coord_bandPoint E p q).1 (coord_bandPoint E p q).2
  right_inv := bandPoint_coord E p
  continuous_toFun := continuous_bandPoint E p
  continuous_invFun := (contDiff_bandCoord E p).continuous.prodMk (by
    unfold normalCoord
    fun_prop)

/-- The coordinates of the frame preserve volume. -/
theorem measurePreserving_bandPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) :
    MeasurePreserving (bandPoint E p) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h4 := E.measurePreserving_repr_symm
  have h5 := measurePreserving_add_left (volume : Measure Point) p
  have h6 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => (q.2, q.1)) := Measure.measurePreserving_swap
  have h7 : MeasurePreserving (fun q : ℝ × (ℝ × ℝ) =>
      (q.1, MeasurableEquiv.finTwoArrow.symm q.2)) := (MeasurePreserving.id volume).prod h2
  have h8 := h5.comp (h4.comp (h3.symm.comp (h1.comp (h7.comp h6))))
  have h9 : bandPoint E p = fun q =>
      p + E.repr.symm ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).symm
        (q.2, MeasurableEquiv.finTwoArrow.symm q.1))) := by
    funext q
    rw [bandPoint, ← E.sum_repr_symm, Fin.sum_univ_three]
    rfl
  rw [h9]
  exact h8

/-- The displacement of a point by the glide. -/
theorem IsGlide.displacement (h : IsGlide G E p L) (x : Point) :
    G x - x = L • E 0 - (2 * normalCoord E p x) • E 2 := by
  have h1 : x = p + (bandShift E (bandCoord E p x) + normalCoord E p x • E 2) :=
    (bandPoint_coord E p x).symm
  have h2 : G x = p + L • E 0 + (bandShift E (bandCoord E p x) - normalCoord E p x • E 2) := by
    conv_lhs => rw [h1]
    rw [isometry_add, h.base]
    simp only [bandShift, map_add, map_smul, h.along, h.across, h.normal, smul_neg, sub_eq_add_neg]
  conv_lhs => rw [h2]; rw [h1]
  simp only [two_mul, add_smul]
  have h3 : bandCoord E p (p + (bandShift E (bandCoord E p x) + normalCoord E p x • E 2)) =
      bandCoord E p x := by rw [← h1]
  have h4 : normalCoord E p (p + (bandShift E (bandCoord E p x) + normalCoord E p x • E 2)) =
      normalCoord E p x := by rw [← h1]
  simp only [h3, h4]
  abel

/-- The separated weight of the first mark. -/
def bandWeight (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (c : ℂ) (a : ℝ × ℝ → ℂ)
    (ζ : ℝ → ℂ) (x : Point) : ℂ := c * (a (bandCoord E p x) * ζ (normalCoord E p x))

/-- The separated weight is smooth with compact support. -/
theorem bandWeight_facts (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (c : ℂ)
    {a : ℝ × ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {ζ : ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ContDiff ℝ ∞ (bandWeight E p c a ζ) ∧ HasCompactSupport (bandWeight E p c a ζ) := by
  constructor
  · have h1 : ContDiff ℝ ∞ (normalCoord E p) := by
      unfold normalCoord
      exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    exact contDiff_const.mul ((ha.comp (contDiff_bandCoord E p)).mul (hζ.comp h1))
  · refine HasCompactSupport.intro ((hac.isCompact.prod hζc.isCompact).image
      (continuous_bandPoint E p)) fun x hx => ?_
    by_contra hne
    have h1 := right_ne_zero_of_mul hne
    exact hx ⟨(bandCoord E p x, normalCoord E p x), ⟨subset_tsupport _ (left_ne_zero_of_mul h1),
      subset_tsupport _ (right_ne_zero_of_mul h1)⟩, bandPoint_coord E p x⟩

/-- The integral over the position of the mark. -/
theorem IsGlide.integral_mark (h : IsGlide G E p L) (c : ℂ) {a : ℝ × ℝ → ℂ} (ha1 : ∫ v, a v = 1)
    (ζ : ℝ → ℂ) (ξ : Point) :
    ∫ x, planeWave ξ (G x - x) * bandWeight E p c a ζ x =
      c * (wave L ⟪ξ, E 0⟫ * timeTransform ζ (2 * ⟪ξ, E 2⟫)) := by
  have hemb : MeasurableEmbedding (bandPoint E p) := (frameHomeomorph E p).measurableEmbedding
  rw [← (measurePreserving_bandPoint E p).integral_comp hemb]
  have h1 (q : (ℝ × ℝ) × ℝ) : planeWave ξ (G (bandPoint E p q) - bandPoint E p q) *
      bandWeight E p c a ζ (bandPoint E p q) = c * wave L ⟪ξ, E 0⟫ *
        (a q.1 * (wave 1 (-(2 * ⟪ξ, E 2⟫ * q.2)) * ζ q.2)) := by
    have h2 : planeWave ξ (G (bandPoint E p q) - bandPoint E p q) =
        wave L ⟪ξ, E 0⟫ * wave 1 (-(2 * ⟪ξ, E 2⟫ * q.2)) := by
      rw [h.displacement, (coord_bandPoint E p q).2]
      simp only [planeWave, wave, ← Complex.exp_add]
      congr 1
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      push_cast
      ring
    rw [h2, bandWeight, (coord_bandPoint E p q).1, (coord_bandPoint E p q).2]
    ring
  simp only [h1]
  have h3 := integral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    a (fun Z => wave 1 (-(2 * ⟪ξ, E 2⟫ * Z)) * ζ Z)
  rw [integral_const_mul]
  have h4 : (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume := rfl
  rw [h4, h3, ha1, one_mul, timeTransform, mul_assoc]

/-- The chain with one mark as an integral over the frequencies in the frame. -/
theorem IsGlide.freeChain_mark (h : IsGlide G E p L) (c : ℂ) {a : ℝ × ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha1 : ∫ v, a v = 1) {ζ : ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {χ : Point → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {Θ : (Fin 1 → ℝ) → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hc : HasCompactSupport Θ) {ρ : ℝ → ℝ}
    (hlaw : ∀ F : ℝ → ℂ, Continuous F → ∫ t, (Θ t : ℂ) * F (∑ j, t j) = ∫ T, (ρ T : ℂ) * F T)
    (k : ℝ) :
    freeChain (closedMotions 0 G) (plateauWeight (bandWeight E p c a ζ) χ Θ) k =
      ((((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * c) * ∫ q : ℝ × ℝ, wave L q.1 *
        normalTest (fun x => timeTransform ζ (2 * x)) (fun T => (ρ T : ℂ)) k
          (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by
  obtain ⟨hA, hAc⟩ := bandWeight_facts E p c ha hac hζ hζc
  let γ : ℝ → ℂ := fun T => (ρ T : ℂ)
  let κ : ℂ := (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹
  let g : Point → ℂ := fun ξ => κ * c * ((wave L ⟪ξ, E 0⟫ * timeTransform ζ (2 * ⟪ξ, E 2⟫)) *
    timeTest γ k ‖ξ‖)
  have hph (l : Fin 1 → ℝ) : lawPhase Θ l = ∫ T, (ρ T : ℂ) * wave 1 (l 0 * T) := by
    rw [← hlaw (fun T => wave 1 (l 0 * T)) ((contDiff_wave 1).continuous.comp (by fun_prop)),
      lawPhase]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h1 : ∑ j : Fin (0 + 1), l j * t j = l 0 * t 0 := Fin.sum_univ_one _
    have h2 : ∑ j : Fin (0 + 1), t j = t 0 := Fin.sum_univ_one _
    simp only [delayPhase, wave, h1, h2, one_mul]
  have he := volume_preserving_funUnique (Fin 1) Point
  have heE : MeasurableEmbedding (MeasurableEquiv.funUnique (Fin 1) Point) :=
    MeasurableEquiv.measurableEmbedding _
  have hpos (ξ : Fin (0 + 1) → Point) : chainPosition (closedMotions 0 G)
      (plateauWeight (bandWeight E p c a ζ) χ Θ) k ξ = g (ξ 0) := by
    let f : Point → ℂ := fun y => κ * timeTest γ k ‖ξ 0‖ *
      (planeWave (ξ 0) (G y - y) * bandWeight E p c a ζ y)
    have h1 (x : Fin (0 + 1) → Point) : (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
        planeWave (ξ j) (gapVector (closedMotions 0 G) x j)) *
          delayTransform (plateauWeight (bandWeight E p c a ζ) χ Θ) (fun j => k - ‖ξ j‖) x =
        f (x 0) := by
      have h2 : chainWaves ξ x (G (x 0)) = κ * planeWave (ξ 0) (G (x 0) - x 0) := by
        rw [chainWaves, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        rfl
      rw [chainWaves_closed, h2, delayTransform_plateauWeight, hph, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
      simp only [timeTest, f, γ]
      ring
    calc chainPosition (closedMotions 0 G) (plateauWeight (bandWeight E p c a ζ) χ Θ) k ξ
        = ∫ x : Fin (0 + 1) → Point, f (x 0) := integral_congr_ae (ae_of_all _ h1)
      _ = ∫ y, f y := he.integral_comp heE f
      _ = _ := by
        simp only [f]
        rw [integral_const_mul, h.integral_mark c ha1]
        simp only [g]
        ring
  have hint : Integrable g := by
    have h1 := integrable_chainPosition (closedMotions 0 G)
      (jointTest_plateauWeight hA hAc hχ hχc hΘ hc) k
    refine (he.integrable_comp_emb heE).mp ?_
    exact h1.congr (ae_of_all _ hpos)
  have e1 : ∫ ξ : Fin (0 + 1) → Point, g (ξ 0) = ∫ ξ, g ξ := he.integral_comp heE g
  have hemb : MeasurableEmbedding (bandPoint E 0) := (frameHomeomorph E 0).measurableEmbedding
  have hmp := measurePreserving_bandPoint E 0
  have hvol : (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume := rfl
  have h5 : Integrable (fun q => g (bandPoint E 0 q)) (volume.prod volume) := by
    rw [← hvol]
    exact (hmp.integrable_comp_emb hemb).mpr hint
  have h6 (q : ℝ × ℝ) (z : ℝ) : g (bandPoint E 0 (q, z)) = κ * c * (wave L q.1 *
      (timeTransform ζ (2 * z) *
        timeTest γ k (bandRadius (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) 1 z))) := by
    obtain ⟨c1, c2⟩ := coord_bandPoint E 0 (q, z)
    have c3 : ⟪bandPoint E 0 (q, z), E 0⟫ = q.1 := by
      simpa only [bandCoord, sub_zero] using congrArg Prod.fst c1
    have c4 : ⟪bandPoint E 0 (q, z), E 1⟫ = q.2 := by
      simpa only [bandCoord, sub_zero] using congrArg Prod.snd c1
    have c5 : ⟪bandPoint E 0 (q, z), E 2⟫ = z := by
      simpa only [normalCoord, sub_zero] using c2
    have c6 : ‖bandPoint E 0 (q, z)‖ = bandRadius (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) 1 z := by
      have h7 := E.sum_sq_norm_inner_left (bandPoint E 0 (q, z))
      rw [Fin.sum_univ_three] at h7
      simp only [c3, c4, c5, Real.norm_eq_abs, sq_abs] at h7
      rw [bandRadius, Real.sq_sqrt (by positivity), one_mul, h7, Real.sqrt_sq (norm_nonneg _)]
    simp only [g, c3, c5, c6]
    ring
  rw [freeChain_eq_position]
  simp only [hpos]
  rw [e1, ← hmp.integral_comp hemb, hvol, integral_prod _ h5]
  simp only [h6, integral_const_mul]
  rw [← mul_assoc]
  have h8 : (1 / (2 * Real.pi) : ℂ) * (κ * c) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * c := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [κ]
    push_cast
    field_simp
  rw [h8]
  rfl

/-- **The chain with one mark.** -/
theorem IsGlide.rapidDecay_mark (h : IsGlide G E p L) (hL : 0 < L) (c : ℂ) {a : ℝ × ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha1 : ∫ v, a v = 1) {ζ : ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζ1 : ζ =ᶠ[𝓝 0] 1) {χ : Point → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {Θ : (Fin 1 → ℝ) → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hc : HasCompactSupport Θ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Ioi 0) (hρ1 : ρ =ᶠ[𝓝 L] 1)
    (hlaw : ∀ F : ℝ → ℂ, Continuous F → ∫ t, (Θ t : ℂ) * F (∑ j, t j) = ∫ T, (ρ T : ℂ) * F T) :
    RapidDecay fun k => freeChain (closedMotions 0 G)
      (plateauWeight (bandWeight E p c a ζ) χ Θ) k -
        c / ((4 * Real.pi * L : ℝ) : ℂ) * glideProfile L k := by
  have h1 := (flatKernel_transform hζ hζc hζ1).rapidDecay_plane hρ hρc L
  have h2 := rapidDecay_angle_sub_glide hL hρ hρs hρ1
  let κ : ℂ := (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * c
  refine rapidDecay_of_eq ((rapidDecay_const_mul κ h1).add
    (rapidDecay_const_mul (κ * ((2 * Real.pi ^ 2 : ℝ) : ℂ)) h2)) fun k => ?_
  rw [h.freeChain_mark c ha hac ha1 hζ hζc hχ hχc hΘ hc hlaw k]
  have h3 : κ * ((2 * Real.pi ^ 2 : ℝ) : ℂ) * ((2 * Real.pi / L : ℝ) : ℂ) =
      c / ((4 * Real.pi * L : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [κ]
    push_cast
    field_simp
    ring
  rw [← h3]
  ring

/-- Joining of two delays does not increase the sum of the lengths. -/
theorem sum_abs_joinDelay (i : Fin (m + 1)) (s : Fin (m + 2) → ℝ) :
    ∑ j, |joinDelay i s j| ≤ ∑ j, |s j| := by
  have h1 (j : Fin (m + 1)) : |joinDelay i s j| ≤
      |s (i.succ.succAbove j)| + (Pi.single i |s i.succ| : Fin (m + 1) → ℝ) j := by
    simp only [joinDelay, Fin.removeNth, Pi.add_apply]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [Finset.sum_add_distrib, Fin.sum_univ_succAbove (fun j => |s j|) i.succ,
    Finset.sum_pi_single' i |s i.succ| Finset.univ]
  simp [add_comm]

/-- A separated weight as a weight of the marks that stay and of all delays. -/
theorem keptPlateau_facts {A χ : Point → ℂ} (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {Θ : (Fin (m + 2) → ℝ) → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hc : HasCompactSupport Θ) :
    ContDiff ℝ ∞ (fun q : (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) =>
      plateauWeight (m := m) A χ (fun _ => 1) (q.1, 0) * (Θ q.2 : ℂ)) ∧
      HasCompactSupport fun q : (Fin (m + 1) → Point) × (Fin (m + 2) → ℝ) =>
        plateauWeight (m := m) A χ (fun _ => 1) (q.1, 0) * (Θ q.2 : ℂ) := by
  let B : ContDiffBump (0 : Fin (m + 1) → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 := jointTest_plateauWeight (m := m) hA hAc hχ hχc B.contDiff B.hasCompactSupport
  have hB : B 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
  have h2 (x : Fin (m + 1) → Point) : plateauWeight (m := m) A χ (fun _ => 1) (x, 0) =
      plateauWeight A χ B (x, 0) := by
    simp only [plateauWeight, hB]
  simp only [h2]
  constructor
  · exact (h1.1.comp (contDiff_fst.prodMk contDiff_const)).mul
      (Complex.ofRealCLM.contDiff.comp (hΘ.comp contDiff_snd))
  · refine HasCompactSupport.intro ((h1.2.isCompact.image continuous_fst).prod hc.isCompact)
      fun q hq => ?_
    by_contra hne
    exact hq ⟨⟨_, subset_tsupport _ (left_ne_zero_of_mul hne), rfl⟩,
      subset_tsupport _ fun h => right_ne_zero_of_mul hne (by simp [h])⟩

/-- **The chain with a separated weight.** The marks are removed one after the other. -/
theorem IsGlide.rapidDecay_plateau (h : IsGlide G E p L) (hL : 0 < L) (c : ℂ) {a : ℝ × ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha1 : ∫ v, a v = 1) {ζ : ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζ1 : ζ =ᶠ[𝓝 0] 1) {χ : Point → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {r₀ S R : ℝ} (hr₀ : 0 ≤ r₀) (hS : 0 ≤ S)
    (hR : r₀ + S < R) (hone : ∀ y, ‖y‖ < R → χ y = 1)
    (hAr : ∀ x, bandWeight E p c a ζ x ≠ 0 → ‖G x‖ ≤ r₀) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Ioi 0) (hρ1 : ρ =ᶠ[𝓝 L] 1) :
    ∀ (m : ℕ) (Θ : (Fin (m + 1) → ℝ) → ℝ), ContDiff ℝ ∞ Θ → HasCompactSupport Θ →
      (∀ t ∈ tsupport Θ, ∑ j, |t j| ≤ S) →
      (∀ F : ℝ → ℂ, Continuous F → ∫ t, (Θ t : ℂ) * F (∑ j, t j) = ∫ T, (ρ T : ℂ) * F T) →
        RapidDecay fun k => freeChain (closedMotions m G)
          (plateauWeight (bandWeight E p c a ζ) χ Θ) k -
            c / ((4 * Real.pi * L : ℝ) : ℂ) * glideProfile L k := by
  obtain ⟨hA, hAc⟩ := bandWeight_facts E p c ha hac hζ hζc
  intro m
  induction m with
  | zero =>
    intro Θ hΘ hc _ hlaw
    exact h.rapidDecay_mark hL c ha hac ha1 hζ hζc hζ1 hχ hχc hΘ hc hρ hρc hρs hρ1 hlaw
  | succ m ih =>
    intro Θ hΘ hc hs hlaw
    let u : KeptWeight m := fun q => plateauWeight (m := m) (bandWeight E p c a ζ) χ
      (fun _ => 1) (q.1, 0) * (Θ q.2 : ℂ)
    obtain ⟨hu, huc⟩ := keptPlateau_facts hA hAc hχ hχc hΘ hc
    have h1 := rapidDecay_removeLast (o := 0) G hχ hχc hu huc hr₀ hS hR
      (fun y hy => hone y (by rwa [sub_zero] at hy)) (fun x t hx => by
        rw [sub_zero]
        exact hAr _ (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))))
      (fun x t hx => (Finset.single_le_sum (f := fun j => |t j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ (Fin.last (m + 1)))).trans (hs t (subset_tsupport _ fun h0 =>
          right_ne_zero_of_mul hx (by simp [h0]))))
    have e1 : restoreWeight χ u = plateauWeight (bandWeight E p c a ζ) χ Θ := by
      funext z
      simp only [restoreWeight, u, plateauWeight, Fin.prod_univ_castSucc (n := m),
        Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, Complex.ofReal_one]
      ring
    have e2 : mergeWeight u =
        plateauWeight (bandWeight E p c a ζ) χ (mergeLaw (Fin.last m) Θ) := by
      funext z
      simp only [mergeWeight, u, plateauWeight, ofReal_mergeLaw, Complex.ofReal_one, mul_one]
      rw [integral_const_mul]
    rw [e1, e2] at h1
    have h2 := ih (mergeLaw (Fin.last m) Θ) (contDiff_mergeLaw _ hΘ hc)
      (hasCompactSupport_mergeLaw _ hc) (fun t ht => by
        obtain ⟨s, h3, rfl⟩ := tsupport_mergeLaw _ hc ht
        exact (sum_abs_joinDelay _ s).trans (hs s h3)) fun F hF => by
        have hsum : Continuous fun t : Fin (m + 2) → ℝ => ∑ j, t j := by fun_prop
        rw [← hlaw F hF, integral_splitDelay (Fin.last m)
          (G := fun t => (Θ t : ℂ) * F (∑ j, t j))
          ((Complex.continuous_ofReal.comp hΘ.continuous).mul (hF.comp hsum))
          (hc.comp_left (g := Complex.ofReal) rfl).mul_right]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        simp only [sum_splitDelay]
        rw [ofReal_mergeLaw, integral_mul_const]
    refine rapidDecay_of_eq (h1.add h2) fun k => ?_
    ring

end HearingTetrahedra.Wave.RowEvaluation
