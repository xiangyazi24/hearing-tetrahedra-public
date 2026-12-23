import HearingTetrahedra.Wave.PeriodicTrace.ImageChain
import HearingTetrahedra.Wave.RowEvaluation.DelaySplit

/-!
# The tested wave of a gap treated by images

The half-wave of one gap, tested in time, acts on a function of the first mark. For free space
and for wedges of opening `π / n` it is a signed sum of free half-waves at the images of the
second mark.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The operator of one gap with a function `t` of the frequency. -/
def gapOp (F : GapModes) (t : ℝ → ℂ) (f : Point → ℂ) (x : Point) : ℂ :=
  ∫ a, t (F.frequency a) * (F.mode a x * ∫ y, conj (F.mode a y) * f y) ∂F.measure

/-- The motion of space given by an element of the group of a placed model. -/
def imageMotion (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) (g : I.Element) : Point ≃ᵃⁱ[ℝ] Point :=
  (e.trans (I.action g).toAffineIsometryEquiv).trans e.symm

/-- The sign of an element of the group of a model. -/
def imageSign (I : ImageGroup) (g : I.Element) : ℂ := ((I.sign g : ℤˣ) : ℤ)

/-- The transform of a function on space. -/
def spaceTransform (f : Point → ℂ) (ξ : Point) : ℂ := ∫ y, wave 1 (-⟪ξ, y⟫) * f y

/-- The transform of a smooth function with compact support is continuous and integrable. -/
theorem spaceTransform_facts {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (spaceTransform f) ∧ Integrable (spaceTransform f) := by
  have he : spaceTransform f = fun ξ => apertureTransform f 1 (-ξ) := by
    funext ξ
    simp only [spaceTransform, apertureTransform, inner_neg_left]
  rw [he]
  refine ⟨(continuous_apertureTransform hf.continuous hc 1).comp continuous_neg, ?_⟩
  exact (integral_planeWave hf hc one_pos).1.comp_neg

private theorem planeWave_eq (ξ x : Point) : planeWave ξ x = wave 1 ⟪ξ, x⟫ := by
  simp [planeWave, wave]

private theorem conj_wave (t : ℝ) : conj (wave 1 t) = wave 1 (-t) := by
  rw [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, wave]
  congr 1
  push_cast
  ring

/-- The free half-wave group commutes with motions of space. -/
theorem freeWave_motion (G : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ) (f : Point → ℂ) (x : Point) :
    freeWave s (fun y => f (G y)) x = freeWave s f (G x) := by
  let A := G.linearIsometryEquiv
  have hG (y : Point) : G y = A y + G 0 := by
    have h := G.map_vadd 0 y
    simpa using h
  have h1 (ξ : Point) : ∫ y, wave 1 (-⟪ξ, y⟫) * f (G y) =
      wave 1 ⟪A ξ, G 0⟫ * ∫ y, wave 1 (-⟪A ξ, y⟫) * f y := by
    rw [← (measurePreserving_affine G).integral_comp G.toHomeomorph.measurableEmbedding
      (fun y => wave 1 (-⟪A ξ, y⟫) * f y), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 : ⟪A ξ, G y⟫ = ⟪ξ, y⟫ + ⟪A ξ, G 0⟫ := by
      rw [hG y, inner_add_right, A.inner_map_map]
    beta_reduce
    rw [← mul_assoc, ← wave_add, h2]
    congr 2
    ring
  unfold freeWave
  congr 1
  rw [← A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (fun ξ => wave 1 (⟪ξ, G x⟫ - ‖ξ‖ * s) * ∫ y, wave 1 (-⟪ξ, y⟫) * f y)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h2 : ⟪A ξ, G x⟫ = ⟪ξ, x⟫ + ⟪A ξ, G 0⟫ := by
    rw [hG x, inner_add_right, A.inner_map_map]
  beta_reduce
  rw [h1, ← mul_assoc, ← wave_add, h2, A.norm_map]
  congr 2
  ring

/-- The superposition of free half-waves with a time weight. -/
private theorem tested_free {κ : ℝ → ℂ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ)
    {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : Point) :
    Integrable (fun ξ : Point => timeTest κ k ‖ξ‖ * (wave 1 ⟪ξ, z⟫ * spaceTransform f ξ)) ∧
    ∫ ξ : Point, timeTest κ k ‖ξ‖ * (wave 1 ⟪ξ, z⟫ * spaceTransform f ξ) =
      (((2 * Real.pi) ^ 3 : ℝ) : ℂ) * ∫ s, κ s * (wave k s * freeWave s f z) := by
  obtain ⟨h1, h2⟩ := spaceTransform_facts hf hc
  have hw := (contDiff_wave 1).continuous
  have hκi : Integrable κ := hκ.integrable_of_hasCompactSupport hκc
  let g : ℝ × Point → ℂ := fun q => κ q.1 * wave 1 ((k - ‖q.2‖) * q.1) *
    (wave 1 ⟪q.2, z⟫ * spaceTransform f q.2)
  have hg : Continuous g := ((hκ.comp continuous_fst).mul (hw.comp (by fun_prop))).mul
    ((hw.comp (continuous_snd.inner continuous_const)).mul (h1.comp continuous_snd))
  have hi : Integrable g ((volume : Measure ℝ).prod volume) := by
    refine (hκi.norm.mul_prod h2.norm).mono' hg.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simp only [g, norm_mul, norm_wave, mul_one, one_mul, le_refl]
  have hsl (ξ : Point) : ∫ s, g (s, ξ) =
      timeTest κ k ‖ξ‖ * (wave 1 ⟪ξ, z⟫ * spaceTransform f ξ) := by
    simp only [g, timeTest, integral_mul_const]
  have hswap := integral_integral_swap (f := fun (s : ℝ) (ξ : Point) => g (s, ξ)) hi
  refine ⟨hi.integral_prod_right.congr (ae_of_all _ hsl), ?_⟩
  simp only [hsl] at hswap
  rw [← hswap, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hπ : (((2 * Real.pi) ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hrank : finrank ℝ Point = 3 := by simp
  have h3 : freeWave s f z = (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
      ∫ ξ : Point, wave 1 (⟪ξ, z⟫ - ‖ξ‖ * s) * spaceTransform f ξ := by
    unfold freeWave spaceTransform
    rw [hrank]
  beta_reduce
  rw [h3]
  have h4 : ∫ ξ, g (s, ξ) = κ s * wave k s *
      ∫ ξ : Point, wave 1 (⟪ξ, z⟫ - ‖ξ‖ * s) * spaceTransform f ξ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have h5 : wave 1 ((k - ‖ξ‖) * s) * wave 1 ⟪ξ, z⟫ =
        wave k s * wave 1 (⟪ξ, z⟫ - ‖ξ‖ * s) := by
      simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
      ring_nf
    simp only [g]
    linear_combination κ s * spaceTransform f ξ * h5
  rw [h4]
  linear_combination (-(κ s * wave k s *
    ∫ ξ : Point, wave 1 (⟪ξ, z⟫ - ‖ξ‖ * s) * spaceTransform f ξ)) * mul_inv_cancel₀ hπ

private theorem sign_mul_self (I : ImageGroup) (g : I.Element) :
    imageSign I g * imageSign I g = 1 := by
  unfold imageSign
  rcases Int.units_eq_one_or (I.sign g) with h | h <;> simp [h]

private theorem sign_mul (I : ImageGroup) (g h : I.Element) :
    imageSign I (g * h) = imageSign I g * imageSign I h := by
  simp [imageSign]

/-- The coefficients of a function on the chamber. -/
private theorem coefficient_group (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) {f : Point → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : ∀ y, f y ≠ 0 → e y ∈ I.chamber)
    (ξ : Point) : ∫ y, conj (groupMode I ξ (e y)) * f y =
      ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
        ∑ g, imageSign I g * spaceTransform (fun z => f (e.symm z)) ((I.action g).symm ξ) := by
  have hf' : Continuous fun z => f (e.symm z) := hf.comp e.symm.continuous
  have hc' : HasCompactSupport fun z => f (e.symm z) := hc.comp_homeomorph e.symm.toHomeomorph
  have hw := (contDiff_wave 1).continuous
  rw [← (measurePreserving_affine e.symm).integral_comp e.symm.toHomeomorph.measurableEmbedding,
    Finset.mul_sum]
  have hi (g : I.Element) : Integrable fun z => wave 1 (-⟪(I.action g).symm ξ, z⟫) *
      f (e.symm z) :=
    ((hw.comp (by fun_prop)).mul hf').integrable_of_hasCompactSupport hc'.mul_left
  simp only [spaceTransform, ← integral_const_mul]
  rw [← integral_finsetSum _ fun g _ => ((hi g).const_mul _).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [e.apply_symm_apply]
  by_cases hz : f (e.symm z) = 0
  · simp [hz]
  have hm : z ∈ I.chamber := by simpa using hs _ hz
  have hconst : conj ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) =
      ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) := by
    rw [map_inv₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [groupMode, indicator_of_mem hm, map_mul, hconst, map_sum, mul_assoc, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : ⟪(I.action g).symm ξ, z⟫ = ⟪ξ, I.action g z⟫ := by
    rw [← (I.action g).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [map_mul, planeWave_eq, conj_wave, h1, map_intCast]
  simp only [imageSign]
  ring

/-- The tested wave of a gap treated by images. -/
theorem gapOp_images {M : WaveModel} (hM : M.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point) {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (k : ℝ) {f : Point → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ y, f y ≠ 0 → e y ∈ M.images.chamber) {x : Point} (hx : e x ∈ M.images.chamber) :
    gapOp (M.modes e) (timeTest κ k) f x = ∑ g, imageSign M.images g *
      ∫ s, κ s * (wave k s * freeWave s f (imageMotion M.images e g x)) := by
  let I := M.images
  let C : ℂ := ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)
  let f' : Point → ℂ := fun z => f (e.symm z)
  have hsm : ContDiff ℝ ∞ e.symm := by
    have h : (e.symm : Point → Point) = fun z => e.symm.linearIsometryEquiv z + e.symm 0 := by
      funext z
      simpa using e.symm.map_vadd 0 z
    rw [h]
    exact e.symm.linearIsometryEquiv.contDiff.add contDiff_const
  have hf' : ContDiff ℝ ∞ f' := hf.comp hsm
  have hc' : HasCompactSupport f' := hc.comp_homeomorph e.symm.toHomeomorph
  let T : Point → Point → ℂ := fun z ξ =>
    timeTest κ k ‖ξ‖ * (wave 1 ⟪ξ, z⟫ * spaceTransform f' ξ)
  have hT (z : Point) := tested_free hκ hκc k hf' hc' z
  have hmeas : gapOp (M.modes e) (timeTest κ k) f x = ∫ ξ : Point, timeTest κ k ‖ξ‖ *
      (groupMode I ξ (e x) * ∫ y, conj (groupMode I ξ (e y)) * f y) := by
    have h1 : (M.modes e).measure = (volume : Measure Point).prod (Measure.dirac 0) := by
      cases M with
      | free => rfl
      | image n => rfl
      | wedge β => exact hM.elim
      | edgeProduct β => exact hM.elim
    have h2 (a : ModeIndex) : (M.modes e).frequency a = ‖a.1‖ := by
      cases M with
      | free => rfl
      | image n => rfl
      | wedge β => exact hM.elim
      | edgeProduct β => exact hM.elim
    have h3 (a : ModeIndex) (y : Point) : (M.modes e).mode a y = groupMode I a.1 (e y) := by
      change M.baseMode a (e y) = _
      rw [baseMode_eq_groupMode hM]
    unfold gapOp
    simp only [h2, h3, h1]
    rw [Measure.prod_dirac]
    exact MeasurableEmbedding.integral_map (MeasurableEmbedding.id.prodMk_right (0 : ℕ)) _
  have hterm (g h : I.Element) (ξ : Point) :
      timeTest κ k ‖ξ‖ * (wave 1 ⟪ξ, I.action h (e x)⟫ * spaceTransform f' ((I.action g).symm ξ)) =
        T (I.action (g⁻¹ * h) (e x)) ((I.action g).symm ξ) := by
    have h1 : ⟪(I.action g).symm ξ, I.action (g⁻¹ * h) (e x)⟫ = ⟪ξ, I.action h (e x)⟫ := by
      rw [← (I.action g).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      have h2 : I.action h = I.action g * I.action (g⁻¹ * h) := by
        rw [← map_mul, mul_inv_cancel_left]
      rw [h2]
      rfl
    simp only [T, h1, LinearIsometryEquiv.norm_map]
  have hterm_int (g h : I.Element) : Integrable (fun ξ => T (I.action (g⁻¹ * h) (e x))
      ((I.action g).symm ξ)) :=
    ((I.action g).symm.measurePreserving.integrable_comp_emb
      (I.action g).symm.toHomeomorph.measurableEmbedding).mpr (hT _).1
  have hexp (ξ : Point) : timeTest κ k ‖ξ‖ *
      (groupMode I ξ (e x) * ∫ y, conj (groupMode I ξ (e y)) * f y) =
        ∑ g, ∑ h, C * C * imageSign I g * imageSign I h *
          T (I.action (g⁻¹ * h) (e x)) ((I.action g).symm ξ) := by
    rw [coefficient_group I e hf.continuous hc hs ξ, groupMode, indicator_of_mem hx]
    simp only [← hterm]
    rw [Finset.sum_comm]
    simp only [planeWave_eq]
    change timeTest κ k ‖ξ‖ * (C * (∑ h, imageSign I h * _) * (C * ∑ g, _)) = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hmeas]
  simp only [hexp]
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun h _ =>
    (hterm_int g h).const_mul _]
  have hone (g : I.Element) : ∫ ξ, ∑ h, C * C * imageSign I g * imageSign I h *
      T (I.action (g⁻¹ * h) (e x)) ((I.action g).symm ξ) =
        ∑ h, C * C * imageSign I h * ∫ ξ, T (I.action h (e x)) ξ := by
    rw [integral_finsetSum _ fun h _ => (hterm_int g h).const_mul _,
      ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_const_mul, (I.action g).symm.measurePreserving.integral_comp
      (I.action g).symm.toHomeomorph.measurableEmbedding (T _)]
    simp only [Equiv.coe_mulLeft, sign_mul, inv_mul_cancel_left]
    linear_combination C * C * imageSign I h * (∫ ξ, T (I.action h (e x)) ξ) * sign_mul_self I g
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 (s : ℝ) : freeWave s f' (I.action h (e x)) = freeWave s f (imageMotion I e h x) :=
    freeWave_motion e.symm s f _
  have h2 : ((Fintype.card I.Element : ℕ) : ℂ) * (C * C) * (((2 * Real.pi) ^ 3 : ℝ) : ℂ) = 1 := by
    have h3 : ((Fintype.card I.Element : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h4 : (Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3) *
        (Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3) =
          Fintype.card I.Element * (2 * Real.pi) ^ 3 := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_pow,
        Real.mul_self_sqrt (by positivity)]
    have h5 : C * C = ((Fintype.card I.Element * (2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ := by
      rw [← h4, ← mul_inv]
      push_cast
      rfl
    have h6 : ((Fintype.card I.Element * (2 * Real.pi) ^ 3 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero h3 (by positivity))
    rw [h5, mul_right_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact mul_inv_cancel₀ h6
  have h7 : ∫ ξ, T (I.action h (e x)) ξ = _ := (hT (I.action h (e x))).2
  rw [h7]
  simp only [h1]
  linear_combination imageSign I h * (∫ s, κ s * (wave k s *
    freeWave s f (imageMotion I e h x))) * h2

end HearingTetrahedra.Wave.RowEvaluation
