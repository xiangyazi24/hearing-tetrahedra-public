import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkCap

/-!
# The odd extension of the wedge modes across a face

A planar row lies in the face `arg = 0` of the active wedge. The modes of the wedge extend to
odd functions under the reflection in that face. They form a regular family of modes, and the
front kernel at the face with azimuths zero is odd in each of its two points when the cutoff is
even in the angular components.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The modes of the wedge of opening `β` in standard position. -/
private abbrev wedgeFamily (β : ℝ) : GapModes :=
  (WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)

/-- The difference of a mode and its reflection is jointly measurable. -/
private theorem measurable_reflectedDifference (F : GapModes) :
    Measurable (uncurry fun a x => F.mode a x - F.mode a (flipCoord 1 x)) := by
  have h : Measurable fun q : ModeIndex × Point => (q.1, flipCoord 1 q.2) :=
    measurable_fst.prodMk ((flipCoord 1).continuous.measurable.comp measurable_snd)
  exact F.measurable_mode.sub (F.measurable_mode.comp h)

/-- A family of modes minus its reflection in the face `arg = 0`. -/
private def reflectedDifference (F : GapModes) : GapModes where
  measure := F.measure
  sigmaFinite := F.sigmaFinite
  mode a x := F.mode a x - F.mode a (flipCoord 1 x)
  frequency := F.frequency
  measurable_mode := measurable_reflectedDifference F
  measurable_frequency := F.measurable_frequency
  frequency_nonneg := F.frequency_nonneg

/-- The modes of the wedge minus their reflections in the face `arg = 0`. -/
def oddWedgeModes (β : ℝ) : GapModes := reflectedDifference (wedgeFamily β)

/-- The extended modes are odd under the reflection. -/
theorem oddWedgeModes_odd (β : ℝ) (a : ModeIndex) (x : Point) :
    (oddWedgeModes β).mode a (flipCoord 1 x) = -(oddWedgeModes β).mode a x := by
  change (wedgeFamily β).mode a (flipCoord 1 x) -
      (wedgeFamily β).mode a (flipCoord 1 (flipCoord 1 x)) =
    -((wedgeFamily β).mode a x - (wedgeFamily β).mode a (flipCoord 1 x))
  rw [flipCoord_flipCoord, neg_sub]

/-- The wedge modes vanish off the upper half space. -/
theorem wedgeFamily_zero {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (a : ModeIndex) {x : Point}
    (hx : x 1 ≤ 0) : (wedgeFamily β).mode a x = 0 := by
  change wedgeMode (max β 0) a x = 0
  rw [max_eq_left hβ.1.le, wedgeMode, indicator_of_notMem]
  intro h
  have h1 : Complex.arg (planePart x) ∈ Ioo 0 β := h
  have him : (planePart x).im = x 1 := by simp [planePart]
  have h2 : 0 ≤ (planePart x).im := Complex.arg_nonneg_iff.mp h1.1.le
  have h3 : (planePart x).im = 0 := le_antisymm (him.le.trans hx) h2
  rcases le_or_gt 0 (planePart x).re with hr | hr
  · have h4 : Complex.arg (planePart x) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hr, h3⟩
    linarith [h1.1]
  · have h4 : Complex.arg (planePart x) = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hr, h3⟩
    linarith [h1.2, hβ.2]

/-- The second coordinate changes sign under the reflection. -/
private theorem flip_second (x : Point) : flipCoord 1 x 1 = -x 1 := by
  rw [flipCoord_apply, if_pos rfl]

/-- On the upper half space the extended modes are the wedge modes. -/
theorem oddWedgeModes_upper {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (a : ModeIndex) {x : Point}
    (hx : 0 ≤ x 1) : (oddWedgeModes β).mode a x =
      ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a x := by
  have h : (wedgeFamily β).mode a (flipCoord 1 x) = 0 :=
    wedgeFamily_zero hβ a (by rw [flip_second]; linarith)
  change (wedgeFamily β).mode a x - (wedgeFamily β).mode a (flipCoord 1 x) = _
  rw [h, sub_zero]

/-- The two parts of a reflected difference have disjoint supports. -/
private theorem norm_sq_reflected {F : GapModes} (hz : ∀ a (x : Point), x 1 ≤ 0 → F.mode a x = 0)
    (a : ModeIndex) (x : Point) : ‖(reflectedDifference F).mode a x‖ ^ 2 =
      ‖F.mode a x‖ ^ 2 + ‖F.mode a (flipCoord 1 x)‖ ^ 2 := by
  change ‖F.mode a x - F.mode a (flipCoord 1 x)‖ ^ 2 = _
  rcases le_total (x 1) 0 with h | h
  · rw [hz a x h]
    simp
  · rw [hz a (flipCoord 1 x) (by rw [flip_second]; linarith)]
    simp

/-- A ball about the origin is invariant under the reflection. -/
private theorem flip_ball (R : ℝ) :
    flipCoord 1 ⁻¹' Metric.closedBall (0 : Point) R = Metric.closedBall 0 R := by
  ext x
  simp only [mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]

/-- The reflection is a measurable embedding. -/
private theorem flip_emb : MeasurableEmbedding (flipCoord 1) :=
  (flipCoord 1).toHomeomorph.measurableEmbedding

/-- The reflected difference of a regular family vanishing below the face is regular. -/
private theorem reflectedDifference_regular {F : GapModes} (h : F.Regular)
    (hz : ∀ a (x : Point), x 1 ≤ 0 → F.mode a x = 0) : (reflectedDifference F).Regular := by
  have hS := (flipCoord 1).measurePreserving
  have hsq (a : ModeIndex) (R : ℝ) : IntegrableOn
      (fun x => ‖F.mode a (flipCoord 1 x)‖ ^ 2) (Metric.closedBall 0 R) := by
    have h1 := (hS.integrableOn_comp_preimage flip_emb).mpr (h.local_sq a R)
    rwa [flip_ball] at h1
  have hmass (R : ℝ) (a : ModeIndex) :
      (reflectedDifference F).mass R a = 2 * F.mass R a := by
    have h1 := hS.setIntegral_preimage_emb flip_emb
      (fun x => ‖F.mode a x‖ ^ 2) (Metric.closedBall 0 R)
    rw [flip_ball] at h1
    unfold GapModes.mass
    simp only [norm_sq_reflected hz]
    rw [integral_add (h.local_sq a R) (hsq a R), h1, two_mul]
  refine ⟨fun a R => ?_, fun R => ?_, fun u hu hs => ?_⟩
  · simp only [norm_sq_reflected hz]
    exact (h.local_sq a R).add (hsq a R)
  · simp only [hmass, mul_assoc]
    exact (h.trace R).const_mul 2
  obtain ⟨R, hR⟩ := hs
  have hu' : MemLp (fun y => u (flipCoord 1 y)) 2 volume := hu.comp_measurePreserving hS
  have hR' : support (fun y => u (flipCoord 1 y)) ⊆ Metric.closedBall 0 R := fun y hy => by
    rw [← flip_ball R]
    exact hR hy
  have hmeas (a : ModeIndex) : Measurable (F.mode a) :=
    F.measurable_mode.comp measurable_prodMk_left
  have hint (a : ModeIndex) (v : Point → ℂ) (hv : MemLp v 2 volume)
      (hvs : support v ⊆ Metric.closedBall 0 R) :
      Integrable fun y => conj (F.mode a y) * v y := by
    have h1 : MemLp ((Metric.closedBall (0 : Point) R).indicator
        fun y => conj (F.mode a y)) 2 volume := by
      rw [memLp_indicator_iff_restrict measurableSet_closedBall]
      refine (memLp_two_iff_integrable_sq_norm
        (Complex.continuous_conj.measurable.comp (hmeas a)).aestronglyMeasurable).mpr ?_
      simp only [comp_def, RCLike.norm_conj]
      exact h.local_sq a R
    refine (h1.integrable_mul hv).congr (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Point) R
    · simp [hy]
    · have : v y = 0 := by
        by_contra h0
        exact hy (hvs h0)
      simp [this]
  have hcoef (a : ModeIndex) : ∫ y, conj ((reflectedDifference F).mode a y) * u y =
      (∫ y, conj (F.mode a y) * u y) -
        ∫ y, conj (F.mode a y) * u (flipCoord 1 y) := by
    have i1 := hint a u hu hR
    have i2 := (hS.integrable_comp_emb flip_emb).mpr (hint a _ hu' hR')
    have e := hS.integral_comp flip_emb
      (fun y => conj (F.mode a y) * u (flipCoord 1 y))
    simp only [comp_def, flipCoord_flipCoord] at i2 e
    rw [← e]
    refine Eq.trans ?_ (integral_sub i1 i2)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change conj (F.mode a y - F.mode a (flipCoord 1 y)) * u y = _
    rw [map_sub, sub_mul]
  have b1 := h.bessel u hu ⟨R, hR⟩
  have b2 := h.bessel _ hu' ⟨R, hR'⟩
  have hm : AEStronglyMeasurable
      (fun a => ‖∫ y, conj ((reflectedDifference F).mode a y) * u y‖ ^ 2) (reflectedDifference F).measure := by
    have : SFinite (volume : Measure Point) := inferInstance
    have h1 : AEStronglyMeasurable
        (fun q : ModeIndex × Point => conj ((reflectedDifference F).mode q.1 q.2) * u q.2)
        ((reflectedDifference F).measure.prod volume) :=
      (Complex.continuous_conj.measurable.comp
        (reflectedDifference F).measurable_mode).aestronglyMeasurable.mul
        hu.aestronglyMeasurable.comp_snd
    exact h1.integral_prod_right'.norm.pow 2
  refine ((b1.add b2).const_mul 2).mono' hm (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), hcoef]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  exact add_sq_le

/-- The extended modes form a regular family. -/
theorem oddWedgeModes_regular {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    (h : ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).Regular) :
    (oddWedgeModes β).Regular :=
  reflectedDifference_regular h fun a _ hx => wedgeFamily_zero hβ a hx

/-- The reversal of one of the two angular components. -/
private theorem flip_phase_first (x y : Point) (d : Fin 3 → ℝ) :
    frontPhase 0 0 (flipCoord 1 x) y ![d 0, -d 1, d 2] = frontPhase 0 0 x y d := by
  simp only [frontPhase, radialPart, angularPart, radialCosine, flipCoord_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq, Real.cos_zero,
    Real.sin_zero]
  simp

/-- The density with zero azimuths is odd in the first angular component. -/
private theorem flip_density_first (ν : ℝ) (d : Fin 3 → ℝ) :
    frontDensity ν 0 0 ![d 0, -d 1, d 2] = -frontDensity ν 0 0 d := by
  have heven (s : ℝ) : angularKernel ν (-s) = angularKernel ν s := by
    unfold angularKernel
    rw [mul_neg, Real.cos_neg]
  have hodd (η g : ℝ) : rayAzimuth 0 η (-g) = -rayAzimuth 0 η g := by
    have h : radialCosine η (-g) = radialCosine η g := by
      rw [radialCosine, radialCosine, neg_sq]
    rw [rayAzimuth, rayAzimuth, h, neg_div, Real.arctan_neg, zero_add, zero_add]
  simp only [frontDensity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hodd]
  set a := rayAzimuth 0 (d 0) (d 1)
  set b := rayAzimuth 0 (d 0) (d 2)
  rw [show -a - b = -(a + b) by ring, show -a + b = -(a - b) by ring, heven, heven, neg_sub]

/-- **The front kernel at a face is odd in the later point** for a cutoff that is even in the
first angular component. -/
theorem frontKernel_odd_first (ν : ℝ) {b : (Fin 3 → ℝ) → ℝ}
    (hb : ∀ d : Fin 3 → ℝ, b ![d 0, -d 1, d 2] = b d) (k : ℝ) (x y : Point) :
    frontKernel ν 0 0 b k (flipCoord 1 x) y = -frontKernel ν 0 0 b k x y := by
  let T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    { toFun := fun d => ![d 0, -d 1, d 2]
      invFun := fun d => ![d 0, -d 1, d 2]
      left_inv := fun d => by
        funext i
        fin_cases i <;> simp
      right_inv := fun d => by
        funext i
        fin_cases i <;> simp
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp <;> fun_prop }
  have hT : MeasurePreserving T := by
    have h := volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
      (f := fun i t => if i = 1 then -t else t) (fun i => by
        by_cases hi : i = 1
        · simp only [hi, if_true]
          exact Measure.measurePreserving_neg volume
        · simp only [hi, if_false]
          exact MeasurePreserving.id volume)
    have e : (T : (Fin 3 → ℝ) → Fin 3 → ℝ) = fun a i => if i = 1 then -a i else a i := by
      funext d i
      fin_cases i <;> simp [T]
    rwa [e]
  unfold frontKernel
  rw [← mul_neg, ← integral_neg]
  congr 1
  rw [← hT.integral_comp T.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have e : T d = ![d 0, -d 1, d 2] := rfl
  have e0 : radialCosine (d 0) (-d 1) = radialCosine (d 0) (d 1) := by
    rw [radialCosine, radialCosine, neg_sq]
  beta_reduce
  rw [e, flip_phase_first, flip_density_first, hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e0]
  push_cast
  ring

end HearingTetrahedra.Wave.RowEvaluation
