import HearingTetrahedra.Wave.PeriodicTrace.ChainTrace
import HearingTetrahedra.Wave.PeriodicTrace.ImageChain
import HearingTetrahedra.Wave.RowEvaluation.EdgePlacement
import HearingTetrahedra.Wave.RowEvaluation.GapOperator

/-!
# Doubling a local model across a face

A gap of a ray that runs in a face has a local model with that face as a mirror. Removing the
mirror gives the doubled model: the modes of the true model are the odd parts of the doubled
modes, restricted to the side of the tetrahedron and normalized by `√2`.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The modes `T` are those of the model with the mirror `S` on the side `H` whose double is the
family `F`. -/
structure Doubles (F T : GapModes) (S : Point → Point) (H : Set Point) : Prop where
  /-- The same spectral measure. -/
  measure : T.measure = F.measure
  /-- The same frequencies. -/
  frequency : T.frequency = F.frequency
  /-- The modes are the normalized odd parts on the side. -/
  mode : ∀ a x, T.mode a x =
    H.indicator (fun y => ((Real.sqrt 2)⁻¹ : ℂ) * (F.mode a y - F.mode a (S y))) x
  /-- The doubled family is symmetric under the mirror. -/
  flip : ∃ σ : ModeIndex ≃ᵐ ModeIndex, MeasurePreserving σ F.measure F.measure ∧
    (∀ a, F.frequency (σ a) = F.frequency a) ∧ ∀ a x, F.mode (σ a) x = F.mode a (S x)

/-- The reflection that changes the sign of the coordinate `i`. -/
def negCoord (i : Fin 3) : Point ≃ₗᵢ[ℝ] Point :=
  (ℝ ∙ (EuclideanSpace.single i 1 : Point))ᗮ.reflection

/-- The coordinates of the reflected point. -/
theorem negCoord_apply (i j : Fin 3) (p : Point) :
    negCoord i p j = if j = i then -p j else p j := by
  have h : negCoord i p = p - (2 * p i) • EuclideanSpace.single i 1 := by
    rw [negCoord, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_left, PiLp.norm_single]
    simp only [map_one, one_mul, norm_one, one_pow, div_one]
    module
  rw [h, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hj
  · rw [hj]
    ring
  · ring

/-- The reflection is an involution. -/
theorem negCoord_negCoord (i : Fin 3) (p : Point) : negCoord i (negCoord i p) = p :=
  Submodule.reflection_reflection _ p

/-- The plane wave with the frequency vector `ξ`. -/
private def plainWave (ξ p : Point) : ℂ := Complex.exp (Complex.I * ((⟪ξ, p⟫ : ℝ) : ℂ))

private theorem imageWave_plain (r : ℂ ≃ₗᵢ[ℝ] ℂ) (ξ p : Point) :
    imageWave r ξ p = plainWave ξ (spaceAction r p) := by
  unfold imageWave plainWave
  congr 3
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change _ = (r (planePart p)).re * ξ 0 + (r (planePart p)).im * ξ 1 + p 2 * ξ 2
  push_cast
  ring

/-- The normalization of the plane waves. -/
private def waveNorm : ℂ := (((Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)

private theorem freeMode_plain (a : ModeIndex) (p : Point) :
    freeMode a p = waveNorm * plainWave a.1 p := by
  rw [freeMode, imageWave_plain]
  have h : spaceAction (LinearIsometryEquiv.refl ℝ ℂ) = LinearIsometryEquiv.refl ℝ Point :=
    map_one spaceAction
  rw [h]
  rfl

private theorem spaceAction_rotation_zero (n : ℕ) [NeZero n] (p : Point) :
    spaceAction (DihedralPlane.action n (DihedralGroup.r 0)) p = p := by
  have h : (DihedralGroup.r 0 : DihedralGroup n) = 1 := rfl
  rw [h, map_one, map_one]
  rfl

private theorem spaceAction_parts (r : ℂ ≃ₗᵢ[ℝ] ℂ) (p q : Point)
    (h0 : (r (planePart p)).re = q 0) (h1 : (r (planePart p)).im = q 1) (h2 : p 2 = q 2) :
    spaceAction r p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem action_mirror (p : Point) :
    spaceAction (DihedralPlane.action 1 (DihedralGroup.sr 0)) p = negCoord 1 p := by
  have h : DihedralPlane.action 1 (DihedralGroup.sr 0) (planePart p) = conj (planePart p) := by
    change DihedralPlane.rotation 1 (-0) (Complex.conjLIE (planePart p)) = _
    rw [neg_zero, DihedralPlane.rotation, map_zero, Real.Angle.toCircle_zero, map_one]
    rfl
  apply spaceAction_parts
  all_goals (try rw [h]); all_goals simp [negCoord_apply, planePart]

private theorem action_mirror_two (p : Point) :
    spaceAction (DihedralPlane.action 2 (DihedralGroup.sr 0)) p = negCoord 1 p := by
  have h : DihedralPlane.action 2 (DihedralGroup.sr 0) (planePart p) = conj (planePart p) := by
    change DihedralPlane.rotation 2 (-0) (Complex.conjLIE (planePart p)) = _
    rw [neg_zero, DihedralPlane.rotation, map_zero, Real.Angle.toCircle_zero, map_one]
    rfl
  apply spaceAction_parts
  all_goals (try rw [h]); all_goals simp [negCoord_apply, planePart]

private theorem rotation_half (z : ℂ) : DihedralPlane.rotation 2 1 z = -z := by
  have h1 : DihedralPlane.angleHom 2 1 = ((Real.pi : ℝ) : Real.Angle) := by
    have h2 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by rw [Int.cast_one]
    rw [h2]
    refine (ZMod.lift_coe 2 _ 1).trans ?_
    change ((2 * Real.pi / ((2 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) : ℝ) : Real.Angle) = _
    congr 1
    push_cast
    ring
  rw [DihedralPlane.rotation, h1, _root_.rotation_apply, Real.Angle.toCircle_coe, Circle.coe_exp,
    Complex.exp_pi_mul_I, neg_one_mul]

private theorem action_turn (p : Point) :
    spaceAction (DihedralPlane.action 2 (DihedralGroup.r 1)) p = negCoord 0 (negCoord 1 p) := by
  have h : DihedralPlane.action 2 (DihedralGroup.r 1) (planePart p) = -planePart p :=
    rotation_half _
  apply spaceAction_parts
  all_goals (try rw [h]); all_goals simp [negCoord_apply, planePart]

private theorem action_other (p : Point) :
    spaceAction (DihedralPlane.action 2 (DihedralGroup.sr 1)) p = negCoord 0 p := by
  have h : DihedralPlane.action 2 (DihedralGroup.sr 1) (planePart p) = -conj (planePart p) := by
    change DihedralPlane.rotation 2 (-1) (Complex.conjLIE (planePart p)) = _
    have h1 : (-1 : ZMod 2) = 1 := by decide
    rw [h1, rotation_half]
    rfl
  apply spaceAction_parts
  all_goals (try rw [h]); all_goals simp [negCoord_apply, planePart]

/-- The upper half space of the standard coordinates. -/
private theorem mem_halfSpace (p : Point) :
    p ∈ wedgeSet (Real.pi / ((0 + 1 : ℕ) : ℝ)) ↔ 0 < p 1 := by
  change Complex.arg (planePart p) ∈ Ioo 0 (Real.pi / ((0 + 1 : ℕ) : ℝ)) ↔ 0 < p 1
  have h1 : (planePart p).im = p 1 := by simp [planePart]
  rw [zero_add, Nat.cast_one, div_one, ← h1]
  constructor
  · rintro ⟨ha, hb⟩
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mp ha.le) (fun h => ?_)
    rcases le_or_gt 0 (planePart p).re with hr | hr
    · exact ha.ne' (Complex.arg_eq_zero_iff.mpr ⟨hr, h.symm⟩)
    · exact hb.ne (Complex.arg_eq_pi_iff.mpr ⟨hr, h.symm⟩)
  · intro h
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun h2 => ?_),
      lt_of_le_of_ne (Complex.arg_le_pi _) (fun h2 => ?_)⟩
    · exact h.ne' (Complex.arg_eq_zero_iff.mp h2.symm).2
    · exact h.ne' (Complex.arg_eq_pi_iff.mp h2).2

/-- The quadrant of the standard coordinates. -/
private theorem mem_quadrant (p : Point) :
    p ∈ wedgeSet (Real.pi / ((1 + 1 : ℕ) : ℝ)) ↔ 0 < p 0 ∧ 0 < p 1 := by
  have h2 : Real.pi / ((1 + 1 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
  rw [h2, mem_wedgeSet ⟨by positivity, by linarith [Real.pi_pos]⟩, Real.sin_pi_div_two,
    Real.cos_pi_div_two, one_mul, zero_mul, sub_zero, and_comm]

/-- The chamber of the half space model. -/
theorem mem_chamber_half (p : Point) : p ∈ (WaveModel.image 0).images.chamber ↔ 0 < p 1 :=
  mem_halfSpace p

/-- The half space modes in standard coordinates. -/
private theorem imageMode_zero (a : ModeIndex) (p : Point) : imageMode 0 a p =
    {q : Point | 0 < q 1}.indicator (fun q => ((Real.sqrt 2)⁻¹ : ℂ) * waveNorm *
      (plainWave a.1 q - plainWave a.1 (negCoord 1 q))) p := by
  have hu : (Finset.univ : Finset (DihedralGroup (0 + 1))) =
      {DihedralGroup.r 0, DihedralGroup.sr 0} := by decide
  rw [imageMode]
  by_cases hp : 0 < p 1
  · rw [indicator_of_mem ((mem_halfSpace p).mpr hp), indicator_of_mem (show p ∈ _ from hp), hu,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have s1 : dihedralSign (0 + 1) (DihedralGroup.r 0) = 1 := rfl
    have s2 : dihedralSign (0 + 1) (DihedralGroup.sr 0) = -1 := rfl
    have h1 : (((Real.sqrt (2 * ((0 + 1 : ℕ) : ℝ)) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt 2)⁻¹ : ℂ) * waveNorm := by
      rw [waveNorm]
      norm_num [mul_comm]
    rw [s1, s2, imageWave_plain, imageWave_plain, spaceAction_rotation_zero, action_mirror]
    push_cast at h1 ⊢
    rw [h1]
    ring
  · rw [indicator_of_notMem (fun h => hp ((mem_halfSpace p).mp h)),
      indicator_of_notMem (show p ∉ _ from hp)]

/-- The quadrant modes in standard coordinates. -/
private theorem imageMode_one (a : ModeIndex) (p : Point) : imageMode 1 a p =
    {q : Point | 0 < q 0 ∧ 0 < q 1}.indicator (fun q => (1 / 2 : ℂ) * waveNorm *
      (plainWave a.1 q - plainWave a.1 (negCoord 1 q) - plainWave a.1 (negCoord 0 q) +
        plainWave a.1 (negCoord 0 (negCoord 1 q)))) p := by
  have hu : (Finset.univ : Finset (DihedralGroup (1 + 1))) =
      {DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 1} := by decide
  rw [imageMode]
  by_cases hp : 0 < p 0 ∧ 0 < p 1
  · rw [indicator_of_mem ((mem_quadrant p).mpr hp), indicator_of_mem (show p ∈ _ from hp), hu,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have s1 : dihedralSign (1 + 1) (DihedralGroup.r 0) = 1 := rfl
    have s2 : dihedralSign (1 + 1) (DihedralGroup.r 1) = 1 := rfl
    have s3 : dihedralSign (1 + 1) (DihedralGroup.sr 0) = -1 := rfl
    have s4 : dihedralSign (1 + 1) (DihedralGroup.sr 1) = -1 := rfl
    have h1 : (((Real.sqrt (2 * ((1 + 1 : ℕ) : ℝ)) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℝ) : ℂ) =
        (1 / 2 : ℂ) * waveNorm := by
      have h4 : Real.sqrt (2 * ((1 + 1 : ℕ) : ℝ)) = 2 := by
        rw [show (2 : ℝ) * ((1 + 1 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
      rw [h4, waveNorm, mul_inv]
      push_cast
      ring
    have e0 : spaceAction (DihedralPlane.action (1 + 1) (DihedralGroup.r 0)) p = p :=
      spaceAction_rotation_zero _ p
    have e1 : spaceAction (DihedralPlane.action (1 + 1) (DihedralGroup.r 1)) p =
        negCoord 0 (negCoord 1 p) := action_turn p
    have e2 : spaceAction (DihedralPlane.action (1 + 1) (DihedralGroup.sr 0)) p =
        negCoord 1 p := action_mirror_two p
    have e3 : spaceAction (DihedralPlane.action (1 + 1) (DihedralGroup.sr 1)) p =
        negCoord 0 p := action_other p
    rw [s1, s2, s3, s4, imageWave_plain, imageWave_plain, imageWave_plain, imageWave_plain,
      e0, e1, e2, e3]
    push_cast at h1 ⊢
    rw [h1]
    ring
  · rw [indicator_of_notMem (fun h => hp ((mem_quadrant p).mp h)),
      indicator_of_notMem (show p ∉ _ from hp)]

/-- The mirror element of the group of the half space. -/
def mirrorElement : (WaveModel.image 0).images.Element :=
  (DihedralGroup.sr 0 : DihedralGroup (0 + 1))

/-- The mirror element has sign `-1`. -/
theorem sign_mirrorElement : imageSign (WaveModel.image 0).images mirrorElement = -1 := by
  change ((((-1 : ℤˣ)) : ℤ) : ℂ) = -1
  simp

/-- The mirror element acts by changing the sign of the second coordinate. -/
theorem action_mirrorElement (p : Point) :
    (WaveModel.image 0).images.action mirrorElement p = negCoord 1 p :=
  action_mirror p

/-- Every other element of the group of the half space acts trivially. -/
theorem action_of_ne_mirrorElement {g : (WaveModel.image 0).images.Element}
    (hg : g ≠ mirrorElement) (p : Point) : (WaveModel.image 0).images.action g p = p := by
  have h : g = (1 : DihedralGroup (0 + 1)) := by
    have all : ∀ h : DihedralGroup (0 + 1), h ≠ DihedralGroup.sr 0 → h = 1 := by decide
    exact all g hg
  have h2 : (WaveModel.image 0).images.action g = 1 := by
    rw [h]
    exact map_one (spaceAction.comp (DihedralPlane.action (0 + 1)))
  rw [h2]
  rfl

/-- The frequency vectors are reflected. -/
private def flipIndex (i : Fin 3) : ModeIndex ≃ᵐ ModeIndex :=
  (negCoord i).toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℕ)

private theorem flipIndex_preserves (i : Fin 3) :
    MeasurePreserving (flipIndex i) planeMeasure planeMeasure :=
  (negCoord i).measurePreserving.prod (MeasurePreserving.id _)

private theorem plainWave_flip (i : Fin 3) (ξ p : Point) :
    plainWave (negCoord i ξ) p = plainWave ξ (negCoord i p) := by
  unfold plainWave
  have h := (negCoord i).inner_map_map ξ (negCoord i p)
  rw [negCoord_negCoord] at h
  rw [h]

/-- **Doubling a half space.** Free space is the double of the half space. -/
theorem doubles_free (e : Point ≃ᵃⁱ[ℝ] Point) {S : Point → Point} {H : Set Point}
    (hS : ∀ x, e (S x) = negCoord 1 (e x)) (hH : ∀ x, x ∈ H ↔ 0 < e x 1) :
    Doubles (WaveModel.free.modes e) ((WaveModel.image 0).modes e) S H := by
  refine ⟨rfl, rfl, fun a x => ?_, flipIndex 1, flipIndex_preserves 1, fun a => ?_,
    fun a x => ?_⟩
  · change imageMode 0 a (e x) = H.indicator (fun y => ((Real.sqrt 2)⁻¹ : ℂ) *
      (freeMode a (e y) - freeMode a (e (S y)))) x
    rw [imageMode_zero]
    by_cases hx : 0 < e x 1
    · rw [indicator_of_mem (show e x ∈ {q : Point | 0 < q 1} from hx),
        indicator_of_mem ((hH x).mpr hx), hS, freeMode_plain, freeMode_plain]
      ring
    · rw [indicator_of_notMem (show e x ∉ {q : Point | 0 < q 1} from hx),
        indicator_of_notMem (fun h => hx ((hH x).mp h))]
  · exact (negCoord 1).norm_map a.1
  · change freeMode (negCoord 1 a.1, a.2) (e x) = freeMode a (e (S x))
    rw [freeMode_plain, freeMode_plain, plainWave_flip, hS]

/-- **Doubling a right angle.** The half space is the double of the quadrant. -/
theorem doubles_half (e : Point ≃ᵃⁱ[ℝ] Point) {S : Point → Point} {H : Set Point}
    (hS : ∀ x, e (S x) = negCoord 0 (e x)) (hH : ∀ x, x ∈ H ↔ 0 < e x 0) :
    Doubles ((WaveModel.image 0).modes e) ((WaveModel.image 1).modes e) S H := by
  have keep (p : Point) : negCoord 0 p 1 = p 1 := by
    rw [negCoord_apply, if_neg (by decide)]
  have comm (p : Point) : negCoord 1 (negCoord 0 p) = negCoord 0 (negCoord 1 p) := by
    ext j
    simp only [negCoord_apply]
    split_ifs <;> rfl
  refine ⟨rfl, rfl, fun a x => ?_, flipIndex 0, flipIndex_preserves 0, fun a => ?_,
    fun a x => ?_⟩
  · change imageMode 1 a (e x) = H.indicator (fun y => ((Real.sqrt 2)⁻¹ : ℂ) *
      (imageMode 0 a (e y) - imageMode 0 a (e (S y)))) x
    rw [imageMode_one]
    by_cases hx : 0 < e x 0
    · rw [indicator_of_mem ((hH x).mpr hx), hS, imageMode_zero, imageMode_zero]
      by_cases hy : 0 < e x 1
      · rw [indicator_of_mem (show e x ∈ {q : Point | 0 < q 0 ∧ 0 < q 1} from ⟨hx, hy⟩),
          indicator_of_mem (show e x ∈ {q : Point | 0 < q 1} from hy),
          indicator_of_mem (show negCoord 0 (e x) ∈ {q : Point | 0 < q 1} by
            rwa [mem_ofPred_eq, keep]), comm]
        have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, one_div]
          norm_num
        linear_combination (-(waveNorm * (plainWave a.1 (e x) - plainWave a.1 (negCoord 1 (e x)) -
          plainWave a.1 (negCoord 0 (e x)) +
            plainWave a.1 (negCoord 0 (negCoord 1 (e x)))))) * h2
      · rw [indicator_of_notMem (show e x ∉ {q : Point | 0 < q 0 ∧ 0 < q 1} from
            fun h => hy h.2), indicator_of_notMem (show e x ∉ {q : Point | 0 < q 1} from hy),
          indicator_of_notMem (show negCoord 0 (e x) ∉ {q : Point | 0 < q 1} by
            rwa [mem_ofPred_eq, keep]), sub_zero, mul_zero]
    · rw [indicator_of_notMem (show e x ∉ {q : Point | 0 < q 0 ∧ 0 < q 1} from fun h => hx h.1),
        indicator_of_notMem (fun h => hx ((hH x).mp h))]
  · exact (negCoord 0).norm_map a.1
  · change imageMode 0 (negCoord 0 a.1, a.2) (e x) = imageMode 0 a (e (S x))
    rw [imageMode_zero, imageMode_zero, hS]
    by_cases hy : 0 < e x 1
    · rw [indicator_of_mem (show e x ∈ {q : Point | 0 < q 1} from hy),
        indicator_of_mem (show negCoord 0 (e x) ∈ {q : Point | 0 < q 1} by
          rwa [mem_ofPred_eq, keep])]
      simp only [plainWave_flip, comm]
    · rw [indicator_of_notMem (show e x ∉ {q : Point | 0 < q 1} from hy),
        indicator_of_notMem (show negCoord 0 (e x) ∉ {q : Point | 0 < q 1} by
          rwa [mem_ofPred_eq, keep])]

/-- **Reindexing the modes of the gaps.** A change of the spectral variable in every gap that
keeps the measure and the frequency, up to factors of modulus one, does not change the trace. -/
theorem chainTrace_reindex {m : ℕ} (F G : Fin (m + 1) → GapModes)
    (τ : Fin (m + 1) → ModeIndex ≃ᵐ ModeIndex) (z : Fin (m + 1) → ModeIndex → ℂ)
    (hτ : ∀ j, MeasurePreserving (τ j) (G j).measure (F j).measure)
    (hf : ∀ j a, (G j).frequency a = (F j).frequency (τ j a))
    (hm : ∀ j a x, (G j).mode a x = z j a * (F j).mode (τ j a) x)
    (hz : ∀ j a, ‖z j a‖ = 1) (w : MarkedPoint m → ℂ) (k : ℝ) :
    chainTrace G w k = chainTrace F w k := by
  have hp : MeasurePreserving (MeasurableEquiv.piCongrRight τ) (chainMeasure G)
      (chainMeasure F) :=
    measurePreserving_pi (fun j => (G j).measure) (fun j => (F j).measure) hτ
  have hsq (j) (a : ModeIndex) : z j a * conj (z j a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  unfold chainTrace signedTrace
  rw [← hp.integral_comp (MeasurableEquiv.piCongrRight τ).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  change chainMode G w (signedFrequency G ∅ k n) n =
    chainMode F w (signedFrequency F ∅ k (fun j => τ j (n j))) (fun j => τ j (n j))
  have hl : signedFrequency G ∅ k n = signedFrequency F ∅ k (fun j => τ j (n j)) := by
    funext j
    simp only [signedFrequency, Finset.notMem_empty, if_false, hf]
  have hk (x : Fin (m + 1) → Point) :
      chainKernel G n x = chainKernel F (fun j => τ j (n j)) x := by
    unfold chainKernel
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hm, hm, map_mul]
    linear_combination ((F j).mode (τ j (n j)) (x (j + 1)) *
      conj ((F j).mode (τ j (n j)) (x j))) * hsq j (n j)
  unfold chainMode
  simp only [hl, hk]

/-- **A free gap may be placed anywhere.** The free modes placed by an isometry are the free modes
in another spectral variable, up to factors of modulus one. -/
theorem free_placement (e : Point ≃ᵃⁱ[ℝ] Point) :
    ∃ (τ : ModeIndex ≃ᵐ ModeIndex) (z : ModeIndex → ℂ),
      MeasurePreserving τ (WaveModel.free.modes e).measure
        (WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point)).measure ∧
      (∀ a, (WaveModel.free.modes e).frequency a =
        (WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point)).frequency (τ a)) ∧
      (∀ a x, (WaveModel.free.modes e).mode a x =
        z a * (WaveModel.free.modes (AffineIsometryEquiv.refl ℝ Point)).mode (τ a) x) ∧
      ∀ a, ‖z a‖ = 1 := by
  let R := e.linearIsometryEquiv.symm
  refine ⟨R.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℕ),
    fun a => plainWave a.1 (e 0), R.measurePreserving.prod (MeasurePreserving.id _),
    fun a => (R.norm_map a.1).symm, fun a x => ?_, fun a => ?_⟩
  · change freeMode a (e x) = plainWave a.1 (e 0) * freeMode (R a.1, a.2) x
    have h1 : e x = e.linearIsometryEquiv x + e 0 := by
      simpa using e.map_vadd 0 x
    have h2 : ⟪a.1, e.linearIsometryEquiv x⟫ = ⟪R a.1, x⟫ := by
      rw [← e.linearIsometryEquiv.inner_map_map (R a.1), LinearIsometryEquiv.apply_symm_apply]
    have h3 : plainWave a.1 (e x) = plainWave a.1 (e 0) * plainWave (R a.1) x := by
      unfold plainWave
      rw [h1, inner_add_right, h2, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [freeMode_plain, freeMode_plain, h3]
    ring
  · exact Complex.norm_exp_I_mul_ofReal _

end HearingTetrahedra.Wave.RowEvaluation
