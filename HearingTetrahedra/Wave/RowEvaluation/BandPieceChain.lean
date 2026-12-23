import HearingTetrahedra.Wave.ImageEvaluation.FreeChainDecay
import HearingTetrahedra.Wave.RowEvaluation.BandPieceStatement

/-!
# Chains of free waves: linearity and change of the positions

The chain is linear in the weight. Moving every mark by an isometry changes the motions of the gaps.
In the unfolded positions all motions are trivial except the last one, which is the product.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ}

/-- The position integral of a chain at fixed covectors. -/
def chainPosition (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ)
    (k : ℝ) (ξ : Fin (m + 1) → Point) : ℂ :=
  ∫ x : Fin (m + 1) → Point,
    (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector M x j)) *
      delayTransform w (fun j => k - ‖ξ j‖) x

/-- A plane wave has modulus one. -/
theorem norm_spaceWave (ξ x : Point) : ‖planeWave ξ x‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The displacement in a gap is continuous. -/
theorem continuous_chainGap (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (j : Fin (m + 1)) :
    Continuous fun x : Fin (m + 1) → Point => gapVector M x j := by
  have h1 (i : Fin (m + 1)) : Continuous fun x : Fin (m + 1) → Point => x i := continuous_apply i
  exact ((M j).continuous.comp (h1 (j + 1))).sub (h1 j)

/-- The integrand of the position integral is continuous. -/
theorem continuous_chainIntegrand (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    Continuous fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (q.1 j) (gapVector M q.2 j)) *
        delayTransform w (fun j => k - ‖q.1 j‖) q.2 := by
  refine (continuous_finsetProd _ fun j _ => continuous_const.mul ?_).mul ?_
  · have h1 : Continuous fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        gapVector M q.2 j := (continuous_chainGap M j).comp continuous_snd
    unfold planeWave
    fun_prop
  · exact (continuous_delayTransform h).comp (by fun_prop :
      Continuous fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        ((fun j => k - ‖q.1 j‖ : Fin (m + 1) → ℝ), q.2))

/-- The position integral decays in the distance of the covectors to the frequency. -/
theorem exists_chainPosition_bound (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (ξ : Fin (m + 1) → Point),
      ‖chainPosition M w k ξ‖ ≤ C * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ P)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h P
  obtain ⟨R, _, hR⟩ := h.exists_box
  let A : ℝ := ∏ _j : Fin (m + 1), ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hbox : volume (positionBox m R) < ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Point) R).measure_lt_top
  refine ⟨A * C * volume.real (positionBox m R), by positivity, fun k ξ => ?_⟩
  have hz : ∀ x ∉ positionBox m R,
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector M x j)) *
        delayTransform w (fun j => k - ‖ξ j‖) x = 0 := fun x hx => by
    rw [delayTransform_eq_zero hR _ hx, mul_zero]
  rw [chainPosition, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const hbox
    (C := A * (C * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ P)⁻¹)) fun x _ => ?_).trans (le_of_eq ?_)
  · rw [norm_mul, norm_prod]
    refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)) (hb _ x) (norm_nonneg _) hA
    rw [norm_mul, norm_spaceWave, mul_one]
  · ring

/-- The position integral is measurable. -/
theorem stronglyMeasurable_chainPosition (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    StronglyMeasurable (chainPosition M w k) := by
  have h1 : StronglyMeasurable fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (q.1 j) (gapVector M q.2 j)) *
        delayTransform w (fun j => k - ‖q.1 j‖) q.2 :=
    (continuous_chainIntegrand M h k).stronglyMeasurable
  exact h1.integral_prod_right'

/-- The product of the decaying weights is integrable. -/
theorem integrable_chainWeights (m : ℕ) : Integrable fun ξ : Fin (m + 1) → Point =>
    ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ :=
  Integrable.fintype_prod fun _ : Fin (m + 1) => integrable_sixth_decay

/-- The weights centered at the frequency are bounded by weights centered at zero. -/
theorem chainWeights_le (k : ℝ) (ξ : Fin (m + 1) → Point) :
    ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ ≤
      (8 * (1 + k ^ 2) ^ 3) ^ (m + 1) * ∏ j, ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹ := by
  calc _ ≤ ∏ j, (8 * (1 + k ^ 2) ^ 3 * ((1 + ‖ξ j‖ ^ 2) ^ 3)⁻¹) :=
        Finset.prod_le_prod (fun j _ => by positivity) fun j _ => shifted_weight_le k ‖ξ j‖
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The position integral is integrable in the covectors. -/
theorem integrable_chainPosition (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) : Integrable (chainPosition M w k) := by
  obtain ⟨C, hC, hb⟩ := exists_chainPosition_bound M h 3
  refine ((integrable_chainWeights m).const_mul (C * (8 * (1 + k ^ 2) ^ 3) ^ (m + 1))).mono'
    (stronglyMeasurable_chainPosition M h k).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  refine (hb k ξ).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (chainWeights_le k ξ) hC

/-- The chain is the integral of the position integral. -/
theorem freeChain_eq_position (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ)
    (k : ℝ) : freeChain M w k = (1 / (2 * Real.pi) : ℂ) * ∫ ξ, chainPosition M w k ξ := rfl

/-- The sum of two joint weights is a joint weight. -/
theorem jointTest_add {w w' : MarkedPoint m → ℂ} (h : JointTest w) (h' : JointTest w') :
    JointTest fun z => w z + w' z := ⟨h.1.add h'.1, h.2.add h'.2⟩

/-- A multiple of a joint weight is a joint weight. -/
theorem jointTest_const_mul (c : ℂ) {w : MarkedPoint m → ℂ} (h : JointTest w) :
    JointTest fun z => c * w z := ⟨contDiff_const.mul h.1, h.2.mul_left⟩

/-- A finite sum of joint weights is a joint weight. -/
theorem jointTest_sum {ι : Type*} (s : Finset ι) {w : ι → MarkedPoint m → ℂ}
    (h : ∀ i ∈ s, JointTest (w i)) : JointTest fun z => ∑ i ∈ s, w i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact jointTest_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The chain is homogeneous in the weight. -/
theorem freeChain_const_mul (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (c : ℂ)
    (w : MarkedPoint m → ℂ) (k : ℝ) :
    freeChain M (fun z => c * w z) k = c * freeChain M w k := by
  have h1 (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) :
      delayTransform (fun z => c * w z) l x = c * delayTransform w l x := by
    simp only [delayTransform, mul_assoc]
    exact integral_const_mul _ _
  have h2 (ξ : Fin (m + 1) → Point) : chainPosition M (fun z => c * w z) k ξ =
      c * chainPosition M w k ξ := by
    simp only [chainPosition, h1, mul_left_comm _ c]
    exact integral_const_mul _ _
  simp only [freeChain_eq_position, h2]
  rw [integral_const_mul]
  ring

/-- The delay transform has compact support in the positions. -/
theorem compact_delayTransform {w : MarkedPoint m → ℂ} (h : JointTest w) (l : Fin (m + 1) → ℝ) :
    HasCompactSupport (delayTransform w l) := by
  obtain ⟨R, _, hR⟩ := h.exists_box
  have hK : IsCompact (positionBox m R) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact HasCompactSupport.intro hK fun x hx => delayTransform_eq_zero hR l hx

/-- The integrand of the position integral is integrable. -/
theorem integrable_chainIntegrand (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) (ξ : Fin (m + 1) → Point) :
    Integrable fun x : Fin (m + 1) → Point =>
      (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector M x j)) *
        delayTransform w (fun j => k - ‖ξ j‖) x := by
  have h1 := (continuous_chainIntegrand M h k).comp (Continuous.prodMk_right ξ)
  have h2 := compact_delayTransform h fun j => k - ‖ξ j‖
  exact h1.integrable_of_hasCompactSupport h2.mul_left

/-- The chain is additive in the weight. -/
theorem freeChain_add (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w w' : MarkedPoint m → ℂ}
    (h : JointTest w) (h' : JointTest w') (k : ℝ) :
    freeChain M (fun z => w z + w' z) k = freeChain M w k + freeChain M w' k := by
  have h1 (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) :
      delayTransform (fun z => w z + w' z) l x = delayTransform w l x + delayTransform w' l x := by
    simp only [delayTransform, add_mul]
    exact integral_add (integrable_delay h l x) (integrable_delay h' l x)
  have h2 (ξ : Fin (m + 1) → Point) : chainPosition M (fun z => w z + w' z) k ξ =
      chainPosition M w k ξ + chainPosition M w' k ξ := by
    simp only [chainPosition, h1, mul_add]
    exact integral_add (integrable_chainIntegrand M h k ξ) (integrable_chainIntegrand M h' k ξ)
  simp only [freeChain_eq_position, h2]
  rw [integral_add (integrable_chainPosition M h k) (integrable_chainPosition M h' k), mul_add]

/-- The chain of a finite sum of weights. -/
theorem freeChain_sum (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {ι : Type*} (s : Finset ι)
    {w : ι → MarkedPoint m → ℂ} (h : ∀ i ∈ s, JointTest (w i)) (k : ℝ) :
    freeChain M (fun z => ∑ i ∈ s, w i z) k = ∑ i ∈ s, freeChain M (w i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := freeChain_const_mul M 0 (fun _ => 0) k
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [freeChain_add M (h i (Finset.mem_insert_self i s))
      (jointTest_sum s fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- Moving the marks by isometries preserves volume. -/
theorem measurePreserving_moves (C : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    MeasurePreserving (fun x : Fin (m + 1) → Point => fun j => C j (x j)) :=
  volume_preserving_pi fun j => by
    have h1 : (C j : Point → Point) = fun x => (C j).linearIsometryEquiv x + C j 0 := by
      funext x
      simpa using (C j).map_vadd 0 x
    rw [h1]
    exact (measurePreserving_add_right (volume : Measure Point) (C j 0)).comp
      (C j).linearIsometryEquiv.measurePreserving

/-- **Change of the positions.** If the marks are moved by the isometries `C`, the motions of the
gaps are conjugated. -/
theorem freeChain_move {M M' C : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (h : ∀ j x, M j (C (j + 1) x) = C j (M' j x)) (w : MarkedPoint m → ℂ) (k : ℝ) :
    freeChain M w k = freeChain M' (fun z => w (fun j => C j (z.1 j), z.2)) k := by
  have hgap (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
      gapVector M (fun j => C j (x j)) j = (C j).linearIsometryEquiv (gapVector M' x j) := by
    simp only [gapVector]
    rw [h]
    exact ((C j).map_vsub _ _).symm
  let A : (Fin (m + 1) → Point) → Fin (m + 1) → Point :=
    fun ξ j => (C j).linearIsometryEquiv (ξ j)
  have hA : MeasurePreserving A :=
    volume_preserving_pi fun j => (C j).linearIsometryEquiv.measurePreserving
  have hAe : MeasurableEmbedding A := by
    refine (Homeomorph.piCongrRight fun j =>
      (C j).linearIsometryEquiv.toHomeomorph).measurableEmbedding
  have hCe : MeasurableEmbedding fun x : Fin (m + 1) → Point => fun j => C j (x j) :=
    (Homeomorph.piCongrRight fun j => (C j).toHomeomorph).measurableEmbedding
  have hpos (ξ : Fin (m + 1) → Point) : chainPosition M w k (A ξ) =
      chainPosition M' (fun z => w (fun j => C j (z.1 j), z.2)) k ξ := by
    simp only [chainPosition]
    rw [← (measurePreserving_moves C).integral_comp hCe]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    simp only [hgap, A, planeWave, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]
    rfl
  simp only [freeChain_eq_position]
  rw [← hA.integral_comp hAe]
  simp only [hpos]

/-- The motions of a chain in unfolded positions: only the last gap has a motion. -/
def closedMotions (m : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) (j : Fin (m + 1)) : Point ≃ᵃⁱ[ℝ] Point :=
  if j = Fin.last m then G else AffineIsometryEquiv.refl ℝ Point

/-- The motion of the last gap. -/
theorem closedMotions_last (m : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) :
    closedMotions m G (Fin.last m) = G := if_pos rfl

/-- The motions of the other gaps. -/
theorem closedMotions_castSucc (m : ℕ) (G : Point ≃ᵃⁱ[ℝ] Point) (j : Fin m) :
    closedMotions m G j.castSucc = AffineIsometryEquiv.refl ℝ Point :=
  if_neg (Fin.castSucc_lt_last j).ne

/-- The unfolding motion of the first mark is trivial. -/
theorem unfoldMotion_zero (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    unfoldMotion M 0 = AffineIsometryEquiv.refl ℝ Point := rfl

/-- The unfolding motion of the next mark. -/
theorem unfoldMotion_succ (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (j : Fin m) :
    unfoldMotion M j.succ = (M j.castSucc).trans (unfoldMotion M j.castSucc) := by
  rw [unfoldMotion, Fin.induction_succ]
  rfl

/-- **Unfolding.** The chain in unfolded positions depends only on the product of the motions. -/
theorem freeChain_unfold (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ) (k : ℝ) :
    freeChain M w k = freeChain (closedMotions m (closingMotion M)) (unfoldWeight M w) k := by
  refine freeChain_move (C := fun j => (unfoldMotion M j).symm) (fun j x => ?_) w k
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [closedMotions_last, Fin.last_add_one, unfoldMotion_zero]
    refine (unfoldMotion M (Fin.last m)).injective ?_
    rw [AffineIsometryEquiv.apply_symm_apply]
    rfl
  · rw [closedMotions_castSucc, Fin.coeSucc_eq_succ, unfoldMotion_succ]
    refine (unfoldMotion M j.castSucc).injective ?_
    rw [AffineIsometryEquiv.apply_symm_apply]
    exact ((M j.castSucc).trans (unfoldMotion M j.castSucc)).apply_symm_apply x

/-- A joint weight with moved marks is a joint weight. -/
theorem jointTest_move {w : MarkedPoint m → ℂ} (h : JointTest w)
    (C : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    JointTest fun z => w (fun j => C j (z.1 j), z.2) := by
  have hC (j : Fin (m + 1)) : ContDiff ℝ ∞ (C j) := by
    have h2 : (C j : Point → Point) = fun x => (C j).linearIsometryEquiv x + C j 0 := by
      funext x
      simpa using (C j).map_vadd 0 x
    rw [h2]
    exact ((C j).linearIsometryEquiv.toContinuousLinearEquiv.contDiff).add contDiff_const
  have h1 : ContDiff ℝ ∞ fun z : MarkedPoint m => ((fun j => C j (z.1 j), z.2) : MarkedPoint m) :=
    (contDiff_pi.mpr fun j => (hC j).comp (by fun_prop)).prodMk contDiff_snd
  refine ⟨h.1.comp h1, h.2.comp_homeomorph
    ((Homeomorph.piCongrRight fun j => (C j).toHomeomorph).prodCongr (Homeomorph.refl _))⟩

/-- The unfolded weight is a joint weight. -/
theorem jointTest_unfoldWeight {w : MarkedPoint m → ℂ} (h : JointTest w)
    (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) : JointTest (unfoldWeight M w) :=
  jointTest_move h fun j => (unfoldMotion M j).symm

end HearingTetrahedra.Wave.RowEvaluation
