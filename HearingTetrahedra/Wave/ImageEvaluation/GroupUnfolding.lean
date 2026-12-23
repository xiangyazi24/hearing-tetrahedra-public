import HearingTetrahedra.Wave.ImageEvaluation.GroupGap

/-!
# Unfolding of chains of signed groups

If the waves of every gap of a chain are the odd waves of a finite group of isometries, the trace
of the chain is a finite signed sum of plane wave integrals, one for each choice of a group element
in every gap. The groups may contain the reflection in a plane orthogonal to the edge of a wedge.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}
variable (I : Fin (m + 1) → ImageGroup) (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)

private theorem norm_planeWave (ξ x : Point) : ‖planeWave ξ x‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem planeWave_sub (ξ x y : Point) :
    planeWave ξ x * conj (planeWave ξ y) = planeWave ξ (x - y) := by
  rw [planeWave, planeWave, planeWave, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, inner_sub_right]
  congr 1
  push_cast
  ring

/-- The term of the chain kernel with one pair of group elements in each gap. -/
private def pairTerm (p : ∀ j, (I j).Element × (I j).Element)
    (ξ x : Fin (m + 1) → Point) : ℂ :=
  chamberCut I e x * ∏ j, (((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ *
    (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
    ((((I j).sign (p j).1 : ℤˣ) : ℤ) : ℂ) * ((((I j).sign (p j).2 : ℤˣ) : ℤ) : ℂ) *
      planeWave (ξ j) ((I j).action (p j).1 (e j (x (j + 1))) - (I j).action (p j).2 (e j (x j))))

private theorem constant_sq (c : ℕ) :
    ((Real.sqrt c * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
      ((Real.sqrt c * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) =
      ((c : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ := by
  have h1 : (Real.sqrt c : ℝ) * Real.sqrt c = c := Real.mul_self_sqrt (Nat.cast_nonneg c)
  have h2 : (Real.sqrt (2 * Real.pi)) ^ 3 * (Real.sqrt (2 * Real.pi)) ^ 3 = (2 * Real.pi) ^ 3 := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  rw [← mul_inv, ← mul_inv]
  congr 1
  rw [← h2]
  nth_rewrite 3 [← h1]
  push_cast
  ring

private theorem gap_expand (I : ImageGroup) (ξ x y : Point) :
    groupMode I ξ y * conj (groupMode I ξ x) =
      (I.chamber.indicator 1 y * I.chamber.indicator 1 x) *
        ∑ p : I.Element × I.Element, ((Fintype.card I.Element : ℝ) : ℂ)⁻¹ *
          (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
          (((I.sign p.1 : ℤˣ) : ℤ) : ℂ) * (((I.sign p.2 : ℤˣ) : ℤ) : ℂ) *
            planeWave ξ (I.action p.1 y - I.action p.2 x) := by
  by_cases hy : y ∈ I.chamber
  · by_cases hx : x ∈ I.chamber
    · rw [groupMode, indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem hx, map_mul, map_sum, Pi.one_apply, Pi.one_apply, one_mul, one_mul,
        mul_mul_mul_comm, Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
      have hc : conj ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) =
          ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) := by
        rw [map_inv₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
      rw [hc, constant_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, ← planeWave_sub, map_intCast]
      ring
    · simp [groupMode, indicator_of_notMem hx]
  · simp [groupMode, indicator_of_notMem hy]

private theorem kernel_expand (ξ x : Fin (m + 1) → Point) :
    chainKernel (fun j => placedGap (I j) (e j)) (fun j => (ξ j, 0)) x =
      ∑ p : ∀ j, (I j).Element × (I j).Element, pairTerm I e p ξ x := by
  classical
  have h (j : Fin (m + 1)) : (placedGap (I j) (e j)).mode (ξ j, 0) (x (j + 1)) *
      conj ((placedGap (I j) (e j)).mode (ξ j, 0) (x j)) =
      groupMode (I j) (ξ j) (e j (x (j + 1))) * conj (groupMode (I j) (ξ j) (e j (x j))) := rfl
  simp only [chainKernel, h, gap_expand, Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp only [pairTerm, chamberCut, Finset.prod_mul_distrib, Finset.mul_sum, Fintype.piFinset_univ]

private theorem sign_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private theorem cut_norm (x : Fin (m + 1) → Point) : ‖chamberCut I e x‖ ≤ 1 := by
  rw [chamberCut, norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
  have h (y : Point) : ‖(I j).chamber.indicator (1 : Point → ℂ) y‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans (by simp)
  rw [norm_mul]
  exact mul_le_one₀ (h _) (norm_nonneg _) (h _)

private theorem pairTerm_bound (p : ∀ j, (I j).Element × (I j).Element)
    (ξ x : Fin (m + 1) → Point) : ‖pairTerm I e p ξ x‖ ≤
      ∏ j, ‖((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖ := by
  rw [pairTerm, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (cut_norm I e x)).trans ?_
  rw [norm_prod]
  refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_planeWave, sign_norm, sign_norm]
  ring

private theorem continuous_wave : Continuous fun q : Point × Point => planeWave q.1 q.2 := by
  unfold planeWave
  fun_prop

private theorem mark_measurable (i j : Fin (m + 1)) : Measurable
    fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => e j (q.2 i) := by
  have h : Measurable fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => q.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact (e j).continuous.measurable.comp h

private theorem cut_measurable : Measurable
    fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => chamberCut I e q.2 := by
  have hc (i j : Fin (m + 1)) : Measurable
      fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        (I j).chamber.indicator (1 : Point → ℂ) (e j (q.2 i)) :=
    (measurable_one.indicator (I j).measurable).comp (mark_measurable e i j)
  unfold chamberCut
  exact Finset.measurable_fun_prod _ fun j _ => (hc (j + 1) j).mul (hc j j)

private theorem continuous_moved (i j : Fin (m + 1)) (r : Point ≃ₗᵢ[ℝ] Point) : Continuous
    fun z : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => r (e j (z.2 i)) := by
  have h1 : Continuous fun z : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => z.2 i :=
    (continuous_apply i).comp continuous_snd
  have h2 : Continuous fun x : Point => r (e j x) := r.continuous.comp (e j).continuous
  exact h2.comp h1

private theorem continuous_gapWave (i j : Fin (m + 1)) (r q : Point ≃ₗᵢ[ℝ] Point) : Continuous
    fun z : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      planeWave (z.1 j) (r (e j (z.2 i)) - q (e j (z.2 j))) := by
  have h1 : Continuous fun z : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => z.1 j :=
    (continuous_apply j).comp continuous_fst
  have h2 := (continuous_moved e i j r).sub (continuous_moved e j j q)
  exact Continuous.comp (g := fun t : Point × Point => planeWave t.1 t.2)
    (f := fun z : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      (z.1 j, r (e j (z.2 i)) - q (e j (z.2 j)))) continuous_wave (h1.prodMk h2)

private theorem pairTerm_measurable (p : ∀ j, (I j).Element × (I j).Element) :
    Measurable (Function.uncurry (pairTerm I e p)) := by
  have h : Measurable fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      ∏ j, (((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
        ((((I j).sign (p j).1 : ℤˣ) : ℤ) : ℂ) * ((((I j).sign (p j).2 : ℤˣ) : ℤ) : ℂ) *
        planeWave (q.1 j) ((I j).action (p j).1 (e j (q.2 (j + 1))) -
          (I j).action (p j).2 (e j (q.2 j)))) :=
    Finset.measurable_fun_prod _ fun j _ =>
      (continuous_gapWave e (j + 1) j ((I j).action (p j).1)
        ((I j).action (p j).2)).measurable.const_mul _
  exact (cut_measurable I e).mul h

private theorem shift_bound (k t : ℝ) :
    ((1 + (k - t) ^ 2) ^ 3)⁻¹ ≤ (2 * (1 + k ^ 2)) ^ 3 * ((1 + t ^ 2) ^ 3)⁻¹ := by
  have h : 1 + t ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + (k - t) ^ 2) := by
    nlinarith [sq_nonneg (2 * k - t), sq_nonneg (k * (k - t)), sq_nonneg k, sq_nonneg (k - t)]
  have h1 : (1 + t ^ 2) ^ 3 ≤ (2 * (1 + k ^ 2)) ^ 3 * (1 + (k - t) ^ 2) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h1

private theorem integrable_shifted (k : ℝ) :
    Integrable fun ξ : Point => ((1 + (k - ‖ξ‖) ^ 2) ^ 3)⁻¹ := by
  apply (integrable_sixth_decay.const_mul ((2 * (1 + k ^ 2)) ^ 3)).mono'
  · apply Continuous.aestronglyMeasurable
    exact Continuous.inv₀ (by fun_prop) fun ξ => by positivity
  · refine .of_forall fun ξ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact shift_bound k ‖ξ‖

/-- The position integral of one term. -/
private def pairIntegral (w : MarkedPoint m → ℂ) (k : ℝ)
    (p : ∀ j, (I j).Element × (I j).Element) (ξ : Fin (m + 1) → Point) : ℂ :=
  ∫ x, pairTerm I e p ξ x * delayTransform w (fun j => k - ‖ξ j‖) x

private theorem delay_measurable {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    Measurable fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      delayTransform w (fun j => k - ‖q.1 j‖) q.2 :=
  (continuous_delayTransform h).measurable.comp
    (f := fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
      ((fun j => k - ‖q.1 j‖), q.2)) (by fun_prop)

private theorem box_measure (R : ℝ) : volume (positionBox m R) ≠ ⊤ := by
  have h : IsCompact (positionBox m R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : Point) R
  exact h.measure_lt_top.ne

private theorem box_measurable (R : ℝ) : MeasurableSet (positionBox m R) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

private theorem position_integrable {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ)
    (p : ∀ j, (I j).Element × (I j).Element) (ξ : Fin (m + 1) → Point) :
    Integrable fun x => pairTerm I e p ξ x * delayTransform w (fun j => k - ‖ξ j‖) x := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h 0
  obtain ⟨R, _, hR⟩ := h.exists_box
  let A := ∏ j, ‖((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖
  have h0 : Integrable ((positionBox m R).indicator fun _ => A * C) :=
    (integrable_indicator_iff (box_measurable R)).mpr (integrableOn_const (box_measure R))
  apply h0.mono'
  · exact (((pairTerm_measurable I e p).comp measurable_prodMk_left).mul
      ((delay_measurable h k).comp measurable_prodMk_left)).aestronglyMeasurable
  · refine .of_forall fun x => ?_
    by_cases hx : x ∈ positionBox m R
    · rw [indicator_of_mem hx, norm_mul]
      have h1 := hb (fun j => k - ‖ξ j‖) x
      simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one] at h1
      exact mul_le_mul (pairTerm_bound I e p ξ x) h1 (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · rw [indicator_of_notMem hx, delayTransform_eq_zero hR _ hx, mul_zero, norm_zero]

private theorem pairIntegral_integrable {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ)
    (p : ∀ j, (I j).Element × (I j).Element) : Integrable (pairIntegral I e w k p) := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h 3
  obtain ⟨R, _, hR⟩ := h.exists_box
  let A := ∏ j, ‖((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have h1 : Integrable fun ξ : Fin (m + 1) → Point =>
      (A * C * volume.real (positionBox m R)) * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ :=
    (Integrable.fintype_prod fun _ : Fin (m + 1) => integrable_shifted k).const_mul _
  apply h1.mono'
  · apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right (f := fun ξ x =>
      pairTerm I e p ξ x * delayTransform w (fun j => k - ‖ξ j‖) x)
    exact ((pairTerm_measurable I e p).mul (delay_measurable h k)).stronglyMeasurable
  · refine .of_forall fun ξ => ?_
    have hz : ∀ x ∉ positionBox m R,
        pairTerm I e p ξ x * delayTransform w (fun j => k - ‖ξ j‖) x = 0 := fun x hx => by
      rw [delayTransform_eq_zero hR _ hx, mul_zero]
    rw [pairIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (norm_setIntegral_le_of_norm_le_const (box_measure R).lt_top
      (C := A * (C * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹)) fun x _ => ?_).trans (le_of_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul (pairTerm_bound I e p ξ x) (hb _ x) (norm_nonneg _) hA
    · ring

/-- The rotation of the frequency vectors in one position integral. -/
private theorem pair_position (w : MarkedPoint m → ℂ) (k : ℝ) (γ h : ∀ j, (I j).Element)
    (ξ : Fin (m + 1) → Point) :
    pairIntegral I e w k (fun j => (h j * γ j, h j)) (fun j => (I j).action (h j) (ξ j)) =
      ((∏ j, ((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹) * chainSign I γ) *
        ∫ x : Fin (m + 1) → Point, chamberCut I e x *
          (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
            planeWave (ξ j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j))) *
          delayTransform w (fun j => k - ‖ξ j‖) x := by
  let ρ : (Fin (m + 1) → Point) → Fin (m + 1) → Point := fun ξ j => (I j).action (h j) (ξ j)
  change pairIntegral I e w k _ (ρ ξ) = _
  rw [pairIntegral, ← integral_const_mul]
  congr 1
  funext x
  have hn : (fun j => k - ‖ρ ξ j‖) = fun j => k - ‖ξ j‖ := by
    funext j
    rw [show ‖ρ ξ j‖ = ‖ξ j‖ from ((I j).action (h j)).norm_map _]
  rw [hn, pairTerm, chainSign]
  have hj (j : Fin (m + 1)) : ((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ *
      (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
      ((((I j).sign (h j * γ j) : ℤˣ) : ℤ) : ℂ) * ((((I j).sign (h j) : ℤˣ) : ℤ) : ℂ) *
        planeWave (ρ ξ j) ((I j).action (h j * γ j) (e j (x (j + 1))) -
          (I j).action (h j) (e j (x j))) =
      ((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ * ((((I j).sign (γ j) : ℤˣ) : ℤ) : ℂ) *
        ((((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
          planeWave (ξ j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j))) := by
    have hw : planeWave (ρ ξ j) ((I j).action (h j * γ j) (e j (x (j + 1))) -
        (I j).action (h j) (e j (x j))) =
        planeWave (ξ j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j)) := by
      have h1 : (I j).action (h j * γ j) (e j (x (j + 1))) - (I j).action (h j) (e j (x j)) =
          (I j).action (h j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j)) := by
        rw [map_mul, map_sub]
        rfl
      rw [h1, planeWave, planeWave]
      congr 3
      exact ((I j).action (h j)).inner_map_map _ _
    have hs : ((((I j).sign (h j * γ j) : ℤˣ) : ℤ) : ℂ) * ((((I j).sign (h j) : ℤˣ) : ℤ) : ℂ) =
        ((((I j).sign (γ j) : ℤˣ) : ℤ) : ℂ) := by
      rw [map_mul]
      rcases Int.units_eq_one_or ((I j).sign (h j)) with hu | hu <;> simp [hu]
    rw [hw, mul_assoc (((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ * _), hs]
    ring
  simp only [hj]
  simp only [Finset.prod_mul_distrib]
  ring

/-- The rotation of all frequency vectors by the second group elements. -/
private theorem pair_collapse (w : MarkedPoint m → ℂ) (k : ℝ) (γ h : ∀ j, (I j).Element) :
    (1 / (2 * Real.pi) : ℂ) * ∫ ξ, pairIntegral I e w k (fun j => (h j * γ j, h j)) ξ =
      (∏ j, ((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹) *
        (chainSign I γ * unfoldedTrace I e γ w k) := by
  let ρ : (Fin (m + 1) → Point) → Fin (m + 1) → Point := fun ξ j => (I j).action (h j) (ξ j)
  have hρ : MeasurePreserving ρ volume volume :=
    volume_preserving_pi fun j => ((I j).action (h j)).measurePreserving
  have hemb : MeasurableEmbedding ρ :=
    (MeasurableEquiv.piCongrRight fun j =>
      ((I j).action (h j)).toHomeomorph.toMeasurableEquiv).measurableEmbedding
  have hξ (ξ : Fin (m + 1) → Point) : pairIntegral I e w k (fun j => (h j * γ j, h j)) (ρ ξ) =
      ((∏ j, ((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹) * chainSign I γ) *
        ∫ x : Fin (m + 1) → Point, chamberCut I e x *
          (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
            planeWave (ξ j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j))) *
          delayTransform w (fun j => k - ‖ξ j‖) x :=
    pair_position I e w k γ h ξ
  rw [← hρ.integral_comp hemb]
  simp only [hξ]
  rw [integral_const_mul, unfoldedTrace]
  ring

private theorem embed_plane : Measurable fun x : Point => ((x, 0) : ModeIndex) :=
  measurable_prodMk_right

private theorem chainMeasure_plane {F : Fin (m + 1) → GapModes}
    (hF : ∀ j, (F j).measure = planeMeasure) :
    chainMeasure F = Measure.map (fun (ξ : Fin (m + 1) → Point) j => ((ξ j, 0) : ModeIndex))
      volume := by
  have hplane : planeMeasure = Measure.map (fun x : Point => ((x, 0) : ModeIndex)) volume :=
    Measure.prod_dirac _
  have hσ : ∀ _ : Fin (m + 1), SigmaFinite
      (Measure.map (fun x : Point => ((x, 0) : ModeIndex)) (volume : Measure Point)) := fun _ => by
    rw [← hplane]
    exact inferInstanceAs (SigmaFinite ((volume : Measure Point).prod _))
  have hp := Measure.pi_map_pi (hμ := hσ) (μ := fun _ : Fin (m + 1) => (volume : Measure Point))
    (f := fun _ => fun x : Point => ((x, 0) : ModeIndex)) fun _ => embed_plane.aemeasurable
  have hF1 : (fun j => (F j).measure) = fun _ =>
      Measure.map (fun x : Point => ((x, 0) : ModeIndex)) (volume : Measure Point) :=
    funext fun j => (hF j).trans hplane
  rw [chainMeasure, hF1, volume_pi]
  exact hp.symm

/-- The sum over pairs of group elements, collected by quotients. -/
private theorem sum_pairs (f : (∀ j, (I j).Element × (I j).Element) → ℂ) :
    ∑ p, f p = ∑ γ : ∀ j, (I j).Element, ∑ h : ∀ j, (I j).Element,
      f fun j => (h j * γ j, h j) := by
  let E : ((∀ j, (I j).Element) × (∀ j, (I j).Element)) ≃
      (∀ j, (I j).Element × (I j).Element) :=
    { toFun := fun q j => (q.2 j * q.1 j, q.2 j)
      invFun := fun p => (fun j => (p j).2⁻¹ * (p j).1, fun j => (p j).2)
      left_inv := fun q => Prod.ext (funext fun j => inv_mul_cancel_left _ _) rfl
      right_inv := fun p => funext fun j => Prod.ext (mul_inv_cancel_left _ _) rfl }
  rw [← E.sum_comp, Fintype.sum_prod_type]
  rfl

private theorem card_cancel : ((Fintype.card (∀ j, (I j).Element) : ℕ) : ℂ) *
    ∏ j, ((Fintype.card (I j).Element : ℝ) : ℂ)⁻¹ = 1 := by
  rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  have h2 : ((Fintype.card (I j).Element : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Complex.ofReal_natCast, mul_inv_cancel₀ h2]

private theorem mode_expand {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ)
    (ξ : Fin (m + 1) → Point) :
    chainMode (fun j => placedGap (I j) (e j)) w (fun j => k - ‖ξ j‖) (fun j => (ξ j, 0)) =
      (1 / (2 * Real.pi) : ℂ) * ∑ p, pairIntegral I e w k p ξ := by
  rw [chainMode]
  congr 1
  refine Eq.trans ?_ (integral_finsetSum _ fun p _ => position_integrable I e h k p ξ)
  congr 1
  funext x
  rw [← Finset.sum_mul, kernel_expand I e ξ x]

/-- The trace of a chain of signed groups is a signed sum of plane wave integrals over the choices
of one group element in each gap. -/
theorem groupTrace_eq_unfolded {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    chainTrace (fun j => placedGap (I j) (e j)) w k =
      ∑ γ : ∀ j, (I j).Element, chainSign I γ * unfoldedTrace I e γ w k := by
  let F : Fin (m + 1) → GapModes := fun j => placedGap (I j) (e j)
  let ε : (Fin (m + 1) → Point) → Fin (m + 1) → ModeIndex := fun ξ j => (ξ j, 0)
  have hε : Measurable ε :=
    measurable_pi_lambda _ fun j => embed_plane.comp (measurable_pi_apply j)
  have hmeas : chainMeasure F = Measure.map ε volume := chainMeasure_plane fun j => rfl
  have hsm := (measurable_chainMode F h ∅ k).aestronglyMeasurable (μ := chainMeasure F)
  rw [hmeas] at hsm
  have hfreq (ξ : Fin (m + 1) → Point) :
      signedFrequency F ∅ k (ε ξ) = fun j => k - ‖ξ j‖ := by
    funext j
    rw [signedFrequency, if_neg (Finset.notMem_empty j)]
    rfl
  have hterm (ξ : Fin (m + 1) → Point) :
      chainMode F w (signedFrequency F ∅ k (ε ξ)) (ε ξ) =
        (1 / (2 * Real.pi) : ℂ) * ∑ p, pairIntegral I e w k p ξ := by
    rw [hfreq]
    exact mode_expand I e h k ξ
  change signedTrace F ∅ w k = _
  rw [signedTrace, hmeas, integral_map hε.aemeasurable hsm]
  simp only [hterm]
  rw [integral_const_mul, integral_finsetSum _ fun p _ => pairIntegral_integrable I e h k p,
    sum_pairs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  simp only [pair_collapse]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, card_cancel I, one_mul]

end HearingTetrahedra.Wave.ImageEvaluation
