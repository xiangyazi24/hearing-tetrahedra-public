import HearingTetrahedra.Wave.ImageEvaluation.GradientDecay
import HearingTetrahedra.Wave.RowEvaluation.GapOperator

/-!
# Chains of free waves with isometries

A chain of gaps treated by images is a signed sum of chains of free waves. In every gap the second
mark is moved by an isometry of space. The phase of the chain is critical exactly at the tuples
that unfold to a straight closed line with unit speed. A chain whose weight vanishes near all such
tuples decays rapidly. The weight is an arbitrary smooth function of all marks and all delays.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

/-- The displacement in one gap, after the motion of the second mark. -/
def gapVector (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    Point := M j (x (j + 1)) - x j

/-- The marked trace of a chain of free waves with a motion in every gap. -/
def freeChain (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (w : MarkedPoint m → ℂ) (k : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ ξ : Fin (m + 1) → Point, ∫ x : Fin (m + 1) → Point,
    (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (ξ j) (gapVector M x j)) *
      delayTransform w (fun j => k - ‖ξ j‖) x

/-- The motions unfold the tuple to a straight closed line run with unit speed, and `ν` are the
directions of the line in the gaps. -/
def UnfoldsAlong (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (ν : Fin (m + 1) → Point)
    (z : MarkedPoint m) : Prop :=
  ∀ j, ‖ν j‖ = 1 ∧ gapVector M z.1 j = z.2 j • ν j ∧ (M j).linearIsometryEquiv (ν (j + 1)) = ν j

/-- The phase of the chain at frequency one. -/
def chainPhase (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (p : (Fin (m + 1) → Point) × MarkedPoint m) : ℝ :=
  ∑ j, (⟪p.1 j, gapVector M p.2.1 j⟫ + p.2.2 j * (1 - ‖p.1 j‖))

private theorem gapVector_add (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (x u : Fin (m + 1) → Point)
    (t : ℝ) (j : Fin (m + 1)) : gapVector M (x + t • u) j =
      gapVector M x j + t • ((M j).linearIsometryEquiv (u (j + 1)) - u j) := by
  have h := (M j).map_vadd (x (j + 1)) (t • u (j + 1))
  simp only [vadd_eq_add, map_smul] at h
  simp only [gapVector, Pi.add_apply, Pi.smul_apply]
  rw [add_comm (x (j + 1)), h, smul_sub]
  abel

/-- The derivative of the phase along a line, at covectors different from zero. -/
theorem hasDerivAt_chainPhase (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (p d : (Fin (m + 1) → Point) × MarkedPoint m) (h0 : ∀ j, p.1 j ≠ 0) :
    HasDerivAt (fun t : ℝ => chainPhase M (p + t • d))
      (∑ j, (⟪d.1 j, gapVector M p.2.1 j⟫ +
        ⟪p.1 j, (M j).linearIsometryEquiv (d.2.1 (j + 1)) - d.2.1 j⟫ +
        (d.2.2 j * (1 - ‖p.1 j‖) - p.2.2 j * (⟪p.1 j, d.1 j⟫ / ‖p.1 j‖)))) 0 := by
  unfold chainPhase
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (fun t : ℝ => p.1 j + t • d.1 j) (d.1 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.1 j)).const_add (p.1 j)
  have h2 : HasDerivAt (fun t : ℝ => gapVector M (p.2.1 + t • d.2.1) j)
      ((M j).linearIsometryEquiv (d.2.1 (j + 1)) - d.2.1 j) 0 := by
    simp only [gapVector_add]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((M j).linearIsometryEquiv (d.2.1 (j + 1)) - d.2.1 j)).const_add (gapVector M p.2.1 j)
  have h3 : HasDerivAt (fun t : ℝ => p.2.2 j + t * d.2.2 j) (d.2.2 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d.2.2 j)).const_add (p.2.2 j)
  have h4 : HasDerivAt (fun t : ℝ => ‖p.1 j + t • d.1 j‖) (⟪p.1 j, d.1 j⟫ / ‖p.1 j‖) 0 := by
    have hp : ‖p.1 j + (0 : ℝ) • d.1 j‖ ^ 2 ≠ 0 := by simpa using h0 j
    have h5 := (h1.norm_sq).sqrt hp
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h5
    refine h5.congr_deriv ?_
    have : ‖p.1 j‖ ≠ 0 := norm_ne_zero_iff.mpr (h0 j)
    field_simp
  have h6 := (h1.inner ℝ h2).add (h3.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h4))
  refine h6.congr_deriv ?_
  simp only [zero_smul, add_zero, zero_mul, Pi.sub_apply]
  ring

/-- A critical point of the phase unfolds to a straight closed line. -/
theorem unfoldsAlong_of_critical {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    {p : (Fin (m + 1) → Point) × MarkedPoint m} (h0 : ∀ j, p.1 j ≠ 0)
    (hd : ∀ d, HasDerivAt (fun t : ℝ => chainPhase M (p + t • d)) 0 0) :
    UnfoldsAlong M p.1 p.2 := by
  have key (d) := (hasDerivAt_chainPhase M p d h0).unique (hd d)
  have hnorm (i : Fin (m + 1)) : ‖p.1 i‖ = 1 := by
    have h := key (0, (0, Pi.single i 1))
    simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, map_zero, sub_self, zero_div,
      mul_zero, sub_zero, zero_add, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    linarith
  refine fun i => ⟨hnorm i, ?_, ?_⟩
  · refine ext_inner_left ℝ fun u => ?_
    have h := key (Pi.single i u, (0, 0))
    have h1 (j : Fin (m + 1)) : ⟪(Pi.single i u : Fin (m + 1) → Point) j, gapVector M p.2.1 j⟫ +
        ⟪p.1 j, (M j).linearIsometryEquiv ((0 : Fin (m + 1) → Point) (j + 1)) -
          (0 : Fin (m + 1) → Point) j⟫ + ((0 : Fin (m + 1) → ℝ) j * (1 - ‖p.1 j‖) -
          p.2.2 j * (⟪p.1 j, (Pi.single i u : Fin (m + 1) → Point) j⟫ / ‖p.1 j‖)) =
        if j = i then ⟪u, gapVector M p.2.1 i⟫ - p.2.2 i * ⟪p.1 i, u⟫ else 0 := by
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same, Pi.zero_apply, map_zero, sub_self, inner_zero_right, hnorm,
          div_one, zero_mul, zero_sub, add_zero, if_true]
        ring
      · simp [hj]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [real_inner_smul_right, real_inner_comm (p.1 i) u]
    linarith
  · refine ext_inner_right ℝ fun u => ?_
    let A := (M i).linearIsometryEquiv
    have h := key (0, (Pi.single (i + 1) (A.symm u), 0))
    have h1 (j : Fin (m + 1)) : ⟪(0 : Fin (m + 1) → Point) j, gapVector M p.2.1 j⟫ +
        ⟪p.1 j, (M j).linearIsometryEquiv
          ((Pi.single (i + 1) (A.symm u) : Fin (m + 1) → Point) (j + 1)) -
          (Pi.single (i + 1) (A.symm u) : Fin (m + 1) → Point) j⟫ +
        ((0 : Fin (m + 1) → ℝ) j * (1 - ‖p.1 j‖) -
          p.2.2 j * (⟪p.1 j, (0 : Fin (m + 1) → Point) j⟫ / ‖p.1 j‖)) =
        (if j = i then ⟪p.1 i, u⟫ else 0) -
          if j = i + 1 then ⟪p.1 (i + 1), A.symm u⟫ else 0 := by
      have h2 : ⟪p.1 j, (M j).linearIsometryEquiv
          ((Pi.single (i + 1) (A.symm u) : Fin (m + 1) → Point) (j + 1))⟫ =
          if j = i then ⟪p.1 i, u⟫ else 0 := by
        by_cases hj : j = i
        · subst hj
          simp [A]
        · simp [hj]
      have h3 : ⟪p.1 j, (Pi.single (i + 1) (A.symm u) : Fin (m + 1) → Point) j⟫ =
          if j = i + 1 then ⟪p.1 (i + 1), A.symm u⟫ else 0 := by
        by_cases hj : j = i + 1
        · subst hj
          simp
        · simp [hj]
      rw [inner_sub_right, h2, h3]
      simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have h4 : ⟪A (p.1 (i + 1)), u⟫ = ⟪p.1 (i + 1), A.symm u⟫ := by
      rw [← A.inner_map_map (p.1 (i + 1)) (A.symm u), A.apply_symm_apply]
    change ⟪A (p.1 (i + 1)), u⟫ = ⟪p.1 i, u⟫
    linarith

/-- The covectors with all components different from zero. -/
private def nonzeroCovectors (m : ℕ) : Set ((Fin (m + 1) → Point) × MarkedPoint m) :=
  {p | ∀ j, p.1 j ≠ 0}

private theorem isOpen_nonzeroCovectors : IsOpen (nonzeroCovectors m) := by
  have h : nonzeroCovectors m = ⋂ j, {p | p.1 j ≠ 0} := by
    ext p
    simp [nonzeroCovectors]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (by fun_prop) continuous_const

private theorem contDiff_gapVector (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (j : Fin (m + 1)) :
    ContDiff ℝ ∞ fun x : Fin (m + 1) → Point => gapVector M x j := by
  have h1 : ContDiff ℝ ∞ (M j) := by
    have h2 : (M j : Point → Point) = fun x => (M j).linearIsometryEquiv x + M j 0 := by
      funext x
      simpa using (M j).map_vadd 0 x
    rw [h2]
    exact ((M j).linearIsometryEquiv.toContinuousLinearEquiv.contDiff).add contDiff_const
  exact (h1.comp (contDiff_apply ℝ Point (j + 1))).sub (contDiff_apply ℝ Point j)

/-- The phase is continuous. -/
theorem continuous_chainPhase (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    Continuous (chainPhase M) := by
  unfold chainPhase
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun p : (Fin (m + 1) → Point) × MarkedPoint m => gapVector M p.2.1 j :=
    (contDiff_gapVector M j).continuous.comp (by fun_prop)
  fun_prop

private theorem contDiffOn_chainPhase (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    ContDiffOn ℝ ∞ (chainPhase M) (nonzeroCovectors m) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  unfold chainPhase
  refine ContDiffAt.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ fun p : (Fin (m + 1) → Point) × MarkedPoint m => p.1 j := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : (Fin (m + 1) → Point) × MarkedPoint m => gapVector M p.2.1 j :=
    (contDiff_gapVector M j).comp (by fun_prop)
  have h3 : ContDiff ℝ ∞ fun p : (Fin (m + 1) → Point) × MarkedPoint m => p.2.2 j := by fun_prop
  exact (h1.inner ℝ h2).contDiffAt.add
    (h3.contDiffAt.mul (contDiffAt_const.sub (h1.contDiffAt.norm ℝ (hp j))))

/-- The product measure on tuples of points is translation invariant, positive on open sets and
finite on compact sets. -/
theorem isAddHaarMeasure_tuples (m : ℕ) :
    (volume : Measure (Fin (m + 1) → Point)).IsAddHaarMeasure := by
  rw [volume_pi]
  infer_instance

/-- The product measure on tuples of delays has the same properties. -/
theorem isAddHaarMeasure_delays (m : ℕ) :
    (volume : Measure (Fin (m + 1) → ℝ)).IsAddHaarMeasure := by
  rw [volume_pi]
  infer_instance

/-- The product measure on tuples of points and delays has the same properties. -/
theorem isAddHaarMeasure_markedTuples (m : ℕ) :
    (volume : Measure ((Fin (m + 1) → Point) × MarkedPoint m)).IsAddHaarMeasure := by
  have h1 := isAddHaarMeasure_tuples m
  have h2 := isAddHaarMeasure_delays m
  have a1 : MeasurableAdd (Fin (m + 1) → Point) := inferInstance
  have a2 : MeasurableAdd (Fin (m + 1) → ℝ) := inferInstance
  have a3 : MeasurableAdd (MarkedPoint m) :=
    inferInstanceAs (MeasurableAdd ((Fin (m + 1) → Point) × (Fin (m + 1) → ℝ)))
  have s1 : SFinite (volume : Measure (Fin (m + 1) → Point)) := inferInstance
  have s2 : SFinite (volume : Measure (Fin (m + 1) → ℝ)) := inferInstance
  have h3 : (volume : Measure (MarkedPoint m)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have s3 : SFinite (volume : Measure (MarkedPoint m)) :=
    inferInstanceAs (SFinite ((volume : Measure (Fin (m + 1) → Point)).prod
      (volume : Measure (Fin (m + 1) → ℝ))))
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- The oscillatory integral of the chain with an amplitude in the covectors, the marks and the
delays decays rapidly, if no critical point lies in the support of the amplitude. -/
theorem rapidDecay_chain_integral (M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {a : (Fin (m + 1) → Point) × MarkedPoint m → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a)
    (h0 : ∀ p ∈ tsupport a, ∀ j, p.1 j ≠ 0) (hw : ∀ p ∈ tsupport a, ¬ UnfoldsAlong M p.1 p.2) :
    RapidDecay fun k => ∫ p, wave k (chainPhase M p) * a p := by
  have hvol := isAddHaarMeasure_markedTuples m
  refine rapidDecay_of_gradient volume isOpen_nonzeroCovectors (contDiffOn_chainPhase M) ha hac h0
    fun p hp hz => hw p hp (unfoldsAlong_of_critical (h0 p hp) fun d => ?_)
  have h1 : HasFDerivAt (chainPhase M) (0 : _ →L[ℝ] ℝ) (p + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero, ← hz]
    exact (((contDiffOn_chainPhase M).contDiffAt
      (isOpen_nonzeroCovectors.mem_nhds (h0 p hp))).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  exact h1.comp_hasDerivAt 0 h2

/-- The amplitude with a cutoff of the covectors and a weight of the marks and delays. -/
theorem cutoff_weight_facts {w : MarkedPoint m → ℂ} (h : JointTest w)
    {b : (Fin (m + 1) → Point) → ℂ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ContDiff ℝ ∞ (fun p : (Fin (m + 1) → Point) × MarkedPoint m => b p.1 * w p.2) ∧
      HasCompactSupport (fun p : (Fin (m + 1) → Point) × MarkedPoint m => b p.1 * w p.2) ∧
        tsupport (fun p : (Fin (m + 1) → Point) × MarkedPoint m => b p.1 * w p.2) ⊆
          tsupport b ×ˢ tsupport w := by
  have hs : tsupport (fun p : (Fin (m + 1) → Point) × MarkedPoint m => b p.1 * w p.2) ⊆
      tsupport b ×ˢ tsupport w :=
    closure_minimal (fun p hp => ⟨subset_tsupport b (left_ne_zero_of_mul hp),
      subset_tsupport w (right_ne_zero_of_mul hp)⟩)
      ((isClosed_tsupport b).prod (isClosed_tsupport w))
  exact ⟨(hb.comp contDiff_fst).mul (h.1.comp contDiff_snd),
    (hbc.isCompact.prod h.2.isCompact).of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

end HearingTetrahedra.Wave.ImageEvaluation
