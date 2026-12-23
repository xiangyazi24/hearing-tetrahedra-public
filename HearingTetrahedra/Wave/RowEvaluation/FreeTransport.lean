import HearingTetrahedra.Wave.RowEvaluation.LocalMatching

/-!
# Transport of a plane wave by the free half-wave group

The free gaps between marks. A plane wave of frequency `k` in the direction `ν`, cut off by a
compactly supported aperture that is one on a ball, is carried by the free half-wave group to
the plane wave with phase `k (⟪ν, x⟫ - s)`, up to every power of `k`, at all points whose ray
starts well inside that ball. The estimate is uniform in the point, the time and the direction.
No term of lower order occurs, because all derivatives of the aperture vanish on the plateau.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth function that is the norm outside the ball of radius `1 / 2`. -/
theorem exists_smooth_norm : ∃ n : V → ℝ, ContDiff ℝ ∞ n ∧
    ∀ v : V, 1 / 2 < ‖v‖ → n =ᶠ[𝓝 v] fun w => ‖w‖ := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_smooth_selector
    (isCompact_closedBall (0 : V) (1 / 4)) (Metric.isOpen_ball (x := (0 : V))
      (ε := 1 / 2)).isClosed_compl (by
        rw [disjoint_compl_right_iff_subset]
        exact Metric.closedBall_subset_ball (by norm_num))
  refine ⟨fun v => (1 - θ v) * ‖v‖, ?_, fun v hv => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v = 0
    · subst hv
      refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h3 0 (Metric.mem_closedBall_self (by norm_num))] with w hw
      simp [hw]
    · exact (contDiffAt_const.sub h1.contDiffAt).mul (contDiffAt_norm ℝ hv)
  · filter_upwards [h4 v (by simpa using hv.le)] with w hw
    simp [hw]

omit [FiniteDimensional ℝ V] in
/-- The derivative of the norm at a unit vector. -/
theorem hasFDerivAt_norm_unit {ν : V} (hν : ‖ν‖ = 1) :
    HasFDerivAt (fun v : V => ‖v‖) (innerSL ℝ ν) ν := by
  have h0 : ν ≠ 0 := fun h => by simp [h] at hν
  have h1 := ((contDiffAt_norm ℝ (n := 1) h0).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := h1.pow 2
  have h3 := (HasFDerivAt.norm_sq (hasFDerivAt_id (𝕜 := ℝ) ν)).unique h2
  have h6 : fderiv ℝ (fun v : V => ‖v‖) ν = innerSL ℝ ν := by
    ext e
    have h4 := congrArg (fun T => T e) h3
    have h5 : 2 * ⟪ν, e⟫ = 2 * fderiv ℝ (fun v : V => ‖v‖) ν e := by simpa [hν] using h4
    exact (mul_left_cancel₀ two_ne_zero h5).symm
  exact h6 ▸ h1

/-- Parameters of the transport: direction, time and end point. -/
abbrev TransportParameter (V : Type*) := (V × ℝ) × V

/-- The phase of the transport relative to the plane wave, with a smooth norm. -/
def transportPhase (n : V → ℝ) (z : V × TransportParameter V) : ℝ :=
  -⟪z.2.2, z.1⟫ - z.2.1.2 * n (z.2.1.1 - z.1)

/-- The parameters for which the ray from the point backwards ends in the ball of radius
`r` about the origin. -/
def transportSet (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r S : ℝ) :
    Set (TransportParameter V) :=
  {u | ‖u.1.1‖ = 1 ∧ |u.1.2| ≤ S ∧ ‖u.2 - u.1.2 • u.1.1‖ ≤ r}

/-- The set of parameters is compact. -/
theorem isCompact_transportSet (r S : ℝ) : IsCompact (transportSet V r S) := by
  refine ((isCompact_closedBall (0 : V) 1).prod (isCompact_closedBall (0 : ℝ) S)).prod
    (isCompact_closedBall (0 : V) (r + S)) |>.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {u : TransportParameter V | ‖u.1.1‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {u : TransportParameter V | |u.1.2| ≤ S} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {u : TransportParameter V | ‖u.2 - u.1.2 • u.1.1‖ ≤ r} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  · rintro ⟨⟨ν, s⟩, x⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    refine ⟨⟨by simp [h1], by simpa using h2⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖(x - s • ν) + s • ν‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - s • ν‖ + ‖s • ν‖ := norm_add_le _ _
      _ ≤ r + S := add_le_add h3 (by rw [norm_smul, h1, mul_one]; exact h2)

omit [FiniteDimensional ℝ V] in
/-- The slope of the phase in the frequency variable at the stationary frequency. -/
private theorem slope_transportPhase {n : V → ℝ}
    (hn1 : ∀ v : V, 1 / 2 < ‖v‖ → n =ᶠ[𝓝 v] fun w => ‖w‖) (hn : ContDiff ℝ ∞ n) {r S : ℝ}
    {u : TransportParameter V} (hu : u ∈ transportSet V r S) :
    ‖(fderiv ℝ (transportPhase n) (0, u)).comp
      (ContinuousLinearMap.inl ℝ V (TransportParameter V))‖ ≤ r := by
  obtain ⟨⟨ν, s⟩, x⟩ := u
  obtain ⟨h1, h2, h3⟩ := hu
  simp only at h1 h2 h3
  have hΦ : ContDiff ℝ ∞ (transportPhase n) := by
    unfold transportPhase
    exact (ContDiff.inner ℝ (by fun_prop) (by fun_prop)).neg.sub
      (ContDiff.mul (by fun_prop) (hn.comp (by fun_prop)))
  have h4 : HasFDerivAt (fun w : V => transportPhase n (w, ((ν, s), x)))
      ((fderiv ℝ (transportPhase n) (0, ((ν, s), x))).comp
        (ContinuousLinearMap.inl ℝ V (TransportParameter V))) 0 := by
    have h9 := (hΦ.differentiable (by simp) (0, ((ν, s), x))).hasFDerivAt
    exact HasFDerivAt.comp (g := transportPhase n) (0 : V) h9
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) ((ν, s), x))
  have h5 : HasFDerivAt n (innerSL ℝ ν) (ν - 0) := by
    rw [sub_zero]
    exact (hasFDerivAt_norm_unit h1).congr_of_eventuallyEq (hn1 ν (by rw [h1]; norm_num))
  have h6 : HasFDerivAt (fun w : V => ν - w) (-ContinuousLinearMap.id ℝ V) 0 :=
    (hasFDerivAt_id (0 : V)).const_sub ν
  have h7 : HasFDerivAt (fun w : V => transportPhase n (w, ((ν, s), x)))
      (-innerSL ℝ x - s • (innerSL ℝ ν).comp (-ContinuousLinearMap.id ℝ V)) 0 :=
    (innerSL ℝ x).hasFDerivAt.neg.sub ((h5.comp (0 : V) h6).const_mul s)
  rw [h4.unique h7]
  have h8 : -innerSL ℝ x - s • (innerSL ℝ ν).comp (-ContinuousLinearMap.id ℝ V) =
      -innerSL ℝ (x - s • ν) := by
    ext e
    simp only [neg_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
      inner_neg_right, smul_eq_mul]
    ring
  rw [h8, norm_neg, innerSL_apply_norm]
  exact h3

variable [MeasurableSpace V] [BorelSpace V]

/-- The oscillatory integral of the transport. The frequency cutoff `b` may be any smooth
function with small support, one at the origin. -/
theorem exists_transport_matching {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) (S : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ b : V → ℂ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 ε →
      b 0 = 1 → ∀ a : V → ℂ, Continuous a → HasCompactSupport a → (∀ y, ‖y‖ < R → a y = 1) →
        ∀ N : ℕ, ∃ D : ℝ, ∀ (ν : V) (s : ℝ) (x : V), ‖ν‖ = 1 → |s| ≤ S → ‖x - s • ν‖ ≤ r →
          ∀ k : ℝ, 1 ≤ k →
            ‖(∫ y, a y * ∫ w, wave k (⟪y, w⟫ + (-⟪x, w⟫ - s * ‖ν - w‖)) * b w) -
              ((2 * Real.pi / k : ℝ) : ℂ) ^ finrank ℝ V * wave k (-s)‖ ≤ D / k ^ N := by
  obtain ⟨n, hn, hn1⟩ := exists_smooth_norm (V := V)
  let U := TransportParameter V
  let Φ : V × U → ℝ := transportPhase n
  have hΦ : ContDiff ℝ ∞ Φ := by
    unfold Φ transportPhase
    exact (ContDiff.inner ℝ (by fun_prop) (by fun_prop)).neg.sub
      (ContDiff.mul (by fun_prop) (hn.comp (by fun_prop)))
  obtain ⟨r', hr', hr'R⟩ := exists_between hR
  let O : Set (V × U) := {z | ‖(fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ V U)‖ < r'}
  have hO : IsOpen O := isOpen_lt
    ((hΦ.continuous_fderiv (by simp)).clm_comp continuous_const).norm continuous_const
  obtain ⟨A, B, hA, hB, h0A, hKB, hAB⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : V)))
    (isCompact_transportSet (V := V) r S) hO (by
      rintro ⟨w, u⟩ ⟨hw, hu⟩
      rw [mem_singleton_iff] at hw
      subst hw
      exact (slope_transportPhase hn1 hn hu).trans_lt hr')
  obtain ⟨ε', hε', hballA⟩ := Metric.isOpen_iff.mp hA 0 (h0A rfl)
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_smooth_selector (isCompact_transportSet (V := V) r S)
    hB.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKB)
  have hqB : tsupport q ⊆ B := by
    intro z hz
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (hq4 z h) hz
  refine ⟨min ε' (1 / 4), lt_min hε' (by norm_num), min_le_right _ _,
    fun b hb hbs hb0 a ha hac hone N => ?_⟩
  let G : V × U → ℂ := fun z => b z.1 * (q z.2 : ℂ)
  have hG : ContDiff ℝ ∞ G := (hb.comp contDiff_fst).mul
    (Complex.ofRealCLM.contDiff.comp (hq1.comp contDiff_snd))
  have hGs : tsupport G ⊆ tsupport b ×ˢ tsupport q := by
    apply closure_minimal _ ((isClosed_tsupport b).prod (isClosed_tsupport q))
    intro z hz
    exact ⟨subset_tsupport b fun h => hz (by simp [G, h]),
      subset_tsupport q fun h => hz (by simp [G, h])⟩
  have hbc : HasCompactSupport b :=
    (isCompact_closedBall (0 : V) (min ε' (1 / 4))).of_isClosed_subset
    (isClosed_tsupport _) (hbs.trans Metric.ball_subset_closedBall)
  have hGc : HasCompactSupport G :=
    (hbc.isCompact.prod hq2.isCompact).of_isClosed_subset (isClosed_tsupport _) hGs
  obtain ⟨D, hD⟩ := exists_matching_bound hΦ hG hGc ha hac (hr.trans hr'.le) hr'R
    (fun z hz e => by
      have h1 : z ∈ O := hAB ⟨hballA (Metric.ball_subset_ball (min_le_left _ _) (hbs (hGs hz).1)),
        hqB (hGs hz).2⟩
      have h2 := ((fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ V U)).le_opNorm e
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_of_lt h1) (norm_nonneg e))) hone N
  refine ⟨D, fun ν s x hν hs hx k hk => ?_⟩
  have h1 := hD ((ν, s), x) k hk
  have hq : q ((ν, s), x) = 1 := (hq3 _ ⟨hν, hs, hx⟩).self_of_nhds
  have h2 : Φ (0, ((ν, s), x)) = -s := by
    have h3 := (hn1 ν (by rw [hν]; norm_num)).self_of_nhds
    simp [Φ, transportPhase, h3, hν]
  have h3 (y : V) : planeSum Φ G k y ((ν, s), x) =
      ∫ w, wave k (⟪y, w⟫ + (-⟪x, w⟫ - s * ‖ν - w‖)) * b w := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : b w = 0
    · simp [G, hw]
    have h4 : ‖w‖ < 1 / 4 := by
      have h5 := hbs (subset_tsupport b hw)
      rw [mem_ball_zero_iff] at h5
      exact h5.trans_le (min_le_right _ _)
    have h5 : 1 / 2 < ‖ν - w‖ := by
      have := norm_sub_norm_le ν w
      rw [hν] at this
      linarith
    have h6 := (hn1 _ h5).self_of_nhds
    simp only [G, Φ, transportPhase, hq, h6, Complex.ofReal_one, mul_one]
  simp only [h3, h2] at h1
  simpa [G, hq, hb0] using h1

end HearingTetrahedra.Wave.RowEvaluation
