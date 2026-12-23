import HearingTetrahedra.Wave.RowEvaluation.BaseAperture

/-!
# Apertures with symmetries

The aperture of a mark can be chosen with rotational symmetry. If the closed ray lies in a
mirror, then the apertures are invariant under the reflection.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A function on space is invariant under all isometries that fix the point `x` and the vector
`d`. -/
def IsAxial (c : Point → ℝ) (x d : Point) : Prop :=
  ∀ S : Point ≃ᵃⁱ[ℝ] Point, S x = x → S.linearIsometryEquiv d = d → ∀ y, c (S y) = c y

/-- A smooth function of the norm that is one near the origin and has small support. -/
theorem exists_radial_bump {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r R : ℝ} (hr : 0 < r) (hR : r < R) : ∃ b : V → ℝ, ContDiff ℝ ∞ b ∧
      HasCompactSupport b ∧ tsupport b ⊆ Metric.closedBall 0 R ∧ (∀ w, ‖w‖ ≤ r → b w = 1) ∧
        ∀ w w', ‖w‖ = ‖w'‖ → b w = b w' := by
  let b : V → ℝ := fun w => Real.smoothTransition ((R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 - r ^ 2))
  have h0 : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hs : tsupport b ⊆ Metric.closedBall 0 R := by
    refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine hw (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ h0.le))
    nlinarith [not_le.mp h]
  refine ⟨b, Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs, hs, fun w hw => ?_,
      fun w w' h => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ((one_le_div h0).mpr ?_)
    nlinarith [norm_nonneg w]
  · simp only [b, h]

/-- A smooth aperture with small support that is one near its centre and invariant under all
isometries that fix the centre. -/
theorem exists_axial_aperture (x : Point) {R : ℝ} (hR : 0 < R) : ∃ c : Point → ℝ,
    (ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ Metric.ball x R ∧ c =ᶠ[𝓝 x] 1) ∧
      ∀ d, IsAxial c x d := by
  obtain ⟨b, hb, _, hbs, hb1, hbr⟩ := exists_radial_bump (V := Point) (r := R / 4) (R := R / 2)
    (by positivity) (by linarith)
  have hs : tsupport (fun y => b (y - x)) ⊆ Metric.closedBall x (R / 2) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_eq_norm, ← mem_closedBall_zero_iff]
    exact hbs (subset_tsupport b hy)
  refine ⟨fun y => b (y - x), ⟨hb.comp (contDiff_id.sub contDiff_const),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (Metric.closedBall_subset_ball (by linarith)), ?_⟩, fun d S hS _ y => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < R / 4)] with y hy
    exact hb1 _ (by rwa [← dist_eq_norm])
  · refine hbr _ _ ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    conv_lhs => rw [← hS]
    exact S.dist_map y x

/-- The transverse coordinates determine the distance from the base point together with the
longitudinal coordinate. -/
theorem norm_frameCoord_sq (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ z : Point) :
    ‖(frameCoord o p₀ z).1‖ ^ 2 = ‖z - p₀‖ ^ 2 - (frameCoord o p₀ z).2 ^ 2 := by
  have h1 := o.sum_sq_norm_inner_left (z - p₀)
  rw [Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [frameCoord, Real.norm_eq_abs, sq_abs]
  change ⟪z - p₀, o 1⟫ ^ 2 + ⟪z - p₀, o 2⟫ ^ 2 = _ - ⟪z - p₀, o 0⟫ ^ 2
  linarith

/-- A product aperture with a radial transverse factor is invariant under the isometries that fix
the base point and the first vector of the frame. -/
theorem isAxial_frameAperture (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) {a : Plane → ℝ}
    (ha : ∀ w w', ‖w‖ = ‖w'‖ → a w = a w') (l : ℝ → ℝ) :
    IsAxial (frameAperture o p₀ a l) p₀ (o 0) := by
  intro S hS hd z
  have h1 : S z - p₀ = S.linearIsometryEquiv (z - p₀) := by
    have h2 := S.map_vsub z p₀
    rw [hS] at h2
    exact h2.symm
  have h2 : (frameCoord o p₀ (S z)).2 = (frameCoord o p₀ z).2 := by
    change ⟪S z - p₀, o 0⟫ = ⟪z - p₀, o 0⟫
    conv_lhs => rw [h1, ← hd]
    exact S.linearIsometryEquiv.inner_map_map _ _
  have h3 : ‖(frameCoord o p₀ (S z)).1‖ = ‖(frameCoord o p₀ z).1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_frameCoord_sq, norm_frameCoord_sq, h2, h1,
      LinearIsometryEquiv.norm_map]
  rw [frameAperture, frameAperture, h2, ha _ _ h3]

end HearingTetrahedra.Wave.RowEvaluation
