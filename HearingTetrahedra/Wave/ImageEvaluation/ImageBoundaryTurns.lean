import HearingTetrahedra.Wave.ImageEvaluation.ImageLawFaces

/-!
# Turns of a boundary ray at an edge

At an edge with a right opening a ray with the image law that arrives in a face leaves in the same
face. At an edge with opening `π / 3` such a ray does not leave in the face in which it arrives.
-/

noncomputable section

open Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path}

/-- The faces at a point are those whose barycentric coordinate vanishes. -/
theorem mem_contactFaces {x : Point} {k : Face} : k ∈ contactFaces v x ↔ bary v k x = 0 := by
  simp [contactFaces]

/-- The mirror of a face in terms of the barycentric coordinate. -/
theorem faceReflect_eq (hv : AffineIndependent ℝ v) (k : Face) (z : Point) :
    faceReflect v k z = z - (2 * (bary v k z / ‖grad v k‖ ^ 2)) • grad v k := by
  have hg : ‖grad v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (OrbitCover.grad_ne_zero hv k))
  set r := bary v k z / ‖grad v k‖ ^ 2 with hr
  have hq : bary v k (z - r • grad v k) = 0 := by
    have h := bary_sub v k (z - r • grad v k) z
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hr, div_mul_cancel₀ _ hg] at h
    linarith
  have hfix := faceReflect_apply_of_bary hv hq
  have hmem : z - r • grad v k ∈ facePlane v k :=
    (EuclideanGeometry.reflection_eq_self_iff _).mp hfix
  have horth : r • grad v k ∈ (facePlane v k).directionᗮ := by
    rw [facePlane, AffineSubspace.direction_mk']
    exact Submodule.smul_mem _ _
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _))
  have h := EuclideanGeometry.reflection_orthogonal_vadd hmem horth
  rw [vadd_eq_add, vadd_eq_add, add_sub_cancel] at h
  change EuclideanGeometry.reflection (facePlane v k) z = _
  rw [h]
  module

/-- The barycentric coordinates of a mirror image. -/
theorem bary_faceReflect_face (hv : AffineIndependent ℝ v) (k m : Face) (z : Point) :
    bary v m (faceReflect v k z) =
      bary v m z - 2 * (bary v k z / ‖grad v k‖ ^ 2) * ⟪grad v m, grad v k⟫ := by
  have h := bary_sub v m (faceReflect v k z) z
  rw [faceReflect_eq hv, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right] at h
  rw [faceReflect_eq hv]
  linarith

/-- The mirror of a face changes the sign of its coordinate. -/
theorem bary_faceReflect_self (hv : AffineIndependent ℝ v) (k : Face) (z : Point) :
    bary v k (faceReflect v k z) = -bary v k z := by
  have hg : ‖grad v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (OrbitCover.grad_ne_zero hv k))
  rw [bary_faceReflect_face hv, real_inner_self_eq_norm_sq, mul_assoc, div_mul_cancel₀ _ hg]
  ring

/-- A function that is invariant under the mirrors is invariant under the group. -/
theorem invariant_of_mirrors {α : Type*} {J : Finset Face} {f : Point → α}
    (h : ∀ k ∈ J, ∀ z, f (faceReflect v k z) = f z) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v J) : ∀ z, f (M z) = f z := by
  induction hM using Subgroup.closure_induction with
  | mem M hM =>
    obtain ⟨k, hk, rfl⟩ := hM
    exact h k hk
  | one => exact fun z => rfl
  | mul M M' _ _ h1 h2 => exact fun z => (h1 (M' z)).trans (h2 z)
  | inv M _ h1 =>
    intro z
    have h2 := h1 (M⁻¹ z)
    have h3 : M (M⁻¹ z) = z := M.apply_symm_apply z
    rw [h3] at h2
    exact h2.symm

/-- **The image law at a contact.** After a contact a product of mirrors takes the coordinates of
the contact faces to the opposite values of the coordinates before the contact. -/
theorem exists_opposite (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    (hlaw : FollowsImageLaw v y) (T : ℝ) :
    ∃ M ∈ contactGroup v (contactFaces v (y T)), ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ,
      ∀ k ∈ contactFaces v (y T), bary v k (M (y (T + r))) = -bary v k (y (T - r)) := by
  obtain ⟨ρ, hρ, -, hpass⟩ := exists_passage hy T
  obtain ⟨M, hM, δ, hδ, hlaw⟩ := hlaw T
  have hMx : M (y T) = y T := by
    have h : ∀ M ∈ contactGroup v (contactFaces v (y T)), M (y T) = y T := by
      intro M hM
      induction hM using Subgroup.closure_induction with
      | mem M hM =>
        obtain ⟨k, hk, rfl⟩ := hM
        exact faceReflect_apply_of_bary hv (mem_contactFaces.mp hk)
      | one => rfl
      | mul M M' _ _ h1 h2 =>
        change M (M' (y T)) = _
        rw [h2, h1]
      | inv M _ h1 =>
        change M.symm (y T) = _
        conv_lhs => rw [← h1]
        exact M.symm_apply_apply _
    exact h M hM
  refine ⟨M, hM, min ρ δ, lt_min hρ hδ, fun r hr k hk => ?_⟩
  have hrρ := hr.2.trans_le (min_le_left ρ δ)
  have hrδ := hr.2.trans_le (min_le_right ρ δ)
  have h1 := hlaw (T - r) ⟨by linarith, by linarith [hr.1]⟩ (T + r)
    ⟨by linarith [hr.1], by linarith⟩
  have hP := hpass (T - r) ⟨by linarith, by linarith [hr.1]⟩ (T + r)
    ⟨by linarith [hr.1], by linarith⟩
  have h2 : dist (y (T - r)) (y T) = r := by
    rw [hP.before]
    ring
  have h3 : dist (y T) (M (y (T + r))) = r := by
    conv_lhs => rw [← hMx]
    rw [M.dist_map, hP.after]
    ring
  have h4 : y T = midpoint ℝ (y (T - r)) (M (y (T + r))) := by
    refine eq_midpoint_of_dist_eq_half ?_ ?_
    · rw [h2, h1]
      ring
    · rw [h3, h1]
      ring
  have h5 : M (y (T + r)) - y T = y T - y (T - r) := by
    have h6 : (2 : ℝ) • y T = y (T - r) + M (y (T + r)) := by
      rw [h4, midpoint_eq_smul_add, invOf_eq_inv, smul_smul, mul_inv_cancel₀ two_ne_zero,
        one_smul]
    rw [two_smul] at h6
    linear_combination (norm := module) -h6
  have e1 := bary_sub v k (M (y (T + r))) (y T)
  rw [h5, ← bary_sub, mem_contactFaces.mp hk] at e1
  linarith

/-- **Right openings.** At an edge with a right opening a ray that arrives in one of the two faces
leaves in the same face. -/
theorem face_after_right (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    (hlaw : FollowsImageLaw v y) {k : Face} {T d : ℝ} (hd : 0 < d) (hkT : bary v k (y T) = 0)
    (hright : ∀ i ∈ contactFaces v (y T), i ≠ k → ⟪grad v k, grad v i⟫ = 0)
    (hbefore : ∀ t ∈ Ioo (T - d) T, bary v k (y t) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo T (T + δ), bary v k (y t) = 0 := by
  obtain ⟨M, hM, δ, hδ, h⟩ := exists_opposite hv hy hlaw T
  refine ⟨min δ d, lt_min hδ hd, fun t ht => ?_⟩
  have h1 := h (t - T) ⟨by linarith [ht.1], by linarith [ht.2, min_le_left δ d]⟩ k
    (mem_contactFaces.mpr hkT)
  rw [add_sub_cancel, hbefore (T - (t - T))
    ⟨by linarith [ht.2, min_le_right δ d], by linarith [ht.1]⟩, neg_zero] at h1
  have h2 := invariant_of_mirrors (v := v) (J := contactFaces v (y T))
    (f := fun z => bary v k z ^ 2) (fun i hi z => by
      by_cases hik : i = k
      · subst hik
        rw [bary_faceReflect_self hv, neg_sq]
      · rw [bary_faceReflect_face hv, hright i hi hik, mul_zero, sub_zero]) hM (y t)
  rw [h1] at h2
  exact pow_eq_zero_iff two_ne_zero |>.mp (by rw [← h2]; norm_num)

/-- **Openings of a third of `π`.** A ray that stays in a face near a time does not meet at this
time an edge of the face with opening `π / 3`. -/
theorem not_third (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    (hlaw : FollowsImageLaw v y) (hoff : OffEdges v y) {k i : Face} (hik : i ≠ k) {T : ℝ}
    (hface : ∀ t, bary v k (y t) = 0) (hT : contactFaces v (y T) = {k, i})
    (hthird : 2 * ⟪grad v k, grad v i⟫ = -(‖grad v k‖ * ‖grad v i‖)) : False := by
  have ha : 0 < ‖grad v k‖ := norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv k)
  have hb : 0 < ‖grad v i‖ := norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv i)
  obtain ⟨M, hM, δ, hδ, h⟩ := exists_opposite hv hy hlaw T
  set a := ‖grad v k‖ with hae
  set b := ‖grad v i‖ with hbe
  have hki : ⟪grad v k, grad v i⟫ = -(a * b) / 2 := by linarith
  have hik' : ⟪grad v i, grad v k⟫ = -(a * b) / 2 := by rw [real_inner_comm]; exact hki
  let f : Point → ℝ := fun z => (2 * (bary v k z / a) + bary v i z / b) *
    (-(bary v k z / a) + bary v i z / b) * (-(bary v k z / a) - 2 * (bary v i z / b))
  have hf : ∀ j ∈ contactFaces v (y T), ∀ z, f (faceReflect v j z) = f z := by
    intro j hj z
    rw [hT, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [f]
      rw [bary_faceReflect_self hv, bary_faceReflect_face hv, hik', ← hae]
      field_simp
      ring
    · simp only [f]
      rw [bary_faceReflect_self hv, bary_faceReflect_face hv, hki, ← hbe]
      field_simp
      ring
  have hzero : ∀ r ∈ Ioo 0 δ, bary v i (y (T + r)) = 0 := by
    intro r hr
    have hk1 := h r hr k (by rw [hT]; simp)
    have hi1 := h r hr i (by rw [hT]; simp)
    rw [hface, neg_zero] at hk1
    have h2 := invariant_of_mirrors hf hM (y (T + r))
    simp only [f] at h2
    rw [hk1, hi1, hface] at h2
    have h3 : 0 ≤ bary v i (y (T - r)) / b := div_nonneg (PeriodicRay.inside hy _ i) hb.le
    have h4 : 0 ≤ bary v i (y (T + r)) / b := div_nonneg (PeriodicRay.inside hy _ i) hb.le
    have h5 : (bary v i (y (T + r)) / b) ^ 3 = -(bary v i (y (T - r)) / b) ^ 3 := by
      linear_combination (1 / 2) * h2
    have h6 := pow_nonneg h3 3
    have h7 := pow_nonneg h4 3
    have h8 : (bary v i (y (T + r)) / b) ^ 3 = 0 := by linarith
    exact (div_eq_zero_iff.mp ((pow_eq_zero_iff three_ne_zero).mp h8)).resolve_right hb.ne'
  obtain ⟨s, hs, hcard⟩ := hoff T (T + δ) (by linarith)
  have h1 := hzero (s - T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [add_sub_cancel] at h1
  have h2 : ({k, i} : Finset Face) ⊆ contactFaces v (y s) := by
    intro j hj
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_contactFaces.mpr (hface s)
    · exact mem_contactFaces.mpr h1
  have h3 := Finset.card_le_card h2
  rw [Finset.card_pair hik.symm] at h3
  omega

end HearingTetrahedra.Wave.ImageEvaluation
