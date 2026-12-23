import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawFaces
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Compactness.Compact

/-!
# The image law off the edges, and the faces met by nearby rays

A periodic ray that never lies on two faces at once follows the image law: at a point of one face
it goes straight or is reflected. The faces met by the rays near a given ray are among the faces
that the given ray meets at some time.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ} {y : Path}

private theorem mem_contactFaces' {x : Point} {k : Face} :
    k ∈ contactFaces v x ↔ bary v k x = 0 := by
  simp [contactFaces]

/-- A periodic ray is straight before and after every time. -/
theorem exists_straight_germs (hy : PeriodicRay v L y) (t : ℝ) :
    ∃ (δ : ℝ) (a b : Point), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      (∀ s ∈ Icc 0 δ, y (t - s) = y t - s • a) ∧ ∀ s ∈ Icc 0 δ, y (t + s) = y t + s • b := by
  obtain ⟨ρ, hρ, -, h⟩ := exists_passage hy t
  have hlip := lipschitz_of_periodicRay hy
  have h1 := h (t - ρ) ⟨le_rfl, by linarith⟩ (t + ρ) ⟨by linarith, le_rfl⟩
  have e1 : dist (y (t - ρ)) (y t) = t - (t - ρ) := h1.before
  have e2 : dist (y t) (y (t + ρ)) = t + ρ - t := h1.after
  have n1 : ‖y t - y (t - ρ)‖ = ρ := by
    rw [← dist_eq_norm, dist_comm, e1, sub_sub_cancel]
  have n2 : ‖y (t + ρ) - y t‖ = ρ := by
    rw [← dist_eq_norm, dist_comm, e2, add_sub_cancel_left]
  refine ⟨ρ, ρ⁻¹ • (y t - y (t - ρ)), ρ⁻¹ • (y (t + ρ) - y t), hρ, ?_, ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · rw [norm_smul, n1, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne']
  · rw [norm_smul, n2, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne']
  · have h3 := eq_lineMap_of_dist hlip e1 (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h4 : (t - s - (t - ρ)) / (t - (t - ρ)) = 1 - s * ρ⁻¹ := by
      rw [sub_sub_cancel, show t - s - (t - ρ) = ρ - s by ring, sub_div, div_self hρ.ne',
        div_eq_mul_inv]
    rw [h3, h4, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  · have h3 := eq_lineMap_of_dist hlip e2 (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h4 : (t + s - t) / (t + ρ - t) = s * ρ⁻¹ := by
      rw [add_sub_cancel_left, add_sub_cancel_left, div_eq_mul_inv]
    rw [h3, h4, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

/-- The two directions of a ray at a time have the same components along the faces that contain
the position. -/
private theorem inner_eq_of_germ (hz : PeriodicRay v L y) {c : ℝ} {a b w : Point} {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ s ∈ Icc 0 δ, y (c - s) = y c - s • a)
    (hb : ∀ s ∈ Icc 0 δ, y (c + s) = y c + s • b) (hw : w ∈ tangent v (y c)) :
    ⟪w, a⟫ = ⟪w, b⟫ := by
  obtain ⟨Γ, hΓ, _, hs⟩ := hz
  obtain ⟨α, hα⟩ := eventually_tangential_motion hΓ c (w := w) (by rwa [hs])
  simp only [hs] at hα
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hα
  obtain ⟨h, h0, h1, h2⟩ : ∃ h : ℝ, 0 < h ∧ h < r ∧ h ≤ δ :=
    ⟨min (r / 2) δ, lt_min (by linarith) hδ, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  have e1 := hsub (y := c - h) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h0]
    exact h1)
  have e2 := hsub (y := c + h) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]
    exact h1)
  rw [ha h ⟨h0.le, h2⟩, inner_sub_right, real_inner_smul_right] at e1
  rw [hb h ⟨h0.le, h2⟩, inner_add_right, real_inner_smul_right] at e2
  have e3 : h * ⟪w, a⟫ = h * ⟪w, b⟫ := by linear_combination -e1 - e2
  exact mul_left_cancel₀ h0.ne' e3

/-- Off the edges a turn is straight or a mirror reflection. -/
private theorem exists_mirror {x a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hcons : ∀ w ∈ tangent v x, ⟪w, a⟫ = ⟪w, b⟫) (hcard : (contactFaces v x).card ≤ 1) :
    a = b ∨ ∃ k, bary v k x = 0 ∧ (faceReflect v k).linearIsometryEquiv b = a := by
  by_cases hab : a = b
  · exact Or.inl hab
  right
  have hmemc (j : Face) (hj : j ∈ faces v x) : j ∈ contactFaces v x :=
    mem_contactFaces'.mpr (mem_faces.mp hj)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · refine absurd ?_ hab
    have h2 := hcons (a - b) fun j hj => by
      have h3 := hmemc j hj
      rw [Finset.card_eq_zero.mp h0] at h3
      exact absurd h3 (Finset.notMem_empty j)
    rw [← sub_eq_zero, ← inner_sub_right] at h2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
  refine ⟨k, mem_contactFaces'.mp (by simp [hk]), ?_⟩
  have htan (w : Point) (hw : ⟪grad v k, w⟫ = 0) : w ∈ tangent v x := fun j hj => by
    have h3 := hmemc j hj
    rw [hk, Finset.mem_singleton] at h3
    rwa [h3]
  have hmem : b - a ∈ (ℝ ∙ grad v k) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ grad v k)]
    refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
    rw [inner_sub_right, hcons w (htan w
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)), sub_self]
  have hspan : (ℝ ∙ (b - a)) = ℝ ∙ grad v k := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := fun h => by
      rw [h, zero_smul] at hc
      exact hab (sub_eq_zero.mp hc.symm).symm
    rw [← hc]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) _
  have h2 := Submodule.reflection_sub (v := b) (w := a) (by rw [ha, hb])
  have h3 : (ℝ ∙ (b - a))ᗮ = (ImageEvaluation.facePlane v k).direction := by
    rw [hspan, ImageEvaluation.facePlane, AffineSubspace.direction_mk']
  simp only [h3] at h2
  exact h2

/-- **The image law off the edges.** A periodic ray that never lies on two faces at once follows
the image law. -/
theorem followsImageLaw_of_card_le_one (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    (hcard : ∀ t, (contactFaces v (y t)).card ≤ 1) : FollowsImageLaw v y := by
  intro t
  obtain ⟨δ, a, b, hδ, ha, hb, hpre, hpost⟩ := exists_straight_germs hy t
  obtain ⟨M, hM, hfix, hMb⟩ : ∃ M ∈ contactGroup v (contactFaces v (y t)),
      M (y t) = y t ∧ M.linearIsometryEquiv b = a := by
    rcases exists_mirror ha hb (fun w hw => inner_eq_of_germ hy hδ hpre hpost hw) (hcard t) with
      h | ⟨k, hk, h⟩
    · exact ⟨1, one_mem _, rfl, h ▸ rfl⟩
    · exact ⟨faceReflect v k, Subgroup.subset_closure ⟨k, by simpa [contactFaces] using hk, rfl⟩,
        faceReflect_apply_of_bary hv hk, h⟩
  refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
  have h1 := hpre (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 := hpost (u - t) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [sub_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  have h3 : M (y t + (u - t) • b) = y t + (u - t) • a := by
    rw [add_comm, ← vadd_eq_add, M.map_vadd, hfix, map_smul, hMb, vadd_eq_add, add_comm]
  rw [h1, h2, h3, dist_eq_norm,
    show y t - (t - s) • a - (y t + (u - t) • a) = -((u - s) • a) by module, norm_neg,
    norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith [hs.2, hu.1])]

/-- **The faces met by nearby rays.** For all periodic rays near a path the faces that contain a
position are among the faces that contain some position of the path. -/
theorem eventually_contactFaces_subset (hL : 0 < L) (y : Path) :
    ∀ᶠ z : Path in 𝓝 y, Function.Periodic z L →
      ∀ t, ∃ s, contactFaces v (z t) ⊆ contactFaces v (y s) := by
  have hbary (k : Face) : Continuous (bary v k) := by
    unfold bary
    fun_prop
  have h1 : ∀ᶠ z : Path in 𝓝 y, ∀ t ∈ Icc 0 L, ∃ s,
      contactFaces v (z t) ⊆ contactFaces v (y s) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h2 : ∀ᶠ p : Path × ℝ in 𝓝 (y, t), ∀ k, bary v k (y t) ≠ 0 → bary v k (p.1 p.2) ≠ 0 := by
      refine eventually_all.mpr fun k => ?_
      by_cases hk : bary v k (y t) = 0
      · exact Eventually.of_forall fun _ h => absurd hk h
      · have h3 : Continuous fun p : Path × ℝ => bary v k (p.1 p.2) :=
          (hbary k).comp continuous_eval
        filter_upwards [h3.continuousAt.eventually_ne hk] with p hp _ using hp
    filter_upwards [h2] with p hp
    refine ⟨t, fun k hk => mem_contactFaces'.mpr ?_⟩
    by_contra h
    exact hp k h (mem_contactFaces'.mp hk)
  filter_upwards [h1] with z hz hper t
  obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ hL t
  rw [he]
  exact hz t' (Ico_subset_Icc_self ht')

end HearingTetrahedra.Wave.OrbitCover
