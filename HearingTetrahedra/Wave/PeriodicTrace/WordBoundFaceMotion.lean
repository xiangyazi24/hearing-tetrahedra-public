import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed

/-!
# Affine spatial motion in an interior gap

A normalized compressed ray with no active faces has constant momentum in every spatial
direction.  Its position is therefore affine in physical time throughout the gap.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {Γ : ℝ → Phase v}

private theorem fderiv_position_inner (w : Point) (z : Ambient) :
    fderiv ℝ (fun z : Ambient => ⟪z.1.1, w⟫) z (flow z) = ⟪z.2.1, w⟫ := by
  let ℓ : Ambient →L[ℝ] ℝ := ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ Point ℝ)).comp
    (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))
  have h1 : (fun z : Ambient => ⟪z.1.1, w⟫) = ℓ := by
    funext z
    exact real_inner_comm w z.1.1
  rw [h1, ℓ.fderiv]
  exact real_inner_comm z.2.1 w

private theorem positionObservable (W : Set Point) (w : Point) :
    LocalObservable v W fun z => ⟪z.1.1, w⟫ where
  smooth _ _ _ _ :=
    ((contDiff_fst.comp contDiff_fst).inner ℝ contDiff_const).contDiffAt
  invariant z z' _ _ _ _ h := by rw [h.1]

private theorem along_position_inner (w : Point) (u : ℝ) :
    along (fun z => ⟪z.1.1, w⟫) Γ u = ⟪space (Γ u), w⟫ := by
  rw [along, lift_space]

/-- On an interval with no active faces, the spatial position of a normalized
ray is an affine function of physical time. -/
theorem affine_space_of_no_faces (hΓ : Normalized v Γ) {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ t ∈ Icc (-δ) δ, space (Γ t) ∈ offFaces v ∅) :
    ∃ p : Point, ∀ t ∈ Icc (-δ) δ, space (Γ t) = space (Γ 0) + t • p := by
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  refine ⟨(lift (Γ 0)).val.2.1, ?_⟩
  intro t ht
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left, real_inner_smul_left]
  let o1 : LocalObservable v (offFaces v ∅) fun z => ⟪z.2.1, w⟫ :=
    { smooth := fun _ _ _ _ =>
        ((contDiff_fst.comp contDiff_snd).inner ℝ contDiff_const).contDiffAt
      invariant := fun z z' _ hz _ _ h => by
        have h1 : w ∈ tangent v z.1.1 := fun k hk => by
          have hk0 : k ∉ (∅ : Set Face) := by simp
          exfalso
          exact (hz k hk0).ne' (mem_faces.mp hk)
        rw [real_inner_comm, h.2.2.2 w h1, real_inner_comm] }
  let o2 : LocalObservable v (offFaces v ∅) fun _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩
  have d1 (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      HasDerivAt (along (fun z => ⟪z.2.1, w⟫) Γ) 0 u := by
    refine o1.hasDerivAt_along o2 (isOpen_offFaces ∅) (fun z _ => ?_) hΓ (hW u hu)
    let ℓ : Ambient →L[ℝ] ℝ := ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ Point ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Point × ℝ) (Point × ℝ))
    have h1 : (fun z : Ambient => ⟪z.2.1, w⟫) = ℓ := by
      funext z
      exact real_inner_comm w z.2.1
    rw [h1, ℓ.fderiv]
    simp [ℓ, flow]
  have c1 := constant_of_has_deriv_right_zero
    (fun u hu => (d1 u hu).continuousAt.continuousWithinAt)
    (fun u hu => (d1 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  let m := along (fun z => ⟪z.2.1, w⟫) Γ 0
  have d2 (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      HasDerivAt (fun t => ⟪space (Γ t), w⟫ - m * t) 0 u := by
    have h1 := (positionObservable (offFaces v ∅) w).hasDerivAt_along o1
      (isOpen_offFaces ∅) (fun z _ => fderiv_position_inner w z.val) hΓ (hW u hu)
    have hc : along (fun z => ⟪z.2.1, w⟫) Γ u = m := by
      dsimp only [m]
      rw [c1 u hu, c1 0 h0]
    rw [hc] at h1
    have h3 : along (fun z => ⟪z.1.1, w⟫) Γ = fun t => ⟪space (Γ t), w⟫ :=
      funext fun t => along_position_inner w t
    rw [h3] at h1
    exact (h1.fun_sub ((hasDerivAt_id u).const_mul m)).congr_deriv (by simp)
  have c2 := constant_of_has_deriv_right_zero
    (fun u hu => (d2 u hu).continuousAt.continuousWithinAt)
    (fun u hu => (d2 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  have he := (c2 t ht).trans (c2 0 h0).symm
  have hm : m = ⟪(lift (Γ 0)).val.2.1, w⟫ := rfl
  rw [hm] at he
  simp only [mul_zero, sub_zero] at he
  linarith

/-- On every interior interval `[a,b]`, the spatial position is affine in
physical time. -/
theorem affine_space_of_no_faces_between (hΓ : Normalized v Γ) {a b : ℝ} (hab : a < b)
    (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v ∅) :
    ∃ q p : Point, ∀ t ∈ Icc a b, space (Γ t) = q + t • p := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hrec : ∀ u ∈ Icc (-δ) δ, space (recenter c Γ u) ∈ offFaces v ∅ := by
    intro u hu
    rw [recenter, space_D]
    apply hW (u + c)
    constructor <;> dsimp [c, δ] at * <;> linarith [hu.1, hu.2]
  obtain ⟨p, hp⟩ := affine_space_of_no_faces (normalized_recenter c hΓ) hδ hrec
  refine ⟨space (Γ c) - c • p, p, ?_⟩
  intro t ht
  have hu : t - c ∈ Icc (-δ) δ := by
    constructor <;> dsimp [c, δ] at * <;> linarith [ht.1, ht.2]
  have h := hp (t - c) hu
  simp only [recenter, space_D, sub_add_cancel, zero_add] at h
  rw [h]
  module

end HearingTetrahedra.Wave.OrbitCover
