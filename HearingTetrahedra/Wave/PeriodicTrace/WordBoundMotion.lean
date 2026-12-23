import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.OrbitCover.MirrorPassage
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Motion of a ray that meets only the faces of a given set

Let `J` be a set of faces, `q` a point on all the faces of `J` and `N` the span of their
barycentric gradients.  While a normalized compressed ray meets no face outside `J`, its
momentum orthogonal to `N` is constant and the squared norm of the projection of `position - q`
onto `N` is a quadratic polynomial in time.  Edges and vertices are included: they are the cases
of two and three faces.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Set
open TetraGram hiding volume
open FourFacePaths CompressedRays OrbitCover
open scoped Topology RealInnerProductSpace ContDiff

variable {v : Tet} {Γ : ℝ → Phase v} {J : Finset Face}

/-- The span of the barycentric gradients of the faces in `J`. -/
def gradSpan (v : Tet) (J : Finset Face) : Submodule ℝ Point :=
  Submodule.span ℝ (grad v '' (J : Set Face))

/-- The gradient of a face in `J` lies in the gradient span. -/
theorem grad_mem_gradSpan {k : Face} (hk : k ∈ J) : grad v k ∈ gradSpan v J :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- At a point off all faces outside `J` the active faces belong to `J`. -/
theorem mem_of_bary_eq_zero {x : Point} (hx : x ∈ offFaces v J) {k : Face}
    (hk : bary v k x = 0) : k ∈ J := by
  by_contra h
  exact (hx k h).ne' hk

/-- Vectors orthogonal to the gradient span are tangent to every stratum met. -/
theorem mem_tangent_of_mem_orthogonal {x w : Point} (hx : x ∈ offFaces v J)
    (hw : w ∈ (gradSpan v J)ᗮ) : w ∈ tangent v x := fun _ hk =>
  Submodule.inner_right_of_mem_orthogonal
    (grad_mem_gradSpan (mem_of_bary_eq_zero hx (mem_faces.mp hk))) hw

/-- Pairing a projected vector with a gradient of the set does not see the projection. -/
theorem inner_grad_starProjection {k : Face} (hk : k ∈ J) (z : Point) :
    ⟪grad v k, (gradSpan v J).starProjection z⟫ = ⟪grad v k, z⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (grad_mem_gradSpan hk)]

/-- The barycentric coordinate of a face in `J` is the pairing of its gradient with the
projected displacement from a point of the face. -/
theorem inner_grad_displacement {q : Point} {k : Face} (hk : k ∈ J) (hq : bary v k q = 0)
    (x : Point) : ⟪grad v k, (gradSpan v J).starProjection (x - q)⟫ = bary v k x := by
  rw [inner_grad_starProjection hk, ← bary_sub, hq, sub_zero]

/-- The projected displacement from a common point of the faces is tangent. -/
theorem displacement_mem_tangent {x q : Point} (hx : x ∈ offFaces v J)
    (hq : ∀ k ∈ J, bary v k q = 0) :
    (gradSpan v J).starProjection (x - q) ∈ tangent v x := by
  intro k hk
  have h := mem_of_bary_eq_zero hx (mem_faces.mp hk)
  rw [inner_grad_displacement h (hq k h)]
  exact mem_faces.mp hk

private theorem fderiv_flow {Φ : Ambient → ℝ} {z : Ambient} {d : ℝ}
    (hs : ContDiffAt ℝ ∞ Φ z) (h : HasDerivAt (fun r : ℝ => Φ (z + r • flow z)) d 0) :
    fderiv ℝ Φ z (flow z) = d := by
  have h1 : HasDerivAt (fun r : ℝ => z + r • flow z) (flow z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flow z)).const_add z
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • flow z) := by
    rw [zero_smul, add_zero]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact (h2.comp_hasDerivAt 0 h1).unique h

private theorem flow_momentum (z : Ambient) (r : ℝ) : (z + r • flow z).2 = z.2 := by
  simp [flow]

private theorem flow_position (z : Ambient) (r : ℝ) :
    (z + r • flow z).1.1 = z.1.1 + r • z.2.1 := rfl

private theorem displacement_line (A : Point →L[ℝ] Point) (z : Ambient) (q : Point) :
    HasDerivAt (fun r : ℝ => A ((z + r • flow z).1.1 - q)) (A z.2.1) 0 := by
  have h : (fun r : ℝ => A ((z + r • flow z).1.1 - q)) =
      fun r => A (z.1.1 - q) + r • A z.2.1 := by
    funext r
    rw [flow_position, add_sub_right_comm, map_add, map_smul]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A z.2.1)).const_add (A (z.1.1 - q))

private theorem eq_affine_of_hasDerivAt {f : ℝ → ℝ} {c a b : ℝ}
    (h : ∀ u ∈ Icc a b, HasDerivAt f c u) : ∀ u ∈ Icc a b, f u = f a + c * (u - a) := by
  intro u hu
  have h1 := eq_left_of_deriv_zero (f := fun t => f t - c * (t - a)) (a := a) (b := b)
    (fun t ht => ((h t ht).fun_sub (((hasDerivAt_id t).sub_const a).const_mul c)).congr_deriv
      (by ring)) u hu
  simp only [sub_self, mul_zero, sub_zero] at h1
  linarith

/-- The momentum and position of a ray in a direction orthogonal to the gradient span are
those of a uniform motion while the ray meets no face outside `J`. -/
theorem tangential_motion (hΓ : Normalized v Γ) {w : Point} (hw : w ∈ (gradSpan v J)ᗮ)
    {a b : ℝ} (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v J) :
    ∀ t ∈ Icc a b, ⟪w, momentum Γ t⟫ = ⟪w, momentum Γ a⟫ ∧
      ⟪w, space (Γ t)⟫ = ⟪w, space (Γ a)⟫ + (t - a) * ⟪w, momentum Γ a⟫ := by
  have o1 : LocalObservable v (offFaces v J) fun z => ⟪w, z.2.1⟫ :=
    { smooth := fun _ _ _ _ =>
        (contDiff_const.inner ℝ (contDiff_fst.comp contDiff_snd)).contDiffAt
      invariant := fun z z' _ hz _ _ h => h.2.2.2 w (mem_tangent_of_mem_orthogonal hz hw) }
  have o2 : LocalObservable v (offFaces v J) fun _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩
  have o3 : LocalObservable v (offFaces v J) fun z => ⟪w, z.1.1⟫ :=
    { smooth := fun _ _ _ _ =>
        (contDiff_const.inner ℝ (contDiff_fst.comp contDiff_fst)).contDiffAt
      invariant := fun z z' _ _ _ _ h => by rw [h.1] }
  have c1 := eq_left_of_deriv_zero fun u hu =>
    o1.hasDerivAt_along o2 (isOpen_offFaces _) (fun z hz =>
      fderiv_flow (o1.smooth _ z.property.1 hz (punctured_shell z)) (by
        simp only [flow_momentum]
        exact hasDerivAt_const _ _)) hΓ (hW u hu)
  have c2 := eq_affine_of_hasDerivAt (f := along (fun z => ⟪w, z.1.1⟫) Γ)
    (c := ⟪w, momentum Γ a⟫) (a := a) (b := b) fun u hu => by
      have h1 := o3.hasDerivAt_along o1 (isOpen_offFaces _) (fun z hz =>
        fderiv_flow (o3.smooth _ z.property.1 hz (punctured_shell z)) (by
          have h := (hasDerivAt_const (0 : ℝ) w).inner ℝ
            (displacement_line (ContinuousLinearMap.id ℝ Point) z.val 0)
          simpa using h)) hΓ (hW u hu)
      exact h1.congr_deriv (c1 u hu)
  intro t ht
  refine ⟨c1 t ht, ?_⟩
  have h := c2 t ht
  simp only [along, lift_space] at h
  rw [h, mul_comm]

/-- While a ray meets no face outside `J`, the squared projected distance from a common
point of the faces of `J` is a quadratic polynomial in time whose leading coefficient is
the constant squared norm of the projected momentum. -/
theorem radial_motion (hΓ : Normalized v Γ) {q : Point} (hq : ∀ k ∈ J, bary v k q = 0)
    {a b : ℝ} (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v J) :
    ∃ m n : ℝ, ∀ t ∈ Icc a b,
      ‖(gradSpan v J).starProjection (momentum Γ t)‖ ^ 2 = n ∧
      ⟪(gradSpan v J).starProjection (space (Γ t) - q),
        (gradSpan v J).starProjection (momentum Γ t)⟫ = m + n * (t - a) ∧
      ‖(gradSpan v J).starProjection (space (Γ t) - q)‖ ^ 2 =
        ‖(gradSpan v J).starProjection (space (Γ a) - q)‖ ^ 2 + 2 * m * (t - a) +
          n * (t - a) ^ 2 := by
  set A := (gradSpan v J).starProjection with hA
  set B := (gradSpan v J)ᗮ.starProjection with hB
  have hAx (x y : Point) : ⟪A x, y⟫ = ⟪A x, A y⟫ := by
    rw [hA, Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ y)]
  have hsplit (z : Shell v) : ‖A z.val.2.1‖ ^ 2 = z.val.2.2 ^ 2 - ‖B z.val.2.1‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection z.val.2.1 (gradSpan v J)
    rw [z.property.2.2] at h
    rw [hA, hB]
    linarith
  have oB : LocalObservable v (offFaces v J) fun z => z.2.2 ^ 2 - ‖B z.2.1‖ ^ 2 :=
    { smooth := fun _ _ _ _ =>
        (((contDiff_snd.comp contDiff_snd).pow 2).sub
          ((B.contDiff.comp (contDiff_fst.comp contDiff_snd)).norm_sq ℝ)).contDiffAt
      invariant := fun z z' _ hz _ _ h => by
        have h1 : B z.2.1 = B z'.2.1 := by
          apply ext_inner_left ℝ
          intro u
          rw [hB, ← Submodule.inner_starProjection_left_eq_right,
            ← Submodule.inner_starProjection_left_eq_right]
          exact h.2.2.2 _ (mem_tangent_of_mem_orthogonal hz
            (Submodule.starProjection_apply_mem _ u))
        rw [h.2.2.1, h1] }
  have o0 : LocalObservable v (offFaces v J) fun _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩
  have hsm : ContDiff ℝ ∞ fun z : Ambient => A (z.1.1 - q) :=
    A.contDiff.comp ((contDiff_fst.comp contDiff_fst).sub contDiff_const)
  have oP : LocalObservable v (offFaces v J) fun z => ⟪A (z.1.1 - q), z.2.1⟫ :=
    { smooth := fun _ _ _ _ => (hsm.inner ℝ (contDiff_fst.comp contDiff_snd)).contDiffAt
      invariant := fun z z' _ hz _ _ h => by
        rw [← h.1]
        exact h.2.2.2 _ (displacement_mem_tangent hz hq) }
  have oR : LocalObservable v (offFaces v J) fun z => ‖A (z.1.1 - q)‖ ^ 2 :=
    { smooth := fun _ _ _ _ => (hsm.norm_sq ℝ).contDiffAt
      invariant := fun z z' _ _ _ _ h => by rw [h.1] }
  have cB := eq_left_of_deriv_zero fun u (hu : u ∈ Icc a b) =>
    oB.hasDerivAt_along o0 (isOpen_offFaces _) (fun z hz =>
      fderiv_flow (oB.smooth _ z.property.1 hz (punctured_shell z)) (by
        simp only [flow_momentum]
        exact hasDerivAt_const _ _)) hΓ (hW u hu)
  set n := along (fun z => z.2.2 ^ 2 - ‖B z.2.1‖ ^ 2) Γ a with hn
  have cP := eq_affine_of_hasDerivAt (f := along (fun z => ⟪A (z.1.1 - q), z.2.1⟫) Γ)
    (c := n) (a := a) (b := b) fun u hu => by
      have h1 := oP.hasDerivAt_along oB (isOpen_offFaces _) (fun z hz =>
        fderiv_flow (oP.smooth _ z.property.1 hz (punctured_shell z)) (by
          have h := (displacement_line A z.val q).inner ℝ (hasDerivAt_const (0 : ℝ) z.val.2.1)
          have e : ⟪A z.val.2.1, z.val.2.1⟫ = z.val.2.2 ^ 2 - ‖B z.val.2.1‖ ^ 2 := by
            rw [hAx, real_inner_self_eq_norm_sq, hsplit]
          rw [inner_zero_right, zero_add, e] at h
          simpa only [flow_momentum] using h)) hΓ (hW u hu)
      exact h1.congr_deriv (cB u hu)
  set m := along (fun z => ⟪A (z.1.1 - q), z.2.1⟫) Γ a with hm
  have hR (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt (along (fun z => ‖A (z.1.1 - q)‖ ^ 2) Γ)
      (2 * (m + n * (u - a))) u := by
    have h2 : LocalObservable v (offFaces v J) fun z => 2 * ⟪A (z.1.1 - q), z.2.1⟫ :=
      { smooth := fun z h1 h2 h3 => contDiffAt_const.mul (oP.smooth z h1 h2 h3)
        invariant := fun z z' h1 h2 h3 h4 h => by rw [oP.invariant z z' h1 h2 h3 h4 h] }
    have h1 := oR.hasDerivAt_along h2 (isOpen_offFaces _) (fun z hz =>
      fderiv_flow (oR.smooth _ z.property.1 hz (punctured_shell z)) (by
        have h := (displacement_line A z.val q).norm_sq
        simpa only [zero_smul, add_zero, ← hAx] using h)) hΓ (hW u hu)
    exact h1.congr_deriv (congrArg (fun r => 2 * r) (cP u hu))
  have cR : ∀ u ∈ Icc a b, along (fun z => ‖A (z.1.1 - q)‖ ^ 2) Γ u -
      (2 * m * (u - a) + n * (u - a) ^ 2) = along (fun z => ‖A (z.1.1 - q)‖ ^ 2) Γ a := by
    intro u hu
    have h := eq_left_of_deriv_zero (f := fun t => along (fun z => ‖A (z.1.1 - q)‖ ^ 2) Γ t -
      (2 * m * (t - a) + n * (t - a) ^ 2)) (a := a) (b := b) (fun t ht => by
        have h1 := (hasDerivAt_id t).sub_const a
        exact ((hR t ht).fun_sub ((h1.const_mul (2 * m)).fun_add
          ((h1.fun_pow 2).const_mul n))).congr_deriv (by simp; ring)) u hu
    simpa using h
  refine ⟨m, n, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [momentum, hsplit]
    have h := (cB t ht)
    simp only [along] at h
    rw [h]
  · have h := cP t ht
    simp only [along, lift_space] at h
    rw [← hAx, momentum, h]
  · have h := cR t ht
    simp only [along, lift_space] at h
    linarith

end HearingTetrahedra.Wave.PeriodicTrace
