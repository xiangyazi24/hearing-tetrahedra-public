import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.OrbitCover.MirrorTriangle

/-!
# Passage of a compressed ray at one face

While a compressed ray can touch only one face, its motion parallel to this face is uniform, and
the square of its distance to the face is the square of an affine function of the time. So the
ray is straight, or it is reflected once in the plane of the face. No reflections are counted.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {Γ : ℝ → Phase v}

/-- The momentum of the chosen covector along a ray. -/
def momentum (Γ : ℝ → Phase v) (u : ℝ) : Point := (lift (Γ u)).val.2.1

/-- The momentum of a normalized ray has norm one. -/
theorem norm_momentum (hΓ : Normalized v Γ) (u : ℝ) : ‖momentum Γ u‖ = 1 := by
  have h1 := (lift (Γ u)).property.2.2
  rw [lift_freq, (hΓ.1 u).2] at h1
  rw [momentum]
  nlinarith [norm_nonneg (lift (Γ u)).val.2.1]

/-- The linear part of the reflection in a face. -/
def reflectDir (v : Tet) (m : Face) (p : Point) : Point :=
  p - (2 * ⟪grad v m, p⟫ / ‖grad v m‖ ^ 2) • grad v m

/-- A function whose derivative vanishes on an interval is constant there. -/
theorem eq_left_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u ∈ Icc a b, HasDerivAt f 0 u) : ∀ u ∈ Icc a b, f u = f a :=
  constant_of_has_deriv_right_zero (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    fun u hu => (h u (Ico_subset_Icc_self hu)).hasDerivWithinAt

private theorem deriv_of_line {Φ : Ambient → ℝ} {z : Ambient} {d : ℝ} (hs : ContDiffAt ℝ ∞ Φ z)
    (h : HasDerivAt (fun h : ℝ => Φ (z + h • flow z)) d 0) : fderiv ℝ Φ z (flow z) = d := by
  have h1 : HasDerivAt (fun h : ℝ => z + h • flow z) (flow z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flow z)).const_add z
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • flow z) := by
    rw [zero_smul, add_zero]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact (h2.comp_hasDerivAt 0 h1).unique h

private theorem line_mom (z : Ambient) (h : ℝ) : (z + h • flow z).2 = z.2 := by
  simp [flow]

private theorem line_pos (z : Ambient) (w : Point) :
    HasDerivAt (fun h : ℝ => ⟪w, (z + h • flow z).1.1⟫) ⟪w, z.2.1⟫ 0 := by
  have h1 : (fun h : ℝ => ⟪w, (z + h • flow z).1.1⟫) = fun h => ⟪w, z.1.1⟫ + h * ⟪w, z.2.1⟫ := by
    funext h
    change ⟪w, z.1.1 + h • z.2.1⟫ = _
    rw [inner_add_right, real_inner_smul_right]
  rw [h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪w, z.2.1⟫).const_add ⟪w, z.1.1⟫

private theorem line_bary (z : Ambient) (m : Face) :
    HasDerivAt (fun h : ℝ => bary v m (z + h • flow z).1.1) ⟪grad v m, z.2.1⟫ 0 := by
  have h1 : (fun h : ℝ => bary v m (z + h • flow z).1.1) =
      fun h => bary v m z.1.1 + h * ⟪grad v m, z.2.1⟫ := by
    funext h
    change bary v m (z.1.1 + h • z.2.1) = _
    have h2 := bary_sub v m (z.1.1 + h • z.2.1) z.1.1
    rw [add_sub_cancel_left, real_inner_smul_right] at h2
    linarith
  rw [h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪grad v m, z.2.1⟫).const_add (bary v m z.1.1)

private theorem contDiff_mom (w : Point) : ContDiff ℝ ∞ fun z : Ambient => ⟪w, z.2.1⟫ :=
  (contDiff_const (c := w)).inner ℝ (contDiff_fst.comp contDiff_snd)

private theorem contDiff_bary (m : Face) : ContDiff ℝ ∞ fun z : Ambient => bary v m z.1.1 := by
  have h1 : ContDiff ℝ ∞ fun z : Ambient => z.1.1 := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : Ambient => ⟪grad v m, z.1.1 - v 0⟫ :=
    (contDiff_const (c := grad v m)).inner ℝ (h1.sub contDiff_const)
  unfold bary
  exact contDiff_const.add h2

/-- Only one face can be active at a position off the other faces. -/
private theorem tangent_of_orthogonal {m : Face} {w x : Point} (hw : ⟪grad v m, w⟫ = 0)
    (hx : x ∈ offFaces v {m}) : w ∈ tangent v x := fun n hn => by
  by_cases h : n = m
  · rw [h, hw]
  · exact absurd (mem_faces.mp hn) (hx n h).ne'

/-- Motion parallel to a face while only this face can be active. -/
theorem parallel_motion (hΓ : Normalized v Γ) {m : Face} {w : Point}
    (hw : ⟪grad v m, w⟫ = 0) {a b : ℝ}
    (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v {m}) :
    ∀ t ∈ Icc a b, ⟪w, momentum Γ t⟫ = ⟪w, momentum Γ a⟫ ∧
      ⟪w, space (Γ t)⟫ = ⟪w, space (Γ a)⟫ + (t - a) * ⟪w, momentum Γ a⟫ := by
  have o1 : LocalObservable v (offFaces v {m}) fun z => ⟪w, z.2.1⟫ :=
    { smooth := fun _ _ _ _ => (contDiff_mom w).contDiffAt
      invariant := fun z z' _ hz _ _ h => h.2.2.2 w (tangent_of_orthogonal hw hz) }
  have o2 : LocalObservable v (offFaces v {m}) fun _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩
  have o3 : LocalObservable v (offFaces v {m}) fun z => ⟪w, z.1.1⟫ :=
    { smooth := fun _ _ _ _ =>
        ((contDiff_const (c := w)).inner ℝ (contDiff_fst.comp contDiff_fst)).contDiffAt
      invariant := fun z z' _ _ _ _ h => by rw [h.1] }
  have c1 := eq_left_of_deriv_zero fun u hu =>
    o1.hasDerivAt_along o2 (isOpen_offFaces {m}) (fun z hz =>
      deriv_of_line (o1.smooth _ z.property.1 hz (punctured_shell z)) (by
        simp only [line_mom]
        exact hasDerivAt_const _ _)) hΓ (hW u hu)
  have hpos (t : ℝ) : along (fun z => ⟪w, z.1.1⟫) Γ t = ⟪w, space (Γ t)⟫ := by
    rw [along, lift_space]
  have c2 := eq_left_of_deriv_zero
    (f := fun t => along (fun z => ⟪w, z.1.1⟫) Γ t - ⟪w, momentum Γ a⟫ * t) fun u hu => by
      have h1 := o3.hasDerivAt_along o1 (isOpen_offFaces {m}) (fun z hz =>
        deriv_of_line (o3.smooth _ z.property.1 hz (punctured_shell z)) (line_pos z.val w))
        hΓ (hW u hu)
      refine (h1.fun_sub ((hasDerivAt_id u).const_mul _)).congr_deriv ?_
      rw [c1 u hu, mul_one]
      exact sub_self _
  intro t ht
  refine ⟨c1 t ht, ?_⟩
  have h1 := c2 t ht
  simp only [hpos] at h1
  linarith

/-- The distance to a face while only this face can be active: its square and its product with
the normal momentum are those of a uniform motion. -/
theorem normal_motion (hΓ : Normalized v Γ) {m : Face} (hg : grad v m ≠ 0) {a b : ℝ}
    (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v {m}) :
    ∀ t ∈ Icc a b,
      bary v m (space (Γ t)) * ⟪grad v m, momentum Γ t⟫ =
        ⟪grad v m, momentum Γ a⟫ *
          (bary v m (space (Γ a)) + (t - a) * ⟪grad v m, momentum Γ a⟫) ∧
      bary v m (space (Γ t)) ^ 2 =
        (bary v m (space (Γ a)) + (t - a) * ⟪grad v m, momentum Γ a⟫) ^ 2 := by
  have hn : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hn₀ : ‖grad v m‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  let T : Point → Point := fun p => p - (⟪grad v m, p⟫ / ‖grad v m‖ ^ 2) • grad v m
  have hT (p : Point) : ⟪grad v m, T p⟫ = 0 := by
    simp only [T]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn,
      sub_self]
  have hTn (p : Point) : ‖grad v m‖ ^ 2 * (‖p‖ ^ 2 - ‖T p‖ ^ 2) = ⟪grad v m, p⟫ ^ 2 := by
    simp only [T]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm (grad v m) p]
    field_simp
    ring
  have hTs : ContDiff ℝ ∞ fun z : Ambient => T z.2.1 :=
    (contDiff_fst.comp contDiff_snd).sub (((contDiff_mom _).div_const _).smul contDiff_const)
  let N : Ambient → ℝ := fun z => ‖grad v m‖ ^ 2 * (z.2.2 ^ 2 - ‖T z.2.1‖ ^ 2)
  have hN (z : Shell v) : N z.val = ⟪grad v m, z.val.2.1⟫ ^ 2 := by
    simp only [N]
    rw [← z.property.2.2, hTn]
  have oN : LocalObservable v (offFaces v {m}) N :=
    { smooth := fun _ _ _ _ => (contDiff_const.mul
        (((contDiff_snd.comp contDiff_snd).pow 2).sub (hTs.norm_sq ℝ))).contDiffAt
      invariant := fun z z' _ hz _ _ h => by
        have h1 : T z.2.1 - T z'.2.1 = 0 := by
          have h2 : ⟪grad v m, T z.2.1 - T z'.2.1⟫ = 0 := by
            rw [inner_sub_right, hT, hT, sub_self]
          have h3 : T z.2.1 - T z'.2.1 = z.2.1 - z'.2.1 -
              ((⟪grad v m, z.2.1⟫ - ⟪grad v m, z'.2.1⟫) / ‖grad v m‖ ^ 2) • grad v m := by
            simp only [T]
            module
          rw [← inner_self_eq_zero (𝕜 := ℝ)]
          nth_rewrite 2 [h3]
          rw [inner_sub_right, real_inner_smul_right, real_inner_comm (grad v m), h2, mul_zero,
            sub_zero, inner_sub_right, h.2.2.2 _ (tangent_of_orthogonal h2 hz), sub_self]
        simp only [N]
        rw [sub_eq_zero.mp h1, h.2.2.1] }
  have oz : LocalObservable v (offFaces v {m}) fun _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩
  let M : Ambient → ℝ := fun z => bary v m z.1.1 * ⟪grad v m, z.2.1⟫
  have oM : LocalObservable v (offFaces v {m}) M :=
    { smooth := fun _ _ _ _ => ((contDiff_bary m).mul (contDiff_mom _)).contDiffAt
      invariant := fun z z' _ hz _ _ h => by
        simp only [M]
        rw [← h.1]
        by_cases h0 : bary v m z.1.1 = 0
        · rw [h0, zero_mul, zero_mul]
        · rw [h.2.2.2 (grad v m) fun n hn => ?_]
          by_cases h1 : n = m
          · rw [h1] at hn
            exact absurd (mem_faces.mp hn) h0
          · exact absurd (mem_faces.mp hn) (hz n h1).ne' }
  let H : Ambient → ℝ := fun z => bary v m z.1.1 ^ 2
  have oH : LocalObservable v (offFaces v {m}) H :=
    { smooth := fun _ _ _ _ => ((contDiff_bary m).pow 2).contDiffAt
      invariant := fun z z' _ _ _ _ h => by
        simp only [H]
        rw [h.1] }
  have oM2 : LocalObservable v (offFaces v {m}) fun z => 2 * M z :=
    { smooth := fun z h1 h2 h3 => contDiffAt_const.mul (oM.smooth z h1 h2 h3)
      invariant := fun z z' h1 h2 h3 h4 h5 => by rw [oM.invariant z z' h1 h2 h3 h4 h5] }
  have hop := isOpen_offFaces (v := v) {m}
  set η := ⟪grad v m, momentum Γ a⟫
  set h₀ := bary v m (space (Γ a))
  have eN : along N Γ a = η ^ 2 := hN _
  have eM (t : ℝ) : along M Γ t = bary v m (space (Γ t)) * ⟪grad v m, momentum Γ t⟫ := by
    simp only [along, M]
    rw [lift_space, momentum]
  have eH (t : ℝ) : along H Γ t = bary v m (space (Γ t)) ^ 2 := by
    simp only [along, H]
    rw [lift_space]
  have cN := eq_left_of_deriv_zero fun u hu =>
    oN.hasDerivAt_along oz hop (fun z hz =>
      deriv_of_line (oN.smooth _ z.property.1 hz (punctured_shell z)) (by
        simp only [N, line_mom]
        exact hasDerivAt_const _ _)) hΓ (hW u hu)
  have dM (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt (along M Γ) (η ^ 2) u := by
    have h1 := oM.hasDerivAt_along oN hop (fun z hz =>
      deriv_of_line (oM.smooth _ z.property.1 hz (punctured_shell z)) (by
        simp only [M, line_mom]
        refine ((line_bary z.val m).mul_const _).congr_deriv ?_
        rw [hN]
        ring)) hΓ (hW u hu)
    rwa [cN u hu, eN] at h1
  have cM (u : ℝ) (hu : u ∈ Icc a b) : along M Γ u = η * (h₀ + (u - a) * η) := by
    have h1 := eq_left_of_deriv_zero (f := fun t => along M Γ t - η ^ 2 * t) (fun u hu =>
      ((dM u hu).fun_sub ((hasDerivAt_id u).const_mul _)).congr_deriv (by ring)) u hu
    have h2 : along M Γ a = h₀ * η := eM a
    rw [h2] at h1
    linarith
  have dH (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (along H Γ) (2 * (η * (h₀ + (u - a) * η))) u := by
    have h1 := oH.hasDerivAt_along oM2 hop (fun z hz =>
      deriv_of_line (oH.smooth _ z.property.1 hz (punctured_shell z)) (by
        simp only [H]
        refine ((line_bary z.val m).pow 2).congr_deriv ?_
        simp only [M, zero_smul, add_zero]
        norm_num
        ring)) hΓ (hW u hu)
    rw [← cM u hu]
    exact h1
  have cH (u : ℝ) (hu : u ∈ Icc a b) : along H Γ u = (h₀ + (u - a) * η) ^ 2 := by
    have h2 (t : ℝ) : HasDerivAt (fun t => (h₀ + (t - a) * η) ^ 2)
        (2 * (η * (h₀ + (t - a) * η))) t := by
      have h3 : HasDerivAt (fun t => h₀ + (t - a) * η) (1 * η) t :=
        (((hasDerivAt_id t).sub_const a).mul_const η).const_add h₀
      refine (h3.fun_pow 2).congr_deriv ?_
      norm_num
      ring
    have h1 := eq_left_of_deriv_zero (f := fun t => along H Γ t - (h₀ + (t - a) * η) ^ 2)
      (fun u hu => ((dH u hu).fun_sub (h2 u)).congr_deriv (sub_self _)) u hu
    simp only [sub_self, zero_mul, add_zero] at h1
    have h3 : along H Γ a = h₀ ^ 2 := eH a
    rw [h3, sub_self] at h1
    linarith
  exact fun t ht => ⟨by rw [← eM, cM t ht], by rw [← eH, cH t ht]⟩

/-- A vector that is orthogonal to the complement of `g` and to `g` is zero. -/
theorem eq_of_inner {g x y : Point} (h1 : ∀ w, ⟪g, w⟫ = 0 → ⟪w, x⟫ = ⟪w, y⟫)
    (h2 : ⟪g, x⟫ = ⟪g, y⟫) : x = y := by
  have h3 := h1 (x - y) (by rw [inner_sub_right, h2, sub_self])
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, h3, sub_self]

/-- A ray that touches one face between two times at which it is off this face, and that is off
the other faces, is reflected once in the plane of the face. -/
theorem mirror_passage (hΓ : Normalized v Γ) {m : Face} (hg : grad v m ≠ 0) {a b c : ℝ}
    (hc : c ∈ Icc a b) (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v {m})
    (ha : 0 < bary v m (space (Γ a))) (hb : 0 < bary v m (space (Γ b)))
    (ht : bary v m (space (Γ c)) = 0) :
    momentum Γ b = reflectDir v m (momentum Γ a) ∧
      space (Γ b) = reflectFace v m (space (Γ a) + (b - a) • momentum Γ a) := by
  have hab : a ≤ b := hc.1.trans hc.2
  have hbm := right_mem_Icc.mpr hab
  have hn : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have k1 := (normal_motion hΓ hg hW c hc).2
  obtain ⟨k2, k3⟩ := normal_motion hΓ hg hW b hbm
  set η := ⟪grad v m, momentum Γ a⟫ with hη
  set h₀ := bary v m (space (Γ a)) with hh₀
  rw [ht, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at k1
  have hneg : η < 0 := by
    by_contra h
    push Not at h
    linarith [mul_nonneg (sub_nonneg.mpr hc.1) h]
  have hle : h₀ + (b - a) * η ≤ 0 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hc.2) (neg_nonneg.mpr hneg.le)
    linarith
  have eb : bary v m (space (Γ b)) = -(h₀ + (b - a) * η) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp k3).resolve_left fun h => by linarith
  have ep : ⟪grad v m, momentum Γ b⟫ = -η := by
    apply mul_left_cancel₀ hb.ne'
    rw [k2, eb]
    ring
  have par (w : Point) (hw : ⟪grad v m, w⟫ = 0) := parallel_motion hΓ hw hW b hbm
  have hbary (x p : Point) : bary v m (x + p) = bary v m x + ⟪grad v m, p⟫ := by
    have h2 := bary_sub v m (x + p) x
    rw [add_sub_cancel_left] at h2
    linarith
  constructor
  · apply eq_of_inner (g := grad v m)
    · intro w hw
      rw [(par w hw).1, reflectDir, inner_sub_right, real_inner_smul_right, real_inner_comm,
        real_inner_comm (grad v m) w, hw, mul_zero, sub_zero, real_inner_comm]
    · rw [ep, reflectDir, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hn, ← hη]
      ring
  · apply eq_of_inner (g := grad v m)
    · intro w hw
      have hw' : ⟪w, grad v m⟫ = 0 := by rw [real_inner_comm, hw]
      rw [(par w hw).2, reflectFace, inner_sub_right, real_inner_smul_right, hw', mul_zero,
        sub_zero, inner_add_right, real_inner_smul_right]
    · have h1 := bary_sub v m (space (Γ b)) (reflectFace v m (space (Γ a) + (b - a) • momentum Γ a))
      rw [← sub_eq_zero, ← inner_sub_right, ← h1, reflectFace, sub_eq_add_neg _ (_ • grad v m),
        ← neg_smul, hbary, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul,
        div_mul_cancel₀ _ hn, hbary, real_inner_smul_right, eb]
      ring

end HearingTetrahedra.Wave.OrbitCover
