import HearingTetrahedra.Wave.OrbitCover.EdgePassage
import HearingTetrahedra.Wave.OrbitCover.MirrorPassage

/-!
# The holonomy of a closed ray that misses the active edge

A closed ray that turns about the active edge and is reflected once in each mirror face is the
axis of a screw motion, and its length is the translation length. The foot on the active edge is
moved by the same distance, so it lies on the axis. This is impossible for a ray with nonzero
angular momentum about the edge.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {W : Set Point}

/-- The reflection of a sum. -/
theorem reflectFace_add (m : Face) (x p : Point) :
    reflectFace v m (x + p) = reflectFace v m x + reflectDir v m p := by
  have h1 : bary v m (x + p) = bary v m x + ⟪grad v m, p⟫ := by
    have h2 := bary_sub v m (x + p) x
    rw [add_sub_cancel_left] at h2
    linarith
  rw [reflectFace, reflectFace, reflectDir, h1, mul_add, add_div]
  module

/-- The reflection of a sum of directions. -/
theorem reflectDir_add (m : Face) (p q : Point) :
    reflectDir v m (p + q) = reflectDir v m p + reflectDir v m q := by
  rw [reflectDir, reflectDir, reflectDir, inner_add_right, mul_add, add_div]
  module

/-- The reflection of a multiple of a direction. -/
theorem reflectDir_smul (m : Face) (r : ℝ) (p : Point) :
    reflectDir v m (r • p) = r • reflectDir v m p := by
  rw [reflectDir, reflectDir, real_inner_smul_right]
  module

/-- The reflection of directions preserves inner products. -/
theorem inner_reflectDir {m : Face} (hg : grad v m ≠ 0) (p q : Point) :
    ⟪reflectDir v m p, reflectDir v m q⟫ = ⟪p, q⟫ := by
  have hn : ‖grad v m‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  simp only [reflectDir, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (grad v m) p]
  field_simp
  ring

/-- The reflection of directions is an involution. -/
theorem reflectDir_reflectDir {m : Face} (hg : grad v m ≠ 0) (p : Point) :
    reflectDir v m (reflectDir v m p) = p := by
  refine ext_inner_right ℝ fun w => ?_
  have hn : ‖grad v m‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  simp only [reflectDir, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

namespace EdgeWedge

variable (D : EdgeWedge v W)

/-- The inner product in the coordinates of the edge. -/
theorem inner_eq (x y : Point) :
    ⟪x, y⟫ = ⟪x, D.a⟫ * ⟪y, D.a⟫ + ⟪x, D.b⟫ * ⟪y, D.b⟫ + ⟪x, D.e⟫ * ⟪y, D.e⟫ := by
  have h1 := D.norm_sq (x + y)
  rw [norm_add_sq_real, D.norm_sq x, D.norm_sq y] at h1
  simp only [inner_add_left] at h1
  linarith

/-- The volume form in the coordinates of the edge. -/
def vol (x y z : Point) : ℝ :=
  ⟪x, D.a⟫ * (⟪y, D.b⟫ * ⟪z, D.e⟫ - ⟪y, D.e⟫ * ⟪z, D.b⟫) -
    ⟪x, D.b⟫ * (⟪y, D.a⟫ * ⟪z, D.e⟫ - ⟪y, D.e⟫ * ⟪z, D.a⟫) +
    ⟪x, D.e⟫ * (⟪y, D.a⟫ * ⟪z, D.b⟫ - ⟪y, D.b⟫ * ⟪z, D.a⟫)

/-- A reflection changes the sign of the volume form. -/
theorem vol_reflectDir {m : Face} (hg : grad v m ≠ 0) (x y z : Point) :
    D.vol (reflectDir v m x) (reflectDir v m y) (reflectDir v m z) = -D.vol x y z := by
  have hn : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have h1 := D.norm_sq (grad v m)
  have ex := D.inner_eq (grad v m) x
  have ey := D.inner_eq (grad v m) y
  have ez := D.inner_eq (grad v m) z
  simp only [vol, reflectDir, inner_sub_left, real_inner_smul_left]
  rw [ex, ey, ez]
  set N := ‖grad v m‖ ^ 2
  set g₁ := ⟪grad v m, D.a⟫
  set g₂ := ⟪grad v m, D.b⟫
  set g₃ := ⟪grad v m, D.e⟫
  have h2 : (g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2) / N = 1 := by rw [← h1, div_self hn]
  linear_combination (-2 * (⟪x, D.a⟫ * (⟪y, D.b⟫ * ⟪z, D.e⟫ - ⟪y, D.e⟫ * ⟪z, D.b⟫) -
    ⟪x, D.b⟫ * (⟪y, D.a⟫ * ⟪z, D.e⟫ - ⟪y, D.e⟫ * ⟪z, D.a⟫) +
    ⟪x, D.e⟫ * (⟪y, D.a⟫ * ⟪z, D.b⟫ - ⟪y, D.b⟫ * ⟪z, D.a⟫))) * h2

/-- The only vector that is orthogonal to two independent vectors and coplanar with them is
zero. -/
theorem eq_zero_of_vol {d p h : Point} (h1 : ⟪d, p⟫ = 0) (h2 : ⟪d, h⟫ = 0)
    (h3 : D.vol d p h = 0) (h4 : ⟪p, D.a⟫ * ⟪h, D.b⟫ - ⟪p, D.b⟫ * ⟪h, D.a⟫ ≠ 0) : d = 0 := by
  rw [D.inner_eq] at h1 h2
  rw [vol] at h3
  have h5 := D.norm_sq d
  set c₁ := ⟪p, D.b⟫ * ⟪h, D.e⟫ - ⟪p, D.e⟫ * ⟪h, D.b⟫ with hc₁
  set c₂ := ⟪p, D.a⟫ * ⟪h, D.e⟫ - ⟪p, D.e⟫ * ⟪h, D.a⟫ with hc₂
  set c₃ := ⟪p, D.a⟫ * ⟪h, D.b⟫ - ⟪p, D.b⟫ * ⟪h, D.a⟫ with hc₃
  have e1 : ⟪d, D.b⟫ * c₃ + ⟪d, D.e⟫ * c₂ = 0 := by
    rw [hc₃, hc₂]
    linear_combination ⟪p, D.a⟫ * h2 - ⟪h, D.a⟫ * h1
  have e2 : ⟪d, D.e⟫ * c₁ - ⟪d, D.a⟫ * c₃ = 0 := by
    rw [hc₃, hc₁]
    linear_combination ⟪p, D.b⟫ * h2 - ⟪h, D.b⟫ * h1
  have e3 : ⟪d, D.a⟫ * c₂ + ⟪d, D.b⟫ * c₁ = 0 := by
    rw [hc₂, hc₁]
    linear_combination -⟪p, D.e⟫ * h2 + ⟪h, D.e⟫ * h1
  have e4 : ‖d‖ ^ 2 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) = 0 := by
    rw [h5]
    linear_combination (⟪d, D.a⟫ * c₁ - ⟪d, D.b⟫ * c₂ + ⟪d, D.e⟫ * c₃) * h3 +
      (⟪d, D.b⟫ * c₃ + ⟪d, D.e⟫ * c₂) * e1 + (⟪d, D.e⟫ * c₁ - ⟪d, D.a⟫ * c₃) * e2 +
      (⟪d, D.a⟫ * c₂ + ⟪d, D.b⟫ * c₁) * e3
  have e5 : 0 < c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by positivity
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp e4).resolve_right e5.ne'))

/-- There is no closed ray with one reflection in each of two faces that turns about the edge
with nonzero angular momentum, if its length is the length of the unfolded chord of the foot. -/
theorem no_screw (hv : AffineIndependent ℝ v) {k l : Face} {L δ s r : ℝ} {u p U q : Point}
    (ha : ⟪D.e, D.a⟫ = 0) (hb : ⟪D.e, D.b⟫ = 0) (he : ⟪D.e, D.e⟫ = 1)
    (hgram : 0 < ‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2 - ⟪grad v k, grad v l⟫ ^ 2)
    (hedge : ¬(⟪grad v k, D.e⟫ = 0 ∧ ⟪grad v l, D.e⟫ = 0))
    (hsize : dist (reflectFace v k D.foot) (reflectFace v l D.foot) = L)
    (hp : ‖p‖ = 1) (hL : 2 * δ + s + r = L)
    (E₁ : ⟪U - D.foot, q⟫ = ⟪u - D.foot, p⟫ + 2 * δ) (E₂ : ⟪q, D.e⟫ = ⟪p, D.e⟫)
    (E₃ : ⟪U - D.foot, D.e⟫ = ⟪u - D.foot, D.e⟫ + 2 * δ * ⟪p, D.e⟫)
    (E₄ : ⟪U - D.foot, D.a⟫ * ⟪q, D.b⟫ - ⟪U - D.foot, D.b⟫ * ⟪q, D.a⟫ =
      ⟪u - D.foot, D.a⟫ * ⟪p, D.b⟫ - ⟪u - D.foot, D.b⟫ * ⟪p, D.a⟫)
    (E₅ : ⟪u - D.foot, D.a⟫ * ⟪p, D.b⟫ - ⟪u - D.foot, D.b⟫ * ⟪p, D.a⟫ ≠ 0)
    (H₁ : p = reflectDir v l (reflectDir v k q))
    (H₂ : u = reflectFace v l (reflectFace v k (U + s • q) + r • reflectDir v k q)) : False := by
  have hk := grad_ne_zero hv k
  have hl := grad_ne_zero hv l
  let M : Point → Point := fun x => reflectDir v l (reflectDir v k x)
  have M_inner (x y : Point) : ⟪M x, M y⟫ = ⟪x, y⟫ := by
    simp only [M]
    rw [inner_reflectDir hl, inner_reflectDir hk]
  have M_vol (x y z : Point) : D.vol (M x) (M y) (M z) = D.vol x y z := by
    simp only [M]
    rw [D.vol_reflectDir hl, D.vol_reflectDir hk, neg_neg]
  have H₁' : p = M q := H₁
  have H₂' : u = reflectFace v l (reflectFace v k U) + (s + r) • p := by
    rw [H₂, reflectFace_add k, reflectDir_smul, add_assoc, ← add_smul, reflectFace_add,
      reflectDir_smul, ← H₁]
  set A := D.foot
  have hT : reflectFace v l (reflectFace v k A) =
      reflectFace v l (reflectFace v k U) + M (A - U) := by
    have h1 : A = U + (A - U) := by abel
    nth_rewrite 1 [h1]
    rw [reflectFace_add, reflectFace_add]
  have hA : reflectFace v l (reflectFace v l A) = A := by
    have h1 : reflectFace v l A = A + (-(2 * bary v l A / ‖grad v l‖ ^ 2)) • grad v l := by
      rw [reflectFace]
      module
    have hn : ‖grad v l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hl)
    rw [reflectFace, bary_reflectFace_self hv, h1]
    module
  have hdist : ‖reflectFace v l (reflectFace v k A) - A‖ = L := by
    rw [← dist_eq_norm]
    nth_rewrite 2 [← hA]
    rw [dist_reflectFace hv, hsize]
  set g := M (A - U) + (2 * δ) • p - (A - u) with hg
  have eT : reflectFace v l (reflectFace v k A) - A = g - L • p := by
    rw [hT, hg, ← hL]
    nth_rewrite 1 [H₂']
    module
  have g0 : ⟪g, p⟫ = 0 := by
    rw [hg, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
    nth_rewrite 1 [H₁']
    rw [M_inner, ← neg_sub U A, ← neg_sub u A, inner_neg_left, inner_neg_left, E₁]
    ring
  have hg0 : g = 0 := by
    rw [eT, ← sq_eq_sq₀ (norm_nonneg _) (by rw [← hdist]; exact norm_nonneg _),
      norm_sub_sq_real, real_inner_smul_right, g0, norm_smul, hp, mul_one, Real.norm_eq_abs,
      sq_abs] at hdist
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have hM : A - u = M (A - U) + (2 * δ) • p := (sub_eq_zero.mp hg0).symm
  have neg_coord (x c : Point) : ⟪A - x, c⟫ = -⟪x - A, c⟫ := by
    rw [← neg_sub x A, inner_neg_left]
  have d1 : ⟪M D.e - D.e, p⟫ = 0 := by
    rw [inner_sub_left]
    nth_rewrite 1 [H₁']
    rw [M_inner, real_inner_comm, E₂, real_inner_comm, sub_self]
  have d2 : ⟪M D.e - D.e, A - u⟫ = 0 := by
    rw [inner_sub_left]
    nth_rewrite 1 [hM]
    rw [inner_add_right, M_inner, real_inner_smul_right]
    nth_rewrite 1 [H₁']
    rw [M_inner, real_inner_comm (A - U), real_inner_comm q, real_inner_comm (A - u), neg_coord,
      neg_coord, E₂, E₃]
    ring
  have ve (y z : Point) : D.vol D.e y z = ⟪y, D.a⟫ * ⟪z, D.b⟫ - ⟪y, D.b⟫ * ⟪z, D.a⟫ := by
    rw [vol, ha, hb, he]
    ring
  have d3 : D.vol (M D.e - D.e) p (A - u) = 0 := by
    have h1 : D.vol (M D.e - D.e) p (A - u) = D.vol (M D.e) p (A - u) - D.vol D.e p (A - u) := by
      simp only [vol, inner_sub_left]
      ring
    have h2 : D.vol (M D.e) p (A - u) = D.vol (M D.e) (M q) (M (A - U)) := by
      rw [hM, ← H₁']
      simp only [vol, inner_add_left, real_inner_smul_left]
      ring
    rw [h1, h2, M_vol, ve, ve]
    simp only [neg_coord]
    linear_combination E₄
  have d4 := D.eq_zero_of_vol d1 d2 d3 (by
    simp only [neg_coord]
    intro h
    apply E₅
    linear_combination h)
  have f1 : reflectDir v k D.e = reflectDir v l D.e := by
    have h1 : reflectDir v l (reflectDir v k D.e) = D.e := sub_eq_zero.mp d4
    have h2 := congrArg (reflectDir v l) h1
    rwa [reflectDir_reflectDir hl] at h2
  rw [reflectDir, reflectDir, sub_right_inj] at f1
  have hnk : ‖grad v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  have hnl : ‖grad v l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hl)
  have f2 := congrArg (fun x => ⟪grad v k, x⟫) f1
  have f3 := congrArg (fun x => ⟪grad v l, x⟫) f1
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at f2 f3
  rw [div_mul_cancel₀ _ hnk] at f2
  rw [div_mul_cancel₀ _ hnl, real_inner_comm (grad v k) (grad v l)] at f3
  have f4 : ⟪grad v k, D.e⟫ = 0 := by
    have g₁ : 2 * ⟪grad v k, D.e⟫ * ‖grad v l‖ ^ 2 =
        2 * ⟪grad v l, D.e⟫ * ⟪grad v k, grad v l⟫ := by
      rw [f2, div_mul_eq_mul_div, div_mul_cancel₀ _ hnl]
    have g₂ : 2 * ⟪grad v k, D.e⟫ * ⟪grad v k, grad v l⟫ =
        2 * ⟪grad v l, D.e⟫ * ‖grad v k‖ ^ 2 := by
      rw [← f3, div_mul_eq_mul_div, div_mul_cancel₀ _ hnk]
    have h1 : 2 * ⟪grad v k, D.e⟫ *
        (‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2 - ⟪grad v k, grad v l⟫ ^ 2) = 0 := by
      linear_combination ‖grad v k‖ ^ 2 * g₁ - ⟪grad v k, grad v l⟫ * g₂
    have h2 := (mul_eq_zero.mp h1).resolve_right hgram.ne'
    linarith
  refine hedge ⟨f4, ?_⟩
  rw [f4, mul_zero, zero_div, zero_mul] at f3
  linarith

end EdgeWedge

end HearingTetrahedra.Wave.OrbitCover
