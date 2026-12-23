import HearingTetrahedra.FourFacePaths.Polygon
import HearingTetrahedra.TetraGram.Geometry
import HearingTetrahedra.FirstActive.ContactSet
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The perpendicular between two opposite edges with orthogonal mirror faces

If the two faces through the second edge are orthogonal, then a closed triangle with one corner
on the first edge and one corner on each of the two mirror faces is at least as long as twice
the common perpendicular, and only the common perpendicular attains this length.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {i j k l : Face} {A B : Point} {L : ℝ}

/-- Barycentric coordinates are affine. -/
theorem bary_combination (m : Face) (x y : Point) {a b : ℝ} (hab : a + b = 1) :
    bary v m (a • x + b • y) = a * bary v m x + b * bary v m y := by
  have h1 := bary_sub v m (a • x + b • y) x
  have h2 := bary_sub v m y x
  have h3 : a • x + b • y - x = b • (y - x) := by
    rw [eq_sub_of_add_eq hab]
    module
  rw [h3, real_inner_smul_right, ← h2] at h1
  rw [eq_sub_of_add_eq hab] at h1 ⊢
  linarith

/-- The perpendicular `A B` from the common edge of the faces `i`, `j` to the common edge of
the faces `k`, `l`, where `k` and `l` are orthogonal and the angle of the perpendicular in the
wedge between `i` and `j` is not optical. -/
structure Perpendicular (v : Face → Point) (i j k l : Face) (A B : Point) (L : ℝ) : Prop where
  /-- The tetrahedron is not degenerate. -/
  independent : AffineIndependent ℝ v
  /-- The four labels are all faces. -/
  cover : ∀ m : Face, m = i ∨ m = j ∨ m = k ∨ m = l
  /-- The first two faces are different. -/
  ne : i ≠ j
  /-- The length is positive. -/
  pos : 0 < L
  /-- The first foot lies on the face `i`. -/
  A_i : bary v i A = 0
  /-- The first foot lies on the face `j`. -/
  A_j : bary v j A = 0
  /-- The first foot is off the face `k`. -/
  A_k : 0 < bary v k A
  /-- The first foot is off the face `l`. -/
  A_l : 0 < bary v l A
  /-- The second foot is off the face `i`. -/
  B_i : 0 < bary v i B
  /-- The second foot is off the face `j`. -/
  B_j : 0 < bary v j B
  /-- The second foot lies on the face `k`. -/
  B_k : bary v k B = 0
  /-- The second foot lies on the face `l`. -/
  B_l : bary v l B = 0
  /-- The mirror faces are orthogonal. -/
  orthogonal : ⟪grad v k, grad v l⟫ = 0
  /-- The perpendicular has the direction of the sum of the two active gradients. -/
  ray : B - A = (L / 2) ^ 2 • (grad v i + grad v j)
  /-- The gradients have sum zero. -/
  balance : grad v i + grad v j + (grad v k + grad v l) = 0
  /-- The barycentric coordinates have sum one. -/
  total : ∀ x : Point, bary v i x + bary v j x + (bary v k x + bary v l x) = 1
  /-- The length of the perpendicular. -/
  length : dist A B = L / 2
  /-- The opening of the active wedge is not an integer fraction of a half turn. -/
  active : ∀ z : ℤ, Real.pi / dihedral v i j ≠ z
  /-- The angle between the perpendicular and the face `i` is not optical. -/
  regular : ∃ φ : ℝ, |φ| < Real.pi / 2 ∧
    ⟪B - A, grad v i⟫ = L / 2 * ‖grad v i‖ * Real.sin φ ∧
    Real.cos (2 * (Real.pi / dihedral v i j) * φ) ≠
      Real.cos (Real.pi * (Real.pi / dihedral v i j))

/-- Points with the same barycentric coordinates are equal. -/
theorem eq_of_bary (hv : AffineIndependent ℝ v) {x y : Point}
    (h : ∀ m, bary v m x = bary v m y) : x = y := by
  have h1 (m : Face) : ⟪grad v m, x - y⟫ = 0 := by rw [← bary_sub, h m, sub_self]
  have h2 : LinearIndependent ℝ fun n : Fin 3 => grad v n.succ := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha n
    have hpair (r : Fin 3) : ⟪grad v r.succ, v n.succ - v 0⟫ = if r = n then 1 else 0 := by
      rw [← bary_sub, bary_vertex v hv, bary_vertex v hv]
      simp [Fin.succ_inj]
    have h3 := congrArg (fun u : Point => ⟪u, v n.succ - v 0⟫) ha
    simpa [sum_inner, real_inner_smul_left, hpair, mul_ite] using h3
  have h3 := h2.span_eq_top_of_card_eq_finrank (by simp)
  have h4 : Submodule.span ℝ (range fun n : Fin 3 => grad v n.succ) ≤ (ℝ ∙ (x - y))ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h1 _)
  rw [h3] at h4
  have h5 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (h4 (Submodule.mem_top (x := x - y)))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h5)

namespace Perpendicular

variable (P : Perpendicular v i j k l A B L)

include P

/-- A closed triangle that meets the active edge and both mirror faces and is not longer than
twice the perpendicular runs along the perpendicular. -/
theorem triangle {x p q : Point} (hi : bary v i x = 0) (hj : bary v j x = 0)
    (hp : bary v k p = 0) (hq : bary v l q = 0) (hle : dist x p + dist p q + dist q x ≤ L) :
    x = A ∧ p = B ∧ q = B := by
  have hL := P.pos
  set R := L / 2 with hR
  have hRpos : 0 < R := by positivity
  have hkl := P.orthogonal
  have hlk : ⟪grad v l, grad v k⟫ = 0 := by rw [real_inner_comm, hkl]
  have hAB : A - B = R ^ 2 • (grad v k + grad v l) := by
    rw [← neg_sub, P.ray, ← smul_neg, eq_neg_of_add_eq_zero_left P.balance, neg_neg]
  have hG : ‖R • (grad v k + grad v l)‖ = 1 := by
    have h1 := P.length
    rw [dist_eq_norm, hAB, norm_smul, Real.norm_of_nonneg (sq_nonneg R)] at h1
    rw [norm_smul, Real.norm_of_nonneg hRpos.le]
    have h2 : R * (R * ‖grad v k + grad v l‖) = R * 1 := by linarith
    exact mul_left_cancel₀ hRpos.ne' h2
  have hE : ‖R • (grad v k - grad v l)‖ = 1 := by
    rw [← hG, norm_smul, norm_smul]
    congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real, hkl]
    ring
  set g := R • (grad v k + grad v l) with hg
  set e := R • (grad v k - grad v l) with he
  have b1 := bary_sub v k x p
  have b2 := bary_sub v l x p
  have b3 := bary_sub v k q p
  have b4 := bary_sub v l q p
  have b5 := bary_sub v k x q
  have b6 := bary_sub v l x q
  have i1 : ⟪x - p, g⟫ = R * (bary v k x - bary v k p + (bary v l x - bary v l p)) := by
    rw [hg, real_inner_smul_right, inner_add_right, b1, b2, real_inner_comm (x - p),
      real_inner_comm (x - p)]
  have i2 : ⟪q - p, e⟫ = R * (bary v k q - bary v k p - (bary v l q - bary v l p)) := by
    rw [he, real_inner_smul_right, inner_sub_right, b3, b4, real_inner_comm (q - p),
      real_inner_comm (q - p)]
  have i3 : ⟪x - q, g⟫ = R * (bary v k x - bary v k q + (bary v l x - bary v l q)) := by
    rw [hg, real_inner_smul_right, inner_add_right, b5, b6, real_inner_comm (x - q),
      real_inner_comm (x - q)]
  have t := P.total x
  rw [hi, hj, zero_add, zero_add] at t
  have n1 := real_inner_le_norm (x - p) g
  have n2 := real_inner_le_norm (q - p) e
  have n3 := real_inner_le_norm (x - q) g
  rw [dist_eq_norm, dist_comm p q, dist_eq_norm, dist_comm q x, dist_eq_norm] at hle
  have hsum : ⟪x - p, g⟫ + ⟪q - p, e⟫ + ⟪x - q, g⟫ = L := by
    rw [i1, i2, i3, hp, hq]
    have h1 : bary v l x = 1 - bary v k x := by linarith
    rw [h1]
    ring
  rw [hG, mul_one] at n1 n3
  rw [hE, mul_one] at n2
  have m1 : ⟪x - p, g⟫ = ‖x - p‖ * ‖g‖ := by
    rw [hG, mul_one]
    linarith
  have m2 : ⟪q - p, e⟫ = ‖q - p‖ * ‖e‖ := by
    rw [hE, mul_one]
    linarith
  have m3 : ⟪x - q, g⟫ = ‖x - q‖ * ‖g‖ := by
    rw [hG, mul_one]
    linarith
  rw [inner_eq_norm_mul_iff_real, hG, one_smul] at m1 m3
  rw [inner_eq_norm_mul_iff_real, hE, one_smul] at m2
  set a := ‖x - p‖
  set b := ‖q - p‖
  set c := ‖x - q‖
  have hgrad (m : Face) : 0 < ‖grad v m‖ ^ 2 := by
    have h1 : grad v m ≠ 0 := by
      intro h
      have h3 := bary_vertex v P.independent m m
      obtain ⟨n, hn⟩ : ∃ n : Face, n ≠ m := exists_ne m
      have h4 := bary_vertex v P.independent m n
      have h5 := bary_sub v m (v m) (v n)
      rw [h, inner_zero_left, h3, h4, if_pos rfl, if_neg hn.symm] at h5
      norm_num at h5
    have := norm_pos_iff.mpr h1
    positivity
  have gk : ⟪grad v k, g⟫ = R * ‖grad v k‖ ^ 2 := by
    rw [hg, real_inner_smul_right, inner_add_right, hkl, real_inner_self_eq_norm_sq, add_zero]
  have gl : ⟪grad v l, g⟫ = R * ‖grad v l‖ ^ 2 := by
    rw [hg, real_inner_smul_right, inner_add_right, hlk, real_inner_self_eq_norm_sq, zero_add]
  have ek : ⟪grad v k, e⟫ = R * ‖grad v k‖ ^ 2 := by
    rw [he, real_inner_smul_right, inner_sub_right, hkl, real_inner_self_eq_norm_sq, sub_zero]
  have el : ⟪grad v l, e⟫ = -(R * ‖grad v l‖ ^ 2) := by
    rw [he, real_inner_smul_right, inner_sub_right, hlk, real_inner_self_eq_norm_sq]
    ring
  have hcomb : a • g - c • g = b • e := by
    rw [← m1, ← m2, ← m3]
    abel
  have r1 := congrArg (fun z => ⟪grad v k, z⟫) hcomb
  have r2 := congrArg (fun z => ⟪grad v l, z⟫) hcomb
  simp only [inner_sub_right, real_inner_smul_right, gk, gl, ek, el] at r1 r2
  have r3 : a - c = b := by
    apply mul_right_cancel₀ (mul_pos hRpos (hgrad k)).ne'
    linarith
  have r4 : a - c = -b := by
    apply mul_right_cancel₀ (mul_pos hRpos (hgrad l)).ne'
    linarith
  have hb : b = 0 := by linarith
  have hac : c = a := by linarith
  have hpq : q = p := by
    rw [hb, zero_smul] at m2
    exact sub_eq_zero.mp m2
  have k1 : bary v k x = a * (R * ‖grad v k‖ ^ 2) := by
    rw [hp, sub_zero, m1, real_inner_smul_right, gk] at b1
    exact b1
  have k2 : bary v l x = a * (R * ‖grad v l‖ ^ 2) := by
    rw [hq, sub_zero, m3, hac, real_inner_smul_right, gl] at b6
    exact b6
  have hABg : A - B = R • g := by
    rw [hAB, hg, smul_smul, sq]
  have k3 : bary v k A = R * (R * ‖grad v k‖ ^ 2) := by
    have h1 := bary_sub v k A B
    rwa [P.B_k, sub_zero, hABg, real_inner_smul_right, gk] at h1
  have k4 : bary v l A = R * (R * ‖grad v l‖ ^ 2) := by
    have h1 := bary_sub v l A B
    rwa [P.B_l, sub_zero, hABg, real_inner_smul_right, gl] at h1
  have tA := P.total A
  rw [P.A_i, P.A_j, zero_add, zero_add, k3, k4] at tA
  rw [k1, k2] at t
  have haR : a = R := by
    have h1 : 0 < R * ‖grad v k‖ ^ 2 + R * ‖grad v l‖ ^ 2 := by
      have := mul_pos hRpos (hgrad k)
      have := mul_pos hRpos (hgrad l)
      linarith
    apply mul_right_cancel₀ h1.ne'
    linarith
  have hx : x = A := by
    apply eq_of_bary P.independent
    intro m
    rcases P.cover m with rfl | rfl | rfl | rfl
    · rw [hi, P.A_i]
    · rw [hj, P.A_j]
    · rw [k1, k3, haR]
    · rw [k2, k4, haR]
  have hpB : p = B := by
    rw [hx, haR, ← hABg] at m1
    exact sub_right_injective m1
  exact ⟨hx, hpB, hpq.trans hpB⟩

end Perpendicular

end HearingTetrahedra.Wave.OrbitCover
