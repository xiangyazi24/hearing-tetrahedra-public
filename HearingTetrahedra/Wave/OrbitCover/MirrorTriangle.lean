import HearingTetrahedra.FirstActive.Length
import HearingTetrahedra.Wave.OrbitCover.Perpendicular

/-!
# The least triangle with one corner on an active edge

Reflections in the two mirror faces unfold a closed triangle with one corner on the active edge
into a path between two images of this corner. The least triangle unfolds into a straight chord,
and it is the only triangle of its length.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- The gradients of a nondegenerate tetrahedron are not zero. -/
theorem grad_ne_zero (hv : AffineIndependent ℝ v) (m : Face) : grad v m ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : Face, n ≠ m := exists_ne m
  have h1 := bary_sub v m (v m) (v n)
  rw [h, inner_zero_left, bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hn.symm] at h1
  norm_num at h1

/-- The reflection in the plane of a face. -/
def reflectFace (v : Face → Point) (m : Face) (x : Point) : Point :=
  x - (2 * bary v m x / ‖grad v m‖ ^ 2) • grad v m

/-- The reflection fixes the plane of the face. -/
theorem reflectFace_of_mem {m : Face} {x : Point} (h : bary v m x = 0) :
    reflectFace v m x = x := by
  rw [reflectFace, h, mul_zero, zero_div, zero_smul, sub_zero]

/-- The reflection preserves distances. -/
theorem dist_reflectFace (hv : AffineIndependent ℝ v) (m : Face) (x y : Point) :
    dist (reflectFace v m x) (reflectFace v m y) = dist x y := by
  have hg : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero hv m))
  have h1 : reflectFace v m x - reflectFace v m y =
      x - y - (2 * ⟪grad v m, x - y⟫ / ‖grad v m‖ ^ 2) • grad v m := by
    rw [reflectFace, reflectFace, ← bary_sub, mul_sub, sub_div, sub_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm, h1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm (grad v m)]
  field_simp
  ring

/-- Barycentric coordinates of a reflected point. -/
theorem bary_reflectFace (m n : Face) (x : Point) :
    bary v n (reflectFace v m x) =
      bary v n x - 2 * bary v m x / ‖grad v m‖ ^ 2 * ⟪grad v n, grad v m⟫ := by
  have h1 := bary_sub v n (reflectFace v m x) x
  rw [reflectFace, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right] at h1
  rw [reflectFace]
  linarith

/-- The own barycentric coordinate changes its sign. -/
theorem bary_reflectFace_self (hv : AffineIndependent ℝ v) (m : Face) (x : Point) :
    bary v m (reflectFace v m x) = -bary v m x := by
  have hg : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero hv m))
  rw [bary_reflectFace, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hg]
  ring

/-- The unfolded chord from the image in the first mirror face to the image in the second. -/
def unfoldedChord (v : Face → Point) (k l : Face) (A : Point) : Point :=
  reflectFace v l A - reflectFace v k A

/-- The least closed triangle `A P Q`: the corner `A` lies on the common edge of the faces `i`
and `j`, the corners `P` and `Q` lie on the mirror faces `k` and `l`, and `A B` is the common
perpendicular of the two edges. -/
structure MirrorTriangle (v : Face → Point) (i j k l : Face) (A B P Q : Point) (κ L : ℝ) :
    Prop where
  /-- The tetrahedron is not degenerate. -/
  independent : AffineIndependent ℝ v
  /-- The four labels are all faces. -/
  cover : ∀ m : Face, m = i ∨ m = j ∨ m = k ∨ m = l
  /-- The active faces are different. -/
  ne_ij : i ≠ j
  /-- An active face and a mirror face are different. -/
  ne_ik : i ≠ k
  /-- An active face and a mirror face are different. -/
  ne_il : i ≠ l
  /-- An active face and a mirror face are different. -/
  ne_jk : j ≠ k
  /-- An active face and a mirror face are different. -/
  ne_jl : j ≠ l
  /-- The mirror faces are different. -/
  ne_kl : k ≠ l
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
  /-- The scale of the perpendicular is positive. -/
  scale : 0 < κ
  /-- The perpendicular has the direction of the sum of the two active gradients. -/
  ray : B - A = κ • (grad v i + grad v j)
  /-- The gradients have sum zero. -/
  balance : grad v i + grad v j + (grad v k + grad v l) = 0
  /-- The barycentric coordinates have sum one. -/
  total : ∀ x : Point, bary v i x + bary v j x + (bary v k x + bary v l x) = 1
  /-- The mirror faces are not orthogonal. -/
  oblique : ⟪grad v k, grad v l⟫ ≠ 0
  /-- The length is the length of the unfolded chord. -/
  size : dist (reflectFace v k A) (reflectFace v l A) = L
  /-- The second corner lies in the solid. -/
  P_in : Inside v P
  /-- The third corner lies in the solid. -/
  Q_in : Inside v Q
  /-- The second corner lies on the first mirror face. -/
  P_k : bary v k P = 0
  /-- The third corner lies on the second mirror face. -/
  Q_l : bary v l Q = 0
  /-- The perimeter of the triangle. -/
  perimeter : dist A P + dist P Q + dist Q A = L
  /-- The triangle has the least perimeter. -/
  least : ∀ q : Triple, FeasibleTriangle v q → L ≤ trianglePerimeter q
  /-- The opening of the active wedge is not an integer fraction of a half turn. -/
  active : ∀ z : ℤ, Real.pi / dihedral v i j ≠ z

namespace MirrorTriangle

/-- Exchange of the two mirror faces. -/
theorem swapMirror (D : MirrorTriangle v i j k l A B P Q κ L) :
    MirrorTriangle v i j l k A B Q P κ L where
  independent := D.independent
  cover m := by rcases D.cover m with h | h | h | h <;> simp [h]
  ne_ij := D.ne_ij
  ne_ik := D.ne_il
  ne_il := D.ne_ik
  ne_jk := D.ne_jl
  ne_jl := D.ne_jk
  ne_kl := D.ne_kl.symm
  pos := D.pos
  A_i := D.A_i
  A_j := D.A_j
  A_k := D.A_l
  A_l := D.A_k
  B_i := D.B_i
  B_j := D.B_j
  B_k := D.B_l
  B_l := D.B_k
  scale := D.scale
  ray := D.ray
  balance := by rw [add_comm (grad v l), D.balance]
  total x := by rw [add_comm (bary v l x), D.total]
  oblique := by rw [real_inner_comm]; exact D.oblique
  size := by rw [dist_comm, D.size]
  P_in := D.Q_in
  Q_in := D.P_in
  P_k := D.Q_l
  Q_l := D.P_k
  perimeter := by linarith [D.perimeter, dist_comm A P, dist_comm P Q, dist_comm Q A]
  least := D.least
  active := D.active

/-- Exchange of the two active faces. -/
theorem swapActive (D : MirrorTriangle v i j k l A B P Q κ L) :
    MirrorTriangle v j i k l A B P Q κ L where
  independent := D.independent
  cover m := by rcases D.cover m with h | h | h | h <;> simp [h]
  ne_ij := D.ne_ij.symm
  ne_ik := D.ne_jk
  ne_il := D.ne_jl
  ne_jk := D.ne_ik
  ne_jl := D.ne_il
  ne_kl := D.ne_kl
  pos := D.pos
  A_i := D.A_j
  A_j := D.A_i
  A_k := D.A_k
  A_l := D.A_l
  B_i := D.B_j
  B_j := D.B_i
  B_k := D.B_k
  B_l := D.B_l
  scale := D.scale
  ray := by rw [add_comm (grad v j), D.ray]
  balance := by rw [add_comm (grad v j), D.balance]
  total x := by rw [add_comm (bary v j x), D.total]
  oblique := D.oblique
  size := D.size
  P_in := D.P_in
  Q_in := D.Q_in
  P_k := D.P_k
  Q_l := D.Q_l
  perimeter := D.perimeter
  least := D.least
  active := by rw [dihedral_comm]; exact D.active

variable (D : MirrorTriangle v i j k l A B P Q κ L)

include D

/-- The perpendicular in terms of the mirror gradients. -/
theorem ray_mirror : A - B = κ • (grad v k + grad v l) := by
  rw [← neg_sub, D.ray, ← smul_neg, eq_neg_of_add_eq_zero_left D.balance, neg_neg]

/-- The coordinate of the first foot with respect to the first mirror face. -/
theorem A_k_eq : bary v k A = κ * (‖grad v k‖ ^ 2 + ⟪grad v k, grad v l⟫) := by
  have h1 := bary_sub v k A B
  rwa [D.B_k, sub_zero, D.ray_mirror, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq] at h1

/-- The coordinate of the first foot with respect to the second mirror face. -/
theorem A_l_eq : bary v l A = κ * (‖grad v l‖ ^ 2 + ⟪grad v k, grad v l⟫) := by
  have h1 := bary_sub v l A B
  rwa [D.B_l, sub_zero, D.ray_mirror, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm (grad v k), add_comm] at h1

/-- The mirror gradients are not parallel. -/
theorem gram_pos : 0 < ‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2 - ⟪grad v k, grad v l⟫ ^ 2 := by
  have h1 := InnerProductGeometry.sin_angle_mul_norm_mul_norm (grad v k) (grad v l)
  have h2 := dihedral_mem_Ioo v D.independent k l D.ne_kl
  have h3 : InnerProductGeometry.angle (grad v k) (grad v l) = Real.pi - dihedral v k l := by
    rw [dihedral, sub_sub_cancel]
    unfold grad
    exact InnerProductGeometry.angle_smul_smul
      (inv_ne_zero (signedContent_ne_zero v D.independent)) _ _
  rw [h3, Real.sin_pi_sub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h4 : 0 < Real.sin (dihedral v k l) * (‖grad v k‖ * ‖grad v l‖) := by
    have := Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2
    have := norm_pos_iff.mpr (grad_ne_zero D.independent k)
    have := norm_pos_iff.mpr (grad_ne_zero D.independent l)
    positivity
  rw [h1] at h4
  have h5 := Real.sqrt_pos.mp h4
  linarith

/-- The unfolded chord of a point on the active edge is not shorter than that of the foot, and
only the foot attains the length. -/
theorem chord_le {x : Point} (hi : bary v i x = 0) (hj : bary v j x = 0)
    (hle : dist (reflectFace v k x) (reflectFace v l x) ≤ L) : x = A := by
  have hg : ‖grad v k‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero D.independent k))
  have hh : ‖grad v l‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero D.independent l))
  have chord (y : Point) : dist (reflectFace v k y) (reflectFace v l y) ^ 2 =
      4 * (bary v k y ^ 2 / ‖grad v k‖ ^ 2 + bary v l y ^ 2 / ‖grad v l‖ ^ 2 -
        2 * bary v k y * bary v l y * ⟪grad v k, grad v l⟫ /
          (‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2)) := by
    have h1 : reflectFace v k y - reflectFace v l y =
        (2 * bary v l y / ‖grad v l‖ ^ 2) • grad v l -
          (2 * bary v k y / ‖grad v k‖ ^ 2) • grad v k := by
      rw [reflectFace, reflectFace]
      abel
    rw [dist_eq_norm, h1, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_comm (grad v k)]
    field_simp
    ring
  have tx := D.total x
  have tA := D.total A
  rw [hi, hj, zero_add, zero_add] at tx
  rw [D.A_i, D.A_j, zero_add, zero_add] at tA
  have e1 : dist (reflectFace v k x) (reflectFace v l x) ^ 2 ≤
      dist (reflectFace v k A) (reflectFace v l A) ^ 2 := by
    rw [D.size]
    exact pow_le_pow_left₀ dist_nonneg hle 2
  rw [chord, chord] at e1
  have hgram := D.gram_pos
  have ak := D.A_k_eq
  have al := D.A_l_eq
  set g := ‖grad v k‖ ^ 2
  set h := ‖grad v l‖ ^ 2
  set s := ⟪grad v k, grad v l⟫
  have hgp : 0 < g := lt_of_le_of_ne (sq_nonneg _) hg.symm
  have hhp : 0 < h := lt_of_le_of_ne (sq_nonneg _) hh.symm
  set d := bary v k x - bary v k A with hd
  have xk : bary v k x = bary v k A + d := by rw [hd]; ring
  have xl : bary v l x = bary v l A - d := by rw [hd]; linarith
  have e2 : d ^ 2 * (g + h + 2 * s) ≤ 0 := by
    rw [xk, xl, ak, al, ← sub_nonneg] at e1
    have e3 : 4 * ((κ * (g + s)) ^ 2 / g + (κ * (h + s)) ^ 2 / h -
          2 * (κ * (g + s)) * (κ * (h + s)) * s / (g * h)) -
        4 * ((κ * (g + s) + d) ^ 2 / g + (κ * (h + s) - d) ^ 2 / h -
          2 * (κ * (g + s) + d) * (κ * (h + s) - d) * s / (g * h)) =
        -(4 * (d ^ 2 * (g + h + 2 * s)) / (g * h)) := by
      field_simp
      ring
    rw [e3, neg_nonneg, div_nonpos_iff] at e1
    have hgh : 0 < g * h := mul_pos hgp hhp
    rcases e1 with e1 | e1
    · exact absurd e1.2 (not_le.mpr hgh)
    · linarith [e1.1]
  have e4 : 0 < g + h + 2 * s := by
    have h1 : 0 < κ * (g + h + 2 * s) := by
      have h2 : κ * (g + h + 2 * s) = 1 := by
        rw [ak, al] at tA
        linarith
      rw [h2]
      exact one_pos
    exact pos_of_mul_pos_right h1 D.scale.le
  have hd0 : d = 0 := by
    have h1 : d ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left e2 e4
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg d))
  apply eq_of_bary D.independent
  intro m
  rcases D.cover m with rfl | rfl | rfl | rfl
  · rw [hi, D.A_i]
  · rw [hj, D.A_j]
  · rw [xk, hd0, add_zero]
  · rw [xl, hd0, sub_zero]

/-- The contacts of a triangle at the first foot lie on the unfolded chord. -/
theorem on_chord {p q : Point} (hp : bary v k p = 0) (hq : bary v l q = 0)
    (hle : dist A p + dist p q + dist q A ≤ L) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ p = reflectFace v k A + s • unfoldedChord v k l A ∧
      q = reflectFace v k A + t • unfoldedChord v k l A := by
  have h1 := dist_reflectFace D.independent k A p
  have h2 := dist_reflectFace D.independent l q A
  rw [reflectFace_of_mem hp] at h1
  rw [reflectFace_of_mem hq] at h2
  have h3 := dist_triangle (reflectFace v k A) p q
  have h4 := dist_triangle (reflectFace v k A) q (reflectFace v l A)
  have h5 := D.size
  have h6 : dist (reflectFace v k A) q + dist q (reflectFace v l A) =
      dist (reflectFace v k A) (reflectFace v l A) := by linarith
  have h7 : dist (reflectFace v k A) p + dist p q = dist (reflectFace v k A) q := by linarith
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := dist_add_dist_eq_iff.mp h6
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := dist_add_dist_eq_iff.mp h7
  rw [AffineMap.lineMap_apply_module'] at ht hr
  refine ⟨r * t, t, mul_nonneg hr0 ht0, mul_le_of_le_one_left ht0 hr1, ht1, ?_, ?_⟩
  · rw [← hr, ← ht, unfoldedChord, add_sub_cancel_right, smul_smul, add_comm]
  · rw [← ht, unfoldedChord, add_comm]

/-- A closed triangle that meets the active edge and both mirror faces and is not longer than
the least triangle is the least triangle. -/
theorem triangle {x p q : Point} (hi : bary v i x = 0) (hj : bary v j x = 0)
    (hp : bary v k p = 0) (hq : bary v l q = 0) (hle : dist x p + dist p q + dist q x ≤ L) :
    x = A ∧ p = P ∧ q = Q := by
  have hx : x = A := by
    apply D.chord_le hi hj
    have h1 := dist_reflectFace D.independent k x p
    have h2 := dist_reflectFace D.independent l q x
    rw [reflectFace_of_mem hp] at h1
    rw [reflectFace_of_mem hq] at h2
    linarith [dist_triangle (reflectFace v k x) p (reflectFace v l x),
      dist_triangle p q (reflectFace v l x)]
  subst hx
  obtain ⟨s, t, -, -, -, h1, h2⟩ := D.on_chord hp hq hle
  obtain ⟨s', t', -, -, -, h1', h2'⟩ := D.on_chord D.P_k D.Q_l D.perimeter.le
  have line (m : Face) (r : ℝ) : bary v m (reflectFace v k x + r • unfoldedChord v k l x) =
      bary v m (reflectFace v k x) + r * ⟪grad v m, unfoldedChord v k l x⟫ := by
    have h3 := bary_sub v m (reflectFace v k x + r • unfoldedChord v k l x) (reflectFace v k x)
    rw [add_sub_cancel_left, real_inner_smul_right] at h3
    linarith
  refine ⟨rfl, ?_, ?_⟩
  · have e1 := line k s
    have e2 := line k s'
    rw [← h1, hp, bary_reflectFace_self D.independent] at e1
    rw [← h1', D.P_k, bary_reflectFace_self D.independent] at e2
    have hne : ⟪grad v k, unfoldedChord v k l x⟫ ≠ 0 := by
      intro h0
      rw [h0] at e1
      linarith [D.A_k]
    have h3 : s = s' := mul_right_cancel₀ hne (by linarith)
    rw [h1, h1', h3]
  · have e1 := line l t
    have e2 := line l t'
    have e3 := line l 1
    rw [← h2, hq] at e1
    rw [← h2', D.Q_l] at e2
    rw [one_smul, unfoldedChord, add_sub_cancel, bary_reflectFace_self D.independent] at e3
    have hne : ⟪grad v l, unfoldedChord v k l x⟫ ≠ 0 := by
      intro h0
      change ⟪grad v l, reflectFace v l x - reflectFace v k x⟫ = 0 at h0
      rw [h0] at e3
      change 0 = _ + t * ⟪grad v l, reflectFace v l x - reflectFace v k x⟫ at e1
      rw [h0] at e1
      linarith [D.A_l]
    have h3 : t = t' := mul_right_cancel₀ hne (by linarith)
    rw [h2, h2', h3]

end MirrorTriangle

end HearingTetrahedra.Wave.OrbitCover
