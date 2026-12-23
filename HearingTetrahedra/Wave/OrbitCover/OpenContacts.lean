import HearingTetrahedra.Wave.OrbitCover.MirrorTriangle
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The mirror contacts of the least triangle lie in open faces

The two sides of the least triangle at the active edge have the direction of the common
perpendicular as their bisector. If a mirror contact were on an active face, then the edge of
these two faces would have an obtuse opening, and moving the first corner inside the other
active face would give a shorter admissible triangle.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- The cosine of a dihedral angle in terms of the gradients. -/
theorem cos_dihedral (hv : AffineIndependent ℝ v) (m n : Face) :
    ⟪grad v m, grad v n⟫ = -(‖grad v m‖ * ‖grad v n‖ * Real.cos (dihedral v m n)) := by
  have h1 : InnerProductGeometry.angle (grad v m) (grad v n) = Real.pi - dihedral v m n := by
    rw [dihedral, sub_sub_cancel]
    unfold grad
    exact InnerProductGeometry.angle_smul_smul (inv_ne_zero (signedContent_ne_zero v hv)) _ _
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, h1, Real.cos_pi_sub]
  ring

/-- Two different gradients are not parallel. -/
theorem gram_pos_pair (hv : AffineIndependent ℝ v) {m n : Face} (hmn : m ≠ n) :
    0 < ‖grad v m‖ ^ 2 * ‖grad v n‖ ^ 2 - ⟪grad v m, grad v n⟫ ^ 2 := by
  have h1 := dihedral_mem_Ioo v hv m n hmn
  have h2 := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
  have h3 := norm_pos_iff.mpr (grad_ne_zero hv m)
  have h4 := norm_pos_iff.mpr (grad_ne_zero hv n)
  have h5 := Real.sin_sq_add_cos_sq (dihedral v m n)
  have h6 : 0 < (‖grad v m‖ * ‖grad v n‖ * Real.sin (dihedral v m n)) ^ 2 := by positivity
  rw [cos_dihedral hv]
  linear_combination h6 + (‖grad v m‖ * ‖grad v n‖) ^ 2 * h5

/-- An edge whose gradients have a positive product is active. -/
theorem activeEdge_of_pos (hv : AffineIndependent ℝ v) {m n : Face} (hmn : m ≠ n)
    (h : 0 < ⟪grad v m, grad v n⟫) : ActiveEdge v m n := by
  refine ⟨hmn, ?_⟩
  rintro ⟨r, hr, he⟩
  have h1 := dihedral_mem_Ioo v hv m n hmn
  have h2 : 2 ≤ r := by
    by_contra h2
    have h3 : r = 1 := by omega
    rw [h3, Nat.cast_one, div_one] at he
    exact absurd h1.2 (by rw [he]; exact lt_irrefl _)
  have h3 : dihedral v m n ≤ Real.pi / 2 := by
    rw [he]
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast h2)
  have h4 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h1.1, Real.pi_pos]) h3
  rw [cos_dihedral hv] at h
  have h5 : 0 ≤ ‖grad v m‖ * ‖grad v n‖ * Real.cos (dihedral v m n) := by positivity
  linarith

/-- The norm lies below its quadratic majorant. -/
theorem norm_sub_smul_le {x w : Point} (hx : x ≠ 0) (ε : ℝ) :
    ‖x - ε • w‖ ≤ ‖x‖ - ε * (‖x‖⁻¹ * ⟪x, w⟫) + ε ^ 2 * (‖w‖ ^ 2 * ‖x‖⁻¹ / 2) := by
  have hn := norm_pos_iff.mpr hx
  have h1 : ‖x - ε • w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (ε * ⟪x, w⟫) + ε ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : ‖x‖ - ε * (‖x‖⁻¹ * ⟪x, w⟫) + ε ^ 2 * (‖w‖ ^ 2 * ‖x‖⁻¹ / 2) =
      (‖x - ε • w‖ ^ 2 + ‖x‖ ^ 2) / (2 * ‖x‖) := by
    rw [h1]
    field_simp
    ring
  rw [h2, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x - ε • w‖ - ‖x‖)]

/-- The unfolded chord in terms of the mirror gradients. -/
theorem unfoldedChord_eq (v : Face → Point) (k l : Face) (A : Point) :
    unfoldedChord v k l A =
    (2 * bary v k A / ‖grad v k‖ ^ 2) • grad v k -
      (2 * bary v l A / ‖grad v l‖ ^ 2) • grad v l := by
  rw [unfoldedChord, reflectFace, reflectFace]
  abel

namespace MirrorTriangle

variable (D : MirrorTriangle v i j k l A B P Q κ L)

include D

/-- The positions of the two mirror contacts on the unfolded chord. -/
theorem contacts : ∃ s t : ℝ, 0 < s ∧ s ≤ t ∧ t < 1 ∧
    P = reflectFace v k A + s • unfoldedChord v k l A ∧
    Q = reflectFace v k A + t • unfoldedChord v k l A ∧
    dist A P = s * L ∧ dist A Q = (1 - t) * L ∧
    s * ⟪grad v k, unfoldedChord v k l A⟫ = bary v k A ∧
    (1 - t) * ⟪grad v l, unfoldedChord v k l A⟫ = -bary v l A := by
  obtain ⟨s, t, hs, hst, ht, h1, h2⟩ := D.on_chord D.P_k D.Q_l D.perimeter.le
  have hC : ‖unfoldedChord v k l A‖ = L := by
    rw [unfoldedChord, ← dist_eq_norm, dist_comm, D.size]
  have e1 : s * ⟪grad v k, unfoldedChord v k l A⟫ = bary v k A := by
    have h3 := bary_sub v k P (reflectFace v k A)
    rw [D.P_k, bary_reflectFace_self D.independent, h1, add_sub_cancel_left,
      real_inner_smul_right] at h3
    linarith
  have hQ : reflectFace v l A - Q = (1 - t) • unfoldedChord v k l A := by
    rw [h2, unfoldedChord]
    module
  have e2 : (1 - t) * ⟪grad v l, unfoldedChord v k l A⟫ = -bary v l A := by
    have h3 := bary_sub v l (reflectFace v l A) Q
    rwa [D.Q_l, bary_reflectFace_self D.independent, hQ, sub_zero, real_inner_smul_right,
      eq_comm] at h3
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs fun h => ?_
    rw [← h, zero_mul] at e1
    exact D.A_k.ne e1
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht fun h => ?_
    rw [h, sub_self, zero_mul] at e2
    linarith [D.A_l]
  refine ⟨s, t, hs0, hst, ht1, h1, h2, ?_, ?_, e1, e2⟩
  · have h3 := dist_reflectFace D.independent k A P
    rw [reflectFace_of_mem D.P_k] at h3
    rw [← h3, dist_comm, dist_eq_norm, h1, add_sub_cancel_left, norm_smul, hC,
      Real.norm_of_nonneg hs]
  · have h3 := dist_reflectFace D.independent l A Q
    rw [reflectFace_of_mem D.Q_l] at h3
    rw [← h3, dist_eq_norm, hQ, norm_smul, hC, Real.norm_of_nonneg (by linarith)]

/-- The reflection of a direction in a face. -/
theorem side_directions : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ dist A P = p ∧ dist A Q = q ∧
    p⁻¹ • (P - A) = L⁻¹ • (unfoldedChord v k l A -
      (2 * ⟪grad v k, unfoldedChord v k l A⟫ / ‖grad v k‖ ^ 2) • grad v k) ∧
    q⁻¹ • (A - Q) = L⁻¹ • (unfoldedChord v k l A -
      (2 * ⟪grad v l, unfoldedChord v k l A⟫ / ‖grad v l‖ ^ 2) • grad v l) := by
  obtain ⟨s, t, hs, -, ht, h1, h2, d1, d2, e1, e2⟩ := D.contacts
  have hL := D.pos
  have ht' : 0 < 1 - t := by linarith
  refine ⟨s * L, (1 - t) * L, by positivity, by positivity, d1, d2, ?_, ?_⟩
  · have h3 : P - A = s • (unfoldedChord v k l A -
        (2 * ⟪grad v k, unfoldedChord v k l A⟫ / ‖grad v k‖ ^ 2) • grad v k) := by
      rw [h1, reflectFace, ← e1]
      module
    rw [h3, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]
  · have h3 : A - Q = (1 - t) • (unfoldedChord v k l A -
        (2 * ⟪grad v l, unfoldedChord v k l A⟫ / ‖grad v l‖ ^ 2) • grad v l) := by
      have h4 : bary v l A = -((1 - t) * ⟪grad v l, unfoldedChord v k l A⟫) := by linarith
      have h5 : reflectFace v k A = reflectFace v l A - unfoldedChord v k l A := by
        rw [unfoldedChord]
        abel
      rw [h2, h5, reflectFace, h4]
      module
    rw [h3, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht'.ne', one_mul]

/-- The bisector of the two sides at the first corner has the direction of the perpendicular. -/
theorem bisector : ∃ p q μ : ℝ, 0 < p ∧ 0 < q ∧ 0 < μ ∧ dist A P = p ∧ dist A Q = q ∧
    p⁻¹ • (P - A) + q⁻¹ • (Q - A) = μ • (grad v i + grad v j) := by
  obtain ⟨p, q, hp, hq, d1, d2, h1, h2⟩ := D.side_directions
  have hL := D.pos
  have hg := D.gram_pos
  have hκ := D.scale
  have hgn := norm_ne_zero_iff.mpr (grad_ne_zero D.independent k)
  have hhn := norm_ne_zero_iff.mpr (grad_ne_zero D.independent l)
  have hgp : 0 < ‖grad v k‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (grad_ne_zero D.independent k)) 2
  have hhp : 0 < ‖grad v l‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (grad_ne_zero D.independent l)) 2
  refine ⟨p, q, 4 * κ * (‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2 - ⟪grad v k, grad v l⟫ ^ 2) /
    (L * (‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2)), hp, hq, by positivity, d1, d2, ?_⟩
  have h3 : q⁻¹ • (Q - A) = -(q⁻¹ • (A - Q)) := by rw [← smul_neg, neg_sub]
  have c1 : ⟪grad v k, unfoldedChord v k l A⟫ =
      2 * bary v k A - 2 * bary v l A / ‖grad v l‖ ^ 2 * ⟪grad v k, grad v l⟫ := by
    rw [unfoldedChord_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgp.ne']
  have c2 : ⟪grad v l, unfoldedChord v k l A⟫ =
      2 * bary v k A / ‖grad v k‖ ^ 2 * ⟪grad v k, grad v l⟫ - 2 * bary v l A := by
    rw [unfoldedChord_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hhp.ne', real_inner_comm (grad v k)]
  rw [h3, h1, h2, eq_neg_of_add_eq_zero_left D.balance, c1, c2, D.A_k_eq, D.A_l_eq]
  match_scalars <;> field_simp <;> ring

/-- The second corner is off the second mirror face. -/
theorem P_off_l : 0 < bary v l P := by
  refine lt_of_le_of_ne (D.P_in l) fun h0 => ?_
  have hQ : P = Q := by
    refine (D.triangle D.A_i D.A_j D.P_k h0.symm ?_).2.2
    rw [dist_self]
    linarith [D.perimeter, dist_triangle P Q A, dist_comm P A]
  obtain ⟨s, t, hs, -, ht, h1, -, d1, d2, e1, e2⟩ := D.contacts
  have hs2 : s = 1 / 2 ∧ 1 - t = 1 / 2 := by
    have h3 := D.perimeter
    rw [← hQ, dist_self] at h3
    rw [← hQ, d1] at d2
    have h4 : s = 1 - t := mul_right_cancel₀ D.pos.ne' d2
    have h5 : s * L = 1 / 2 * L := by linarith [dist_comm A P]
    have h6 := mul_right_cancel₀ D.pos.ne' h5
    exact ⟨h6, by linarith⟩
  have hgp : ‖grad v k‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero D.independent k))
  have hhp : ‖grad v l‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero D.independent l))
  rw [hs2.1, unfoldedChord_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgp] at e1
  have h3 : bary v l A / ‖grad v l‖ ^ 2 * ⟪grad v k, grad v l⟫ = 0 := by
    linear_combination -e1
  exact mul_ne_zero (div_ne_zero D.A_l.ne' hhp) D.oblique h3

/-- The second corner is off the first active face. -/
theorem P_off_i : 0 < bary v i P := by
  refine lt_of_le_of_ne (D.P_in i) fun h0 => ?_
  have hv := D.independent
  obtain ⟨s, t, hs, hst, ht, h1, h2, -, -, -, -⟩ := D.contacts
  have hgp : 0 < ‖grad v k‖ ^ 2 := pow_pos (norm_pos_iff.mpr (grad_ne_zero hv k)) 2
  have hhp : 0 < ‖grad v l‖ ^ 2 := pow_pos (norm_pos_iff.mpr (grad_ne_zero hv l)) 2
  have line (r : ℝ) : bary v i (reflectFace v k A + r • unfoldedChord v k l A) =
      bary v i (reflectFace v k A) + r * ⟪grad v i, unfoldedChord v k l A⟫ := by
    have h3 := bary_sub v i (reflectFace v k A + r • unfoldedChord v k l A) (reflectFace v k A)
    rw [add_sub_cancel_left, real_inner_smul_right] at h3
    linarith
  have l1 := line s
  have l2 := line t
  have l3 := line 1
  rw [← h1, ← h0] at l1
  rw [← h2] at l2
  have b1 := bary_reflectFace (v := v) k i A
  have b2 := bary_reflectFace (v := v) l i A
  rw [D.A_i] at b1 b2
  rw [one_smul, unfoldedChord, add_sub_cancel, ← unfoldedChord] at l3
  set x := ⟪grad v i, unfoldedChord v k l A⟫
  have hlt : s < t := by
    refine lt_of_le_of_ne hst fun h => ?_
    rw [← h, ← h1] at h2
    have h3 := D.P_off_l
    rw [← h2, D.Q_l] at h3
    exact lt_irrefl _ h3
  have hx0 : 0 ≤ x := by
    have h3 := D.Q_in i
    have h4 : 0 ≤ (t - s) * x := by linarith
    exact nonneg_of_mul_nonneg_right h4 (sub_pos.mpr hlt)
  have ck : 0 < 2 * bary v k A / ‖grad v k‖ ^ 2 := by
    have := D.A_k
    positivity
  have cl : 0 < 2 * bary v l A / ‖grad v l‖ ^ 2 := by
    have := D.A_l
    positivity
  have hx : 0 < x := by
    refine lt_of_le_of_ne hx0 fun h => ?_
    rw [← h, mul_zero, add_zero] at l1 l3
    rw [← l1, zero_sub, eq_comm, neg_eq_zero] at b1
    rw [l3, ← l1, zero_sub, eq_comm, neg_eq_zero] at b2
    have h3 := (mul_eq_zero.mp b1).resolve_left ck.ne'
    have h4 := (mul_eq_zero.mp b2).resolve_left cl.ne'
    have h5 := bary_sub v i A B
    rw [D.A_i, D.ray_mirror, real_inner_smul_right, inner_add_right, h3, h4] at h5
    linarith [D.B_i]
  have hik : 0 < ⟪grad v i, grad v k⟫ := by
    have h3 : 0 < 2 * bary v k A / ‖grad v k‖ ^ 2 * ⟪grad v i, grad v k⟫ := by
      have := mul_pos hs hx
      linarith
    exact pos_of_mul_pos_right h3 ck.le
  have hactive := activeEdge_of_pos hv D.ne_ik hik
  obtain ⟨p, q, μ, hp, hq, hμ, d1, d2, hu⟩ := D.bisector
  have hj : 0 < ‖grad v j‖ ^ 2 := pow_pos (norm_pos_iff.mpr (grad_ne_zero hv j)) 2
  let w : Point := grad v i - (⟪grad v i, grad v j⟫ / ‖grad v j‖ ^ 2) • grad v j
  have wj : ⟪grad v j, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hj.ne', real_inner_comm, sub_self]
  have wi : 0 < ⟪grad v i, w⟫ := by
    have h3 : ⟪grad v i, w⟫ = (‖grad v i‖ ^ 2 * ‖grad v j‖ ^ 2 - ⟪grad v i, grad v j⟫ ^ 2) /
        ‖grad v j‖ ^ 2 := by
      have h4 := norm_ne_zero_iff.mpr (grad_ne_zero hv j)
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [h3]
    exact div_pos (gram_pos_pair hv D.ne_ij) hj
  have hc : p⁻¹ * ⟪P - A, w⟫ + q⁻¹ * ⟪Q - A, w⟫ = μ * ⟪grad v i, w⟫ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hu,
      real_inner_smul_left, inner_add_left, wj, add_zero]
  have hn1 : ‖P - A‖ = p := by rw [← dist_eq_norm, dist_comm, d1]
  have hn2 : ‖Q - A‖ = q := by rw [← dist_eq_norm, dist_comm, d2]
  have hx1 : P - A ≠ 0 := by rw [← norm_pos_iff, hn1]; exact hp
  have hx2 : Q - A ≠ 0 := by rw [← norm_pos_iff, hn2]; exact hq
  have coord (m : Face) (ε : ℝ) : bary v m (A + ε • w) = bary v m A + ε * ⟪grad v m, w⟫ := by
    have h3 := bary_sub v m (A + ε • w) A
    rw [add_sub_cancel_left, real_inner_smul_right] at h3
    linarith
  have ev (a b : ℝ) (ha : 0 < a) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < a + ε * b := by
    have h3 : ContinuousAt (fun ε : ℝ => a + ε * b) 0 := by fun_prop
    exact (h3.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  let C : ℝ := ‖w‖ ^ 2 * p⁻¹ / 2 + ‖w‖ ^ 2 * q⁻¹ / 2
  obtain ⟨ε, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := (((ev _ ⟪grad v k, w⟫ D.A_k).and
    (ev _ ⟪grad v l, w⟫ D.A_l)).and (ev _ (-C) (mul_pos hμ wi))).and self_mem_nhdsWithin |>.exists
  have hε : 0 < ε := h6
  have hin : Inside v (A + ε • w) := by
    intro m
    rw [coord]
    rcases D.cover m with rfl | rfl | rfl | rfl
    · rw [D.A_i, zero_add]
      positivity
    · rw [D.A_j, wj, mul_zero, add_zero]
    · exact h3.le
    · exact h4.le
  have hle := D.least (P, Q, A + ε • w) ⟨D.P_in, D.Q_in, hin,
    ⟨i, k, hactive, mem_faces.mpr h0.symm, mem_faces.mpr D.P_k⟩, fun m => by
      simp only [mem_faces]
      rcases D.cover m with rfl | rfl | rfl | rfl
      · exact Or.inl h0.symm
      · exact Or.inr (Or.inr (by rw [coord, D.A_j, wj, mul_zero, add_zero]))
      · exact Or.inl D.P_k
      · exact Or.inr (Or.inl D.Q_l)⟩
  change L ≤ dist P Q + dist Q (A + ε • w) + dist (A + ε • w) P at hle
  have n1 := norm_sub_smul_le (w := w) hx1 ε
  have n2 := norm_sub_smul_le (w := w) hx2 ε
  rw [hn1, sub_sub] at n1
  rw [hn2, sub_sub] at n2
  rw [dist_comm (A + ε • w) P, dist_eq_norm Q, dist_eq_norm P (A + ε • w)] at hle
  have hper := D.perimeter
  rw [d1, dist_comm Q A, d2] at hper
  have h7 : 0 < ε * (μ * ⟪grad v i, w⟫ + ε * -C) := mul_pos hε h5
  rw [← hc] at h7
  simp only [C] at h7
  nlinarith

/-- The mirror contacts lie in the open mirror faces. -/
theorem open_contacts : (0 < bary v i P ∧ 0 < bary v j P ∧ 0 < bary v l P) ∧
    0 < bary v i Q ∧ 0 < bary v j Q ∧ 0 < bary v k Q :=
  ⟨⟨D.P_off_i, D.swapActive.P_off_i, D.P_off_l⟩, D.swapMirror.P_off_i,
    D.swapMirror.swapActive.P_off_i, D.swapMirror.P_off_l⟩

end MirrorTriangle

end HearingTetrahedra.Wave.OrbitCover
