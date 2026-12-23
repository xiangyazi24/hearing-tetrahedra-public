import HearingTetrahedra.FirstActive.PlanarHinges
import HearingTetrahedra.FirstActive.TwoMirrorGeometry
import HearingTetrahedra.Wave.OrbitCover.Perpendicular

/-!
# Rigidity of the planar contact triangle

The planar triangle unfolds to the chord between the two reflections of its marked point, and
every other closed polygon with one corner on the active edge and one on each mirror face is
longer.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

/-- A triangle in the face `a` with first corner on the active edge `ab`, the other
two corners on the edges `ac` and `ad`, and the reflection conditions at the three
corners. -/
structure PlanarLoop (v : Face → Point) (a b c d : Face) (X P Q : Point) (L : ℝ) : Prop where
  /-- The tetrahedron is nondegenerate. -/
  independent : AffineIndependent ℝ v
  /-- The four labels are distinct. -/
  four : Four a b c d
  /-- The edge `ab` is active. -/
  active : ActiveEdge v a b
  /-- The first corner lies on the face `a`. -/
  X_a : bary v a X = 0
  /-- The first corner lies on the face `b`. -/
  X_b : bary v b X = 0
  /-- The first corner is off the face `c`. -/
  X_c : 0 < bary v c X
  /-- The first corner is off the face `d`. -/
  X_d : 0 < bary v d X
  /-- The second corner lies on the face `a`. -/
  P_a : bary v a P = 0
  /-- The second corner is off the face `b`. -/
  P_b : 0 < bary v b P
  /-- The second corner lies on the face `c`. -/
  P_c : bary v c P = 0
  /-- The second corner is off the face `d`. -/
  P_d : 0 < bary v d P
  /-- The third corner lies on the face `a`. -/
  Q_a : bary v a Q = 0
  /-- The third corner is off the face `b`. -/
  Q_b : 0 < bary v b Q
  /-- The third corner is off the face `c`. -/
  Q_c : 0 < bary v c Q
  /-- The third corner lies on the face `d`. -/
  Q_d : bary v d Q = 0
  /-- The faces `a` and `c` are orthogonal. -/
  right_c : ⟪grad v a, grad v c⟫ = 0
  /-- The faces `a` and `d` are orthogonal. -/
  right_d : ⟪grad v a, grad v d⟫ = 0
  /-- The tangential velocity is conserved at the first corner. -/
  turn_X : ∀ w : Point, ⟪grad v a, w⟫ = 0 → ⟪grad v b, w⟫ = 0 →
    ⟪w, unitFlight Q X⟫ = ⟪w, unitFlight X P⟫
  /-- The tangential velocity is conserved at the second corner. -/
  turn_P : ∀ w : Point, ⟪grad v a, w⟫ = 0 → ⟪grad v c, w⟫ = 0 →
    ⟪w, unitFlight X P⟫ = ⟪w, unitFlight P Q⟫
  /-- The tangential velocity is conserved at the third corner. -/
  turn_Q : ∀ w : Point, ⟪grad v a, w⟫ = 0 → ⟪grad v d, w⟫ = 0 →
    ⟪w, unitFlight P Q⟫ = ⟪w, unitFlight Q X⟫
  /-- The perimeter is `L`. -/
  perimeter : dist X P + dist P Q + dist Q X = L

namespace PlanarLoop

variable {v : Face → Point} {a b c d : Face} {X P Q : Point} {L : ℝ}
  (H : PlanarLoop v a b c d X P Q L)

include H

/-- The first two corners differ. -/
theorem XP : X ≠ P := fun h => H.P_b.ne' (h ▸ H.X_b)

/-- The last two corners differ. -/
theorem PQ : P ≠ Q := fun h => H.Q_c.ne' (h ▸ H.P_c)

/-- The third corner differs from the first. -/
theorem QX : Q ≠ X := fun h => H.Q_b.ne' (h.symm ▸ H.X_b)

/-- The perimeter is positive. -/
theorem pos : 0 < L := by
  have h1 := dist_pos.mpr H.XP
  have h2 := dist_nonneg (x := P) (y := Q)
  have h3 := dist_nonneg (x := Q) (y := X)
  linarith [H.perimeter]

omit H in
/-- A vector tangent to the carrier face, with unit length, is reflected by an
orthogonal face when its tangential part is kept and it turns back. -/
theorem reflected {g h u u' : Point} (hg : g ≠ 0) (hgh : ⟪h, g⟫ = 0)
    (hu : ⟪h, u⟫ = 0) (hu' : ⟪h, u'⟫ = 0) (n : ‖u‖ = 1) (n' : ‖u'‖ = 1)
    (keep : ∀ w : Point, ⟪h, w⟫ = 0 → ⟪g, w⟫ = 0 → ⟪w, u⟫ = ⟪w, u'⟫)
    (neg : ⟪g, u⟫ < 0) (posv : 0 < ⟪g, u'⟫) :
    u' = u - (2 * ⟪g, u⟫ / ‖g‖ ^ 2) • g := by
  have hG : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  set k := ⟪g, u⟫ / ‖g‖ ^ 2 with hk
  set k' := ⟪g, u'⟫ / ‖g‖ ^ 2 with hk'
  have ek : ⟪g, u⟫ = k * ‖g‖ ^ 2 := by rw [hk, div_mul_cancel₀ _ hG]
  have ek' : ⟪g, u'⟫ = k' * ‖g‖ ^ 2 := by rw [hk', div_mul_cancel₀ _ hG]
  have tg : ∀ (x : Point) (r : ℝ), ⟪g, x⟫ = r * ‖g‖ ^ 2 → ⟪g, x - r • g⟫ = 0 := by
    intro x r e
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, e, sub_self]
  set t := u - k • g with ht
  set t' := u' - k' • g with ht'
  have gt : ⟪g, t⟫ = 0 := tg u k ek
  have gt' : ⟪g, t'⟫ = 0 := tg u' k' ek'
  have htt : ⟪h, t - t'⟫ = 0 := by
    rw [inner_sub_right, ht, ht', inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hu, hu', hgh]
    ring
  have gtt : ⟪g, t - t'⟫ = 0 := by rw [inner_sub_right, gt, gt', sub_self]
  have same : t = t' := by
    have h0 := keep (t - t') htt gtt
    have h1 : ⟪t - t', t - t'⟫ = 0 := by
      have e : t - t' = u - u' - (k - k') • g := by
        rw [ht, ht']
        module
      nth_rw 2 [e]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_comm g, gtt,
        h0, sub_self, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)
  have len : ∀ (x : Point) (r : ℝ), ⟪g, x - r • g⟫ = 0 →
      ‖x‖ ^ 2 = ‖x - r • g‖ ^ 2 + r ^ 2 * ‖g‖ ^ 2 := by
    intro x r e
    have h := norm_add_sq_real (x - r • g) (r • g)
    rw [sub_add_cancel, real_inner_smul_right, real_inner_comm g, e, mul_zero, mul_zero,
      add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    exact h
  have l := len u k gt
  have l' := len u' k' gt'
  rw [← ht, n] at l
  rw [← ht', n', ← same] at l'
  have sq : k ^ 2 = k' ^ 2 := mul_right_cancel₀ hG (by linarith)
  have gg : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) 2
  have kn : k < 0 := by
    rw [hk]
    exact div_neg_of_neg_of_pos neg gg
  have kp : 0 < k' := by
    rw [hk']
    exact div_pos posv gg
  have ks : k' = -k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
    · linarith
    · linarith
  have e : u' = t + k' • g := by rw [same, ht', sub_add_cancel]
  rw [e, ks, ht, mul_div_assoc, ← hk]
  module

/-- The gradient of a face is not zero. -/
theorem grad_ne (m : Face) : grad v m ≠ 0 :=
  HearingTetrahedra.FirstActive.grad_ne_zero H.independent m

/-- The flights run in the carrier face. -/
theorem flight_a {x y : Point} (hx : bary v a x = 0) (hy : bary v a y = 0) :
    ⟪grad v a, unitFlight x y⟫ = 0 := by
  have _ := H
  rw [unitFlight, NormedSpace.normalize, real_inner_smul_right, ← bary_sub, hx, hy, sub_self,
    mul_zero]

omit H in
/-- The sign of a flight against a face is the sign of the change of coordinate. -/
theorem flight_inner {x y : Point} (hxy : x ≠ y) (m : Face) :
    dist x y * ⟪grad v m, unitFlight x y⟫ = bary v m y - bary v m x := by
  rw [bary_sub, dist_comm, dist_eq_norm, ← real_inner_smul_right]
  congr 1
  have _ := hxy
  exact NormedSpace.norm_smul_normalize (y - x)

/-- The reflection at the second corner. -/
theorem reflect_P : unitFlight P Q = unitFlight X P -
    (2 * ⟪grad v c, unitFlight X P⟫ / ‖grad v c‖ ^ 2) • grad v c := by
  refine reflected (h := grad v a) (H.grad_ne c) H.right_c (H.flight_a H.X_a H.P_a)
    (H.flight_a H.P_a H.Q_a) (norm_unitFlight H.XP) (norm_unitFlight H.PQ) H.turn_P ?_ ?_
  · have h := flight_inner (v := v) H.XP c
    rw [H.P_c, zero_sub] at h
    have hp := dist_pos.mpr H.XP
    exact neg_of_mul_neg_right (by rw [h]; linarith [H.X_c]) hp.le
  · have h := flight_inner (v := v) H.PQ c
    rw [H.P_c, sub_zero] at h
    have hp := dist_pos.mpr H.PQ
    exact pos_of_mul_pos_right (by rw [h]; exact H.Q_c) hp.le

/-- The reflection at the third corner. -/
theorem reflect_Q : unitFlight Q X = unitFlight P Q -
    (2 * ⟪grad v d, unitFlight P Q⟫ / ‖grad v d‖ ^ 2) • grad v d := by
  refine reflected (h := grad v a) (H.grad_ne d) H.right_d (H.flight_a H.P_a H.Q_a)
    (H.flight_a H.Q_a H.X_a) (norm_unitFlight H.PQ) (norm_unitFlight H.QX) H.turn_Q ?_ ?_
  · have h := flight_inner (v := v) H.PQ d
    rw [H.Q_d, zero_sub] at h
    have hp := dist_pos.mpr H.PQ
    exact neg_of_mul_neg_right (by rw [h]; linarith [H.P_d]) hp.le
  · have h := flight_inner (v := v) H.QX d
    rw [H.Q_d, sub_zero] at h
    have hp := dist_pos.mpr H.QX
    exact pos_of_mul_pos_right (by rw [h]; exact H.X_d) hp.le

/-- The unfolded chord is the period times the middle velocity. -/
theorem chord : faceMirror v d X - faceMirror v c X = L • unitFlight P Q := by
  have mirror : ∀ (m : Face) (S : Point), bary v m S = 0 → faceMirror v m X - S =
      (X - S) - (2 * ⟪grad v m, X - S⟫ / ‖grad v m‖ ^ 2) • grad v m := by
    intro m S hS
    rw [faceMirror, ← bary_sub, hS, sub_zero]
    abel
  have leg : ∀ x y : Point, y - x = dist x y • unitFlight x y := by
    intro x y
    rw [dist_comm, dist_eq_norm]
    exact (NormedSpace.norm_smul_normalize (y - x)).symm
  have e1 : faceMirror v c X - P = -(dist X P • unitFlight P Q) := by
    rw [mirror c P H.P_c]
    have h : X - P = -(dist X P • unitFlight X P) := by rw [← leg, neg_sub]
    rw [h, H.reflect_P, inner_neg_right, real_inner_smul_right]
    module
  have e2 : faceMirror v d X - Q = dist Q X • unitFlight P Q := by
    rw [mirror d Q H.Q_d, leg Q X, H.reflect_Q]
    have hG : ‖grad v d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.grad_ne d))
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hG]
    match_scalars <;> ring
  have e3 := leg P Q
  have split : faceMirror v d X - faceMirror v c X =
      (faceMirror v d X - Q) + (Q - P) - (faceMirror v c X - P) := by abel
  rw [split, e1, e2, e3, ← H.perimeter]
  module

/-- The change of the chord along the active edge is orthogonal to the chord. -/
theorem chord_orthogonal {h : Point} (ha : ⟪grad v a, h⟫ = 0) (hb : ⟪grad v b, h⟫ = 0) :
    ⟪unitFlight P Q, (⟪grad v c, h⟫ / ‖grad v c‖ ^ 2) • grad v c -
      (⟪grad v d, h⟫ / ‖grad v d‖ ^ 2) • grad v d⟫ = 0 := by
  have gc : ‖grad v c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.grad_ne c))
  have gd : ‖grad v d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.grad_ne d))
  have keep : ⟪h, unitFlight Q X⟫ = ⟪h, unitFlight X P⟫ := H.turn_X h ha hb
  have r1 := congrArg (fun z : Point => ⟪h, z⟫) H.reflect_P
  have r2 := congrArg (fun z : Point => ⟪h, z⟫) H.reflect_Q
  simp only [inner_sub_right, real_inner_smul_right] at r1 r2
  have c1 : ⟪grad v c, unitFlight P Q⟫ = -⟪grad v c, unitFlight X P⟫ := by
    rw [H.reflect_P, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ gc]
    ring
  rw [keep] at r2
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (grad v c) (unitFlight P Q), real_inner_comm (grad v d) (unitFlight P Q), c1]
  rw [real_inner_comm (grad v c) h] at r1
  rw [real_inner_comm (grad v d) h] at r2
  linear_combination (-1 / 2 : ℝ) * r1 + (-1 / 2 : ℝ) * r2

/-- A closed polygon with corners on the active edge and on the two mirror faces
which is not longer than `L` is the planar triangle. -/
theorem unique {x p q : Point} (xa : bary v a x = 0) (xb : bary v b x = 0)
    (pc : bary v c p = 0) (qd : bary v d q = 0)
    (short : dist x p + dist p q + dist q x ≤ L) : x = X ∧ p = P ∧ q = Q := by
  have hv := H.independent
  have mc : ∀ z y : Point, bary v c y = 0 → dist (faceMirror v c z) y = dist z y := by
    intro z y hy
    conv_lhs => rw [← faceMirror_eq_self_of_mem_faces v c (mem_faces.mpr hy)]
    exact dist_faceMirror hv c z y
  have md : ∀ z y : Point, bary v d y = 0 → dist y (faceMirror v d z) = dist y z := by
    intro z y hy
    conv_lhs => rw [← faceMirror_eq_self_of_mem_faces v d (mem_faces.mpr hy)]
    exact dist_faceMirror hv d y z
  have bound : dist (faceMirror v c x) (faceMirror v d x) ≤
      dist (faceMirror v c x) p + dist p q + dist q (faceMirror v d x) :=
    dist_triangle4 _ _ _ _
  rw [mc x p pc, md x q qd] at bound
  -- the chord at `x`
  set h := x - X with hh
  have ha : ⟪grad v a, h⟫ = 0 := by rw [hh, ← bary_sub, xa, H.X_a, sub_self]
  have hb : ⟪grad v b, h⟫ = 0 := by rw [hh, ← bary_sub, xb, H.X_b, sub_self]
  set Δ : Point := (⟪grad v c, h⟫ / ‖grad v c‖ ^ 2) • grad v c -
    (⟪grad v d, h⟫ / ‖grad v d‖ ^ 2) • grad v d with hΔ
  have move : faceMirror v d x - faceMirror v c x = L • unitFlight P Q + (2 : ℝ) • Δ := by
    have bc : bary v c x = bary v c X + ⟪grad v c, h⟫ := by
      rw [hh, ← bary_sub]
      ring
    have bd : bary v d x = bary v d X + ⟪grad v d, h⟫ := by
      rw [hh, ← bary_sub]
      ring
    rw [← H.chord, hΔ]
    unfold faceMirror
    rw [bc, bd]
    module
  have orth : ⟪L • unitFlight P Q, (2 : ℝ) • Δ⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hΔ, H.chord_orthogonal ha hb, mul_zero,
      mul_zero]
  have sq : ‖faceMirror v d x - faceMirror v c x‖ ^ 2 = L ^ 2 + ‖(2 : ℝ) • Δ‖ ^ 2 := by
    rw [move, norm_add_sq_real, orth, norm_smul, norm_unitFlight H.PQ, mul_one,
      Real.norm_of_nonneg H.pos.le]
    ring
  have le : ‖faceMirror v d x - faceMirror v c x‖ ≤ L := by
    rw [← dist_eq_norm, dist_comm]
    exact bound.trans short
  have Δ0 : Δ = 0 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [sq] at h1
    have h2 : ‖(2 : ℝ) • Δ‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h3 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  -- hence the marked point does not move
  have hc0 : ⟪grad v c, h⟫ = 0 ∧ ⟪grad v d, h⟫ = 0 := by
    have gc : ‖grad v c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.grad_ne c))
    have gd : ‖grad v d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.grad_ne d))
    have e := sub_eq_zero.mp (hΔ.symm.trans Δ0)
    have key : ∀ m : Face, (⟪grad v c, h⟫ / ‖grad v c‖ ^ 2) * bary v c (v m) -
        (⟪grad v c, h⟫ / ‖grad v c‖ ^ 2) * bary v c X =
        (⟪grad v d, h⟫ / ‖grad v d‖ ^ 2) * bary v d (v m) -
        (⟪grad v d, h⟫ / ‖grad v d‖ ^ 2) * bary v d X := by
      intro m
      have h' := congrArg (fun z : Point => ⟪z, v m - X⟫) e
      simp only [real_inner_smul_left, ← bary_sub] at h'
      linear_combination h'
    have kc := key c
    have kd := key d
    have ka := key a
    rw [FourFacePaths.bary_vertex v hv, FourFacePaths.bary_vertex v hv, if_pos rfl, if_neg H.four.cd.symm]
      at kc
    rw [FourFacePaths.bary_vertex v hv, FourFacePaths.bary_vertex v hv, if_neg H.four.cd, if_pos rfl] at kd
    rw [FourFacePaths.bary_vertex v hv, FourFacePaths.bary_vertex v hv, if_neg H.four.ac.symm,
      if_neg H.four.ad.symm] at ka
    set r := ⟪grad v c, h⟫ / ‖grad v c‖ ^ 2 with hr
    set s := ⟪grad v d, h⟫ / ‖grad v d‖ ^ 2 with hs
    have r0 : r = 0 := by linear_combination kc - ka
    have s0 : s = 0 := by linear_combination ka - kd
    exact ⟨(div_eq_zero_iff.mp (hr ▸ r0)).resolve_right gc,
      (div_eq_zero_iff.mp (hs ▸ s0)).resolve_right gd⟩
  have h0 : h = 0 := by
    have all : ∀ m : Face, ⟪grad v m, h⟫ = 0 := by
      intro m
      rcases four_label_cases H.four m with rfl | rfl | rfl | rfl
      exacts [ha, hb, hc0.1, hc0.2]
    have same : ∀ m : Face, bary v m x = bary v m X := fun m => by
      rw [← sub_eq_zero, bary_sub, ← hh]
      exact all m
    have r1 := bary_reconstruct hv x
    have r2 := bary_reconstruct hv X
    rw [hh, sub_eq_zero, ← r1, ← r2]
    congr 1
    exact funext same
  have xX : x = X := sub_eq_zero.mp (hh.symm.trans h0)
  subst xX
  have span : dist (faceMirror v c x) (faceMirror v d x) = L := by
    rw [dist_comm, dist_eq_norm, H.chord, norm_smul, norm_unitFlight H.PQ, mul_one,
      Real.norm_of_nonneg H.pos.le]
  have onchord : ∀ y : Point, dist (faceMirror v c x) y + dist y (faceMirror v d x) = L →
      ∃ τ : ℝ, y = faceMirror v c x + τ • (faceMirror v d x - faceMirror v c x) := by
    intro y hy
    have hw : y ∈ segment ℝ (faceMirror v c x) (faceMirror v d x) :=
      mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp (hy.trans span.symm))
    rw [segment_eq_image'] at hw
    obtain ⟨τ, -, e⟩ := hw
    exact ⟨τ, e.symm⟩
  have coord : ∀ (m : Face) (τ : ℝ),
      bary v m (faceMirror v c x + τ • (faceMirror v d x - faceMirror v c x)) =
        (1 - τ) * bary v m (faceMirror v c x) + τ * bary v m (faceMirror v d x) := by
    intro m τ
    rw [← bary_combination m _ _ (sub_add_cancel 1 τ)]
    congr 1
    module
  have single : ∀ (m : Face) (y z : Point), bary v m y = 0 → bary v m z = 0 →
      (bary v m (faceMirror v c x) ≠ 0 ∨ bary v m (faceMirror v d x) ≠ 0) →
      (∃ τ : ℝ, y = faceMirror v c x + τ • (faceMirror v d x - faceMirror v c x)) →
      (∃ τ : ℝ, z = faceMirror v c x + τ • (faceMirror v d x - faceMirror v c x)) → y = z := by
    rintro m y z hy hz hne ⟨τ, rfl⟩ ⟨σ, rfl⟩
    rw [coord] at hy hz
    have e : τ = σ := by
      by_contra hτ
      have h1 : (τ - σ) * (bary v m (faceMirror v d x) - bary v m (faceMirror v c x)) = 0 := by
        linear_combination hy - hz
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hτ))
      rw [h2] at hy hne
      have h3 : bary v m (faceMirror v c x) = 0 := by linear_combination hy
      exact hne.elim (fun h => h h3) (fun h => h h3)
    rw [e]
  have own : ∀ m : Face, 0 < bary v m x → bary v m (faceMirror v m x) ≠ 0 := by
    intro m hm
    have g2 : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (H.grad_ne m))
    rw [bary_faceMirror_eq, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ g2]
    intro h
    linarith
  -- the given corners and the planar corners both lie on the chord
  have pathlen : ∀ s t : Point, bary v c s = 0 → bary v d t = 0 →
      dist x s + dist s t + dist t x ≤ L →
      dist (faceMirror v c x) s + dist s (faceMirror v d x) = L ∧
        dist (faceMirror v c x) t + dist t (faceMirror v d x) = L := by
    intro s t sc td hle
    have t1 := dist_triangle (faceMirror v c x) s (faceMirror v d x)
    have t2 := dist_triangle s t (faceMirror v d x)
    have t3 := dist_triangle (faceMirror v c x) t (faceMirror v d x)
    have t4 := dist_triangle (faceMirror v c x) s t
    rw [span] at t1 t3
    rw [mc x s sc] at t1 t4 ⊢
    rw [md x t td] at t2 t3 ⊢
    constructor <;> linarith
  have l1 := pathlen p q pc qd short
  have l2 := pathlen P Q H.P_c H.Q_d H.perimeter.le
  exact ⟨rfl, single c p P pc H.P_c (Or.inl (own c H.X_c)) (onchord p l1.1) (onchord P l2.1),
    single d q Q qd H.Q_d (Or.inr (own d H.X_d)) (onchord q l1.2) (onchord Q l2.2)⟩

end PlanarLoop

end HearingTetrahedra.Wave.OrbitCover
