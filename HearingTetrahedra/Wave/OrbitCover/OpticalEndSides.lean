import HearingTetrahedra.Wave.OrbitCover.TwoMirrorNeighbour

/-!
# Straight lines folded in the plane of a face

A ray that can touch only one face during an interval is the straight line, folded in the plane
of this face. In particular the sides of the least triangle of a two-mirror row are the folds of
the two straight lines through the foot.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- A coordinate along a line. -/
theorem bary_along (n : Face) (x w : Point) (t : ℝ) :
    bary v n (x + t • w) = bary v n x + t * ⟪grad v n, w⟫ := by
  have h1 := bary_sub v n (x + t • w) x
  rw [add_sub_cancel_left, real_inner_smul_right] at h1
  linarith

/-- The fold of the space onto the inner side of a face. -/
def planeFold (v : Tet) (m : Face) (x : Point) : Point :=
  x + ((|bary v m x| - bary v m x) / ‖grad v m‖ ^ 2) • grad v m

/-- The fold is the identity on the inner side. -/
theorem planeFold_of_nonneg {m : Face} {x : Point} (h : 0 ≤ bary v m x) : planeFold v m x = x := by
  rw [planeFold, abs_of_nonneg h, sub_self, zero_div, zero_smul, add_zero]

/-- The fold is the reflection on the outer side. -/
theorem planeFold_of_nonpos {m : Face} {x : Point} (h : bary v m x ≤ 0) :
    planeFold v m x = reflectFace v m x := by
  rw [planeFold, abs_of_nonpos h, reflectFace]
  module

/-- The reflection in the plane of a face is an involution. -/
theorem reflectFace_reflectFace (hv : AffineIndependent ℝ v) (m : Face) (x : Point) :
    reflectFace v m (reflectFace v m x) = x := by
  rw [reflectFace, bary_reflectFace_self hv, reflectFace]
  module

/-- The fold is continuous. -/
theorem continuous_planeFold (m : Face) : Continuous (planeFold v m) := by
  have h1 := continuous_bary (v := v) m
  unfold planeFold
  fun_prop

/-- The coordinate of a folded point. -/
theorem bary_planeFold {m : Face} (hg : grad v m ≠ 0) (x : Point) :
    bary v m (planeFold v m x) = |bary v m x| := by
  have hn : ‖grad v m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have h1 := bary_sub v m (planeFold v m x) x
  rw [planeFold, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hn] at h1
  rw [planeFold]
  linarith

/-- The fold does not change the components along the face. -/
theorem inner_planeFold {m : Face} {w : Point} (hw : ⟪grad v m, w⟫ = 0) (x : Point) :
    ⟪w, planeFold v m x⟫ = ⟪w, x⟫ := by
  rw [planeFold, inner_add_right, real_inner_smul_right, real_inner_comm (grad v m) w, hw,
    mul_zero, add_zero]

/-- A point is determined by its coordinate and its components along a face. -/
theorem eq_of_bary_inner {m : Face} {x y : Point} (h1 : bary v m x = bary v m y)
    (h2 : ∀ w, ⟪grad v m, w⟫ = 0 → ⟪w, x⟫ = ⟪w, y⟫) : x = y := by
  refine eq_of_inner h2 ?_
  have h3 := bary_sub v m x y
  rw [h1, sub_self, inner_sub_right] at h3
  linarith

section ray

variable {z : Path} {Γ : ℝ → Phase v}

/-- A ray that can touch only one face is the fold of the line from its start. -/
theorem fold_forward (hΓ : Normalized v Γ) (hs : ∀ u, space (Γ u) = z u) {m : Face}
    (hg : grad v m ≠ 0) (hin : ∀ t, 0 ≤ bary v m (z t)) {a b : ℝ}
    (hW : ∀ t ∈ Icc a b, z t ∈ offFaces v {m}) :
    ∀ t ∈ Icc a b, z t = planeFold v m (z a + (t - a) • momentum Γ a) := by
  intro t ht
  have hW' : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v {m} := fun t ht => by rw [hs]; exact hW t ht
  have h1 := (normal_motion hΓ hg hW' t ht).2
  rw [hs, hs] at h1
  have h2 := bary_sub v m (z a + (t - a) • momentum Γ a) (z a)
  rw [add_sub_cancel_left, real_inner_smul_right] at h2
  refine eq_of_bary_inner (v := v) (m := m) ?_ fun w hw => ?_
  · rw [bary_planeFold hg, ← abs_of_nonneg (hin t), ← sq_eq_sq_iff_abs_eq_abs, h1]
    congr 1
    linarith
  · rw [inner_planeFold hw, inner_add_right, real_inner_smul_right]
    have h3 := (parallel_motion hΓ hw hW' t ht).2
    rw [hs, hs] at h3
    exact h3

/-- A ray that can touch only one face is the fold of the line to its end. -/
theorem fold_backward (hΓ : Normalized v Γ) (hs : ∀ u, space (Γ u) = z u) {m : Face}
    (hg : grad v m ≠ 0) (hin : ∀ t, 0 ≤ bary v m (z t)) {a b : ℝ}
    (hW : ∀ t ∈ Icc a b, z t ∈ offFaces v {m}) (hb : 0 < bary v m (z b)) :
    ∀ t ∈ Icc a b, z t = planeFold v m (z b + (t - b) • momentum Γ b) := by
  intro t ht
  have hW' : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v {m} := fun t ht => by rw [hs]; exact hW t ht
  have hbb : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have h1 := (normal_motion hΓ hg hW' t ht).2
  obtain ⟨h2, h3⟩ := normal_motion hΓ hg hW' b hbb
  rw [hs, hs] at h1 h2 h3
  set c := bary v m (z a)
  set d := ⟪grad v m, momentum Γ a⟫
  set r := bary v m (z b)
  set n := ⟪grad v m, momentum Γ b⟫
  have h4 := bary_sub v m (z b + (t - b) • momentum Γ b) (z b)
  rw [add_sub_cancel_left, real_inner_smul_right] at h4
  refine eq_of_bary_inner (v := v) (m := m) ?_ fun w hw => ?_
  · rw [bary_planeFold hg, ← abs_of_nonneg (hin t), ← sq_eq_sq_iff_abs_eq_abs, h1]
    have h5 : bary v m (z b + (t - b) • momentum Γ b) = r + (t - b) * n := by linarith
    rw [h5]
    have h6 : r ≠ 0 := hb.ne'
    have h7 : n ^ 2 = d ^ 2 := by
      have h8 : r ^ 2 * n ^ 2 = r ^ 2 * d ^ 2 := by
        nth_rw 2 [h3]
        rw [← mul_pow, h2]
        ring
      exact mul_left_cancel₀ (pow_ne_zero 2 h6) h8
    linear_combination -h3 - 2 * (t - b) * h2 - (t - b) ^ 2 * h7
  · rw [inner_planeFold hw, inner_add_right, real_inner_smul_right]
    obtain ⟨-, e1⟩ := parallel_motion hΓ hw hW' t ht
    obtain ⟨e2, e3⟩ := parallel_motion hΓ hw hW' b hbb
    rw [hs, hs] at e1 e3
    rw [e1, e3, e2]
    ring

end ray

/-- The facts on a ray along the least triangle that determine the rays near it: it departs from
the foot `A` with direction `q`, touches the face `k` at the time `d` and the face `l` at the time
`c`, and arrives at the foot with direction `p`. -/
structure EndRay (v : Tet) (i j k l : Face) (A p q : Point) (L d c : ℝ) (y : Path) : Prop where
  /-- The path is a periodic ray. -/
  ray : y ∈ rays v L
  /-- The first contact is after the departure. -/
  d_pos : 0 < d
  /-- The contacts are in this order. -/
  d_lt : d < c
  /-- The second contact is before the arrival. -/
  c_lt : c < L
  /-- The first side. -/
  depart : ∀ t ∈ Icc 0 d, y t = A + t • q
  /-- The last side. -/
  arrive : ∀ t ∈ Icc (c - L) 0, y t = A + t • p
  /-- The foot is off the face `k`. -/
  foot_k : 0 < bary v k A
  /-- The foot is off the face `l`. -/
  foot_l : 0 < bary v l A
  /-- Before the second contact only the face `k` is touched. -/
  first : ∀ t ∈ Ioo 0 c, 0 < bary v i (y t) ∧ 0 < bary v j (y t) ∧ 0 < bary v l (y t)
  /-- After the first contact only the face `l` is touched. -/
  second : ∀ t ∈ Ioo d L, 0 < bary v i (y t) ∧ 0 < bary v j (y t) ∧ 0 < bary v k (y t)
  /-- The first contact. -/
  hit_k : bary v k (A + d • q) = 0
  /-- The second contact. -/
  hit_l : bary v l (A + (c - L) • p) = 0
  /-- Between the foot and the second contact the path is a folded line. -/
  fold_k : ∀ t ∈ Ioo 0 c, y t = planeFold v k (A + t • q)
  /-- Between the first contact and the foot the path is a folded line. -/
  fold_l : ∀ t ∈ Ioo d L, y t = planeFold v l (A + (t - L) • p)

/-- A normalized ray has at a position off all faces the momentum of the line that it follows. -/
theorem momentum_eq_of_line {z : Path} {Γ : ℝ → Phase v} (hΓ : Normalized v Γ)
    (hs : ∀ u, space (Γ u) = z u) (hv : AffineIndependent ℝ v) {a b : ℝ} (hab : a < b)
    (hW : ∀ t ∈ Icc a b, ∀ m, 0 < bary v m (z t)) {x w : Point}
    (h : ∀ t ∈ Icc a b, z t = x + t • w) : ∀ t ∈ Icc a b, momentum Γ t = w := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hin (m : Face) (t : ℝ) : 0 ≤ bary v m (z t) := by
    rw [← hs, ← lift_space]
    exact (lift (Γ t)).property.1 m
  have key (t : ℝ) (ht : t ∈ Icc a b) (hta : t < b) : momentum Γ t = w := by
    have e1 : z b = z t + (b - t) • momentum Γ t := by
      have h1 (m : Face) := fold_forward hΓ hs (grad_ne_zero hv m) (hin m) (a := t) (b := b)
        (fun u hu n _ => hW u ⟨ht.1.trans hu.1, hu.2⟩ n) b ⟨hta.le, le_rfl⟩
      have h2 (m : Face) : 0 ≤ bary v m (z t + (b - t) • momentum Γ t) := by
        by_contra! hcon
        have h3 := bary_sub v m (z t + (b - t) • momentum Γ t) (z t)
        rw [add_sub_cancel_left, real_inner_smul_right] at h3
        have h4 := hW t ht m
        set n := ⟪grad v m, momentum Γ t⟫
        -- the line would leave the face `m` during the interval
        have h5 : n < 0 := by
          by_contra! h5
          nlinarith [mul_nonneg (sub_nonneg.mpr hta.le) h5]
        have h6 : bary v m (z t) / -n ∈ Icc 0 (b - t) := by
          refine ⟨div_nonneg h4.le (by linarith), (div_le_iff₀ (by linarith)).mpr ?_⟩
          linarith
        have h7 : t + bary v m (z t) / -n ∈ Icc t b := ⟨by linarith [h6.1], by linarith [h6.2]⟩
        have h8 := fold_forward hΓ hs (grad_ne_zero hv m) (hin m) (a := t) (b := b)
          (fun u hu n _ => hW u ⟨ht.1.trans hu.1, hu.2⟩ n) _ h7
        have h9 := congrArg (bary v m) h8
        rw [bary_planeFold (grad_ne_zero hv m)] at h9
        have h10 := bary_along (v := v) m (z t) (momentum Γ t) (t + bary v m (z t) / -n - t)
        change _ = _ + (t + bary v m (z t) / -n - t) * n at h10
        have h11 : (t + bary v m (z t) / -n - t) * n = -bary v m (z t) := by
          have : n ≠ 0 := h5.ne
          field_simp
          ring
        rw [h11] at h10
        have h12 : bary v m (z t + (t + bary v m (z t) / -n - t) • momentum Γ t) = 0 := by
          linarith
        rw [h12, abs_zero] at h9
        exact (hW _ ⟨ht.1.trans h7.1, h7.2⟩ m).ne' h9
      rw [h1 0, planeFold_of_nonneg (h2 0)]
    rw [h b hb, h t ht] at e1
    have h2 : (b - t) • momentum Γ t = (b - t) • w := by
      have h3 : (b - t) • w = x + b • w - (x + t • w) := by module
      rw [h3, e1]
      abel
    exact smul_right_injective Point (sub_pos.mpr hta).ne' h2
  intro t ht
  rcases ht.2.lt_or_eq with h1 | h1
  · exact key t ht h1
  · have h2 : momentum Γ b = momentum Γ a := by
      refine ext_inner_left ℝ fun u => ?_
      -- compare with one face at a time
      have h3 (m : Face) (u : Point) (hu : ⟪grad v m, u⟫ = 0) :
          ⟪u, momentum Γ b⟫ = ⟪u, momentum Γ a⟫ :=
        (parallel_motion hΓ hu (fun t ht n _ => by rw [hs]; exact hW t ht n) b hb).1
      have h4 := h3 0 (u - (⟪grad v 0, u⟫ / ‖grad v 0‖ ^ 2) • grad v 0) (by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (grad_ne_zero hv 0))), sub_self])
      have h5 : ⟪grad v 0, momentum Γ b⟫ = ⟪grad v 0, momentum Γ a⟫ := by
        obtain ⟨n1, n2⟩ := normal_motion hΓ (grad_ne_zero hv 0)
          (fun t ht n _ => by rw [hs]; exact hW t ht n) b hb
        rw [hs, hs] at n1 n2
        have p1 : 0 < bary v 0 (z b) := hW b hb 0
        have e2 := key a ha hab
        have e3 : bary v 0 (z b) = bary v 0 (z a) + (b - a) * ⟪grad v 0, momentum Γ a⟫ := by
          have h6 := bary_sub v 0 (z b) (z a)
          rw [h b hb, h a ha, add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_right] at h6
          rw [e2, h b hb, h a ha]
          linarith
        rw [← e3, mul_comm] at n1
        exact mul_right_cancel₀ p1.ne' n1
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h5] at h4
      linarith
    rw [h1, h2]
    exact key a ha hab

namespace MirrorTriangle

variable (T : MirrorTriangle v i j k l A B P Q κ L)

include T

/-- A ray that visits the corners of the least triangle in order from time zero on. -/
theorem endRay {y : Path} (hy : y ∈ rays v L) (hA : y 0 = A) (hP : y (dist A P) = P)
    (hQ : y (dist A P + dist P Q) = Q) :
    EndRay v i j k l A ((dist A Q)⁻¹ • (A - Q)) ((dist A P)⁻¹ • (P - A)) L (dist A P)
      (dist A P + dist P Q) y := by
  have hlip := lipschitz_of_periodicRay hy
  have yper := PeriodicRay.periodic hy
  have hin := PeriodicRay.inside hy
  obtain ⟨⟨Pi, Pj, Pl⟩, Qi, Qj, Qk⟩ := T.open_contacts
  have hsum := T.perimeter
  have pos₁ : 0 < dist A P := dist_pos.mpr fun h => T.A_k.ne' (h ▸ T.P_k)
  have pos₂ : 0 < dist P Q := dist_pos.mpr T.corners_ne
  have pos₃ : 0 < dist A Q := dist_pos.mpr fun h => T.A_l.ne' (h ▸ T.Q_l)
  rw [dist_comm Q A] at hsum
  set d₁ := dist A P with hd₁
  set d₂ := dist P Q with hd₂
  set d₃ := dist A Q with hd₃
  have hL : y L = A := by
    have h1 := yper 0
    rwa [zero_add, hA] at h1
  have hQ' : y (-d₃) = Q := by
    rw [← yper (-d₃), ← hQ]
    congr 1
    linarith
  have s₁ : dist (y 0) (y d₁) = d₁ - 0 := by rw [hA, hP, sub_zero]
  have s₂ : dist (y d₁) (y (d₁ + d₂)) = d₁ + d₂ - d₁ := by rw [hP, hQ, add_sub_cancel_left]
  have s₃ : dist (y (-d₃)) (y 0) = 0 - -d₃ := by
    rw [hA, hQ', sub_neg_eq_add, zero_add, dist_comm]
  have s₄ : dist (y (d₁ + d₂)) (y L) = L - (d₁ + d₂) := by
    rw [hQ, hL, dist_comm]
    linarith
  have w₁ (t : ℝ) (ht : t ∈ Ioo 0 (d₁ + d₂)) :
      0 < bary v i (y t) ∧ 0 < bary v j (y t) ∧ 0 < bary v l (y t) := by
    have h1 (m : Face) (hm : 0 < bary v m P) : 0 < bary v m (y t) := by
      rcases le_total t d₁ with h | h
      · exact side_pos hlip pos₁ s₁ ⟨ht.1.le, h⟩ (hin _ m) (hin _ m)
          (Or.inr ⟨by rw [hP]; exact hm, ht.1⟩)
      · exact side_pos hlip (by linarith) s₂ ⟨h, ht.2.le⟩ (hin _ m) (hin _ m)
          (Or.inl ⟨by rw [hP]; exact hm, ht.2⟩)
    exact ⟨h1 i Pi, h1 j Pj, h1 l Pl⟩
  have w₂ (t : ℝ) (ht : t ∈ Ioo d₁ L) :
      0 < bary v i (y t) ∧ 0 < bary v j (y t) ∧ 0 < bary v k (y t) := by
    have h1 (m : Face) (hm : 0 < bary v m Q) : 0 < bary v m (y t) := by
      rcases le_total t (d₁ + d₂) with h | h
      · exact side_pos hlip (by linarith) s₂ ⟨ht.1.le, h⟩ (hin _ m) (hin _ m)
          (Or.inr ⟨by rw [hQ]; exact hm, ht.1⟩)
      · exact side_pos hlip (by linarith) s₄ ⟨h, ht.2.le⟩ (hin _ m) (hin _ m)
          (Or.inl ⟨by rw [hQ]; exact hm, ht.2⟩)
    exact ⟨h1 i Qi, h1 j Qj, h1 k Qk⟩
  have dep (t : ℝ) (ht : t ∈ Icc 0 d₁) : y t = A + t • (d₁⁻¹ • (P - A)) := by
    rw [side hlip pos₁ s₁ ht, hA, hP, sub_zero, sub_zero, smul_smul, div_eq_mul_inv]
  have arr (t : ℝ) (ht : t ∈ Icc (-d₃) 0) : y t = A + t • (d₃⁻¹ • (A - Q)) := by
    rw [side hlip (by linarith) s₃ ht, hA, hQ', smul_smul]
    have h1 : (t - -d₃) / (0 - -d₃) = 1 + t * d₃⁻¹ := by
      have h0 : d₃ ≠ 0 := pos₃.ne'
      rw [zero_sub, neg_neg]
      field_simp
      ring
    rw [h1]
    module
  have pK (t : ℝ) (ht : t ∈ Ico 0 d₁) : 0 < bary v k (y t) :=
    side_pos hlip pos₁ s₁ ⟨ht.1, ht.2.le⟩ (hin _ k) (hin _ k)
      (Or.inl ⟨by rw [hA]; exact T.A_k, ht.2⟩)
  have pL (t : ℝ) (ht : t ∈ Ioc (d₁ + d₂) L) : 0 < bary v l (y t) :=
    side_pos hlip (by linarith) s₄ ⟨ht.1.le, ht.2⟩ (hin _ l) (hin _ l)
      (Or.inr ⟨by rw [hL]; exact T.A_l, ht.1⟩)
  have hy' := hy
  obtain ⟨Γ, hΓ, -, hs⟩ := hy'
  have cd : d₁ + d₂ - L = -d₃ := by linarith
  refine
    { ray := hy
      d_pos := pos₁
      d_lt := by linarith
      c_lt := by linarith
      depart := dep
      arrive := fun t ht => arr t (by rwa [cd] at ht)
      foot_k := T.A_k
      foot_l := T.A_l
      first := w₁
      second := w₂
      hit_k := by rw [← dep d₁ ⟨pos₁.le, le_rfl⟩, hP, T.P_k]
      hit_l := by rw [cd, ← arr (-d₃) ⟨le_rfl, by linarith⟩, hQ', T.Q_l]
      fold_k := fun t ht => ?_
      fold_l := fun t ht => ?_ }
  · rcases le_total t d₁ with h | h
    · rw [← dep t ⟨ht.1.le, h⟩, planeFold_of_nonneg (hin _ _)]
    · have hd : d₁ / 2 ∈ Icc (d₁ / 3) (d₁ / 2) := ⟨by linarith, le_rfl⟩
      have h1 := momentum_eq_of_line (x := A) (w := d₁⁻¹ • (P - A)) hΓ hs T.independent
        (a := d₁ / 3) (b := d₁ / 2) (by linarith) (fun u hu m => by
          have h2 := w₁ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rcases T.cover m with h3 | h3 | h3 | h3 <;> rw [h3]
          · exact h2.1
          · exact h2.2.1
          · exact pK u ⟨by linarith [hu.1], by linarith [hu.2]⟩
          · exact h2.2.2)
        (fun u hu => dep u ⟨by linarith [hu.1], by linarith [hu.2]⟩) _ hd
      rw [fold_forward hΓ hs (grad_ne_zero T.independent k) (fun t => hin t k) (a := d₁ / 2)
        (b := t) (fun u hu m hm => by
          have h2 := w₁ u ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩
          rcases T.cover m with h3 | h3 | h3 | h3 <;> rw [h3]
          · exact h2.1
          · exact h2.2.1
          · exact absurd h3 hm
          · exact h2.2.2) t ⟨by linarith, le_rfl⟩, h1, dep _ ⟨by linarith, by linarith⟩]
      congr 1
      module
  · rcases le_total (d₁ + d₂) t with h | h
    · rw [← arr (t - L) ⟨by linarith, by linarith [ht.2]⟩, ← yper (t - L), sub_add_cancel,
        planeFold_of_nonneg (hin _ _)]
    · have hd : L - d₃ / 2 ∈ Icc (L - d₃ / 2) (L - d₃ / 3) := ⟨le_rfl, by linarith⟩
      have h1 := momentum_eq_of_line (x := A - L • (d₃⁻¹ • (A - Q)))
        (w := d₃⁻¹ • (A - Q)) hΓ hs T.independent
        (a := L - d₃ / 2) (b := L - d₃ / 3)
        (by linarith) (fun u hu m => by
          have h2 := w₂ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rcases T.cover m with h3 | h3 | h3 | h3 <;> rw [h3]
          · exact h2.1
          · exact h2.2.1
          · exact h2.2.2
          · exact pL u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (fun u hu => by
          have h2 := yper (u - L)
          rw [sub_add_cancel] at h2
          rw [h2, arr (u - L) ⟨by linarith [hu.1], by linarith [hu.2]⟩]
          module) _ hd
      have h4 := yper (-(d₃ / 2))
      rw [neg_add_eq_sub, arr (-(d₃ / 2)) ⟨by linarith, by linarith⟩] at h4
      rw [fold_backward hΓ hs (grad_ne_zero T.independent l) (fun t => hin t l) (a := t)
        (b := L - d₃ / 2) (fun u hu m hm => by
          have h2 := w₂ u ⟨by linarith [hu.1, ht.1], by linarith [hu.2]⟩
          rcases T.cover m with h3 | h3 | h3 | h3 <;> rw [h3]
          · exact h2.1
          · exact h2.2.1
          · exact h2.2.2
          · exact absurd h3 hm) (pL _ ⟨by linarith, by linarith⟩) t ⟨le_rfl, by linarith⟩, h1, h4]
      congr 1
      module

end MirrorTriangle

end HearingTetrahedra.Wave.OrbitCover
