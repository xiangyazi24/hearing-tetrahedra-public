import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedContacts
import HearingTetrahedra.Wave.OrbitCover.EdgeCorner
import HearingTetrahedra.Wave.OrbitCover.EdgeLimit
import HearingTetrahedra.Wave.OrbitCover.Holonomy
import HearingTetrahedra.Wave.OrbitCover.RetracedNeighbour

/-!
# Periodic rays near a ray along the least triangle

A periodic ray close to a ray along the least triangle is reflected once in each mirror face. If
it meets the active edge, then it traces a triangle that is not longer than the least one, so it
traces the least triangle. If it misses the active edge, then it is the axis of a screw motion
that moves the first foot by the length of the ray, and this is impossible.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- A path of speed at most one that joins two points in the least possible time is an affine
function of the time. -/
theorem side {y : Path} (hy : LipschitzWith 1 y) {a b t : ℝ} (hab : a < b)
    (h : dist (y a) (y b) = b - a) (ht : t ∈ Icc a b) :
    y t = y a + ((t - a) / (b - a)) • (y b - y a) := by
  obtain ⟨h1, h2, -⟩ := between hy ht h
  rw [segment_eq_image'] at h1
  obtain ⟨θ, hθ, h3⟩ := h1
  have h4 : 0 < b - a := sub_pos.mpr hab
  simp only at h3
  rw [← h3, dist_self_add_right, norm_smul, Real.norm_of_nonneg hθ.1, ← dist_eq_norm, dist_comm,
    h] at h2
  rw [← h3, ← h2, mul_div_cancel_right₀ _ h4.ne']

/-- A coordinate that is not negative at the ends of a side is positive at a time between them,
if it is positive at one end and the time is not the other end. -/
theorem side_pos {y : Path} (hy : LipschitzWith 1 y) {a b t : ℝ} (hab : a < b)
    (h : dist (y a) (y b) = b - a) (ht : t ∈ Icc a b) {m : Face} (ha : 0 ≤ bary v m (y a))
    (hb : 0 ≤ bary v m (y b)) (hor : 0 < bary v m (y a) ∧ t < b ∨ 0 < bary v m (y b) ∧ a < t) :
    0 < bary v m (y t) := by
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : bary v m (y t) =
      ((b - t) * bary v m (y a) + (t - a) * bary v m (y b)) / (b - a) := by
    have h3 : y t = ((b - t) / (b - a)) • y a + ((t - a) / (b - a)) • y b := by
      rw [side hy hab h ht]
      have h4 : (b - t) / (b - a) = 1 - (t - a) / (b - a) := by
        field_simp
        ring
      rw [h4]
      module
    rw [h3, bary_combination _ _ _ (by field_simp; ring)]
    ring
  rw [h2]
  apply div_pos _ h1
  have h5 : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have h6 : 0 ≤ t - a := sub_nonneg.mpr ht.1
  rcases hor with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h4) h3) (mul_nonneg h6 hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h5 ha) (mul_pos (sub_pos.mpr h4) h3)

/-- A periodic ray close to a path with a corner at a face touches a face near the corner. -/
theorem eventually_contact {y : Path} {m : Face} {c δ : ℝ} (hδ : 0 < δ)
    (h1 : 0 < bary v m (y (c - δ))) (h2 : 0 < bary v m (y (c + δ))) (h0 : bary v m (y c) = 0) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L →
      ∃ t ∈ Icc (c - δ) (c + δ), ∃ n, bary v n (z t) ≤ 0 := by
  have hc : ⟪shiftPath y c δ + shiftPath y c (-δ) - (2 : ℝ) • shiftPath y c 0, grad v m⟫ ≠ 0 := by
    have e1 : shiftPath y c δ = y (c + δ) := congrArg y (add_comm δ c)
    have e2 : shiftPath y c (-δ) = y (c - δ) := congrArg y (by ring)
    have e3 : shiftPath y c 0 = y c := congrArg y (zero_add c)
    have h3 := bary_sub v m (y (c + δ)) (y c)
    have h4 := bary_sub v m (y (c - δ)) (y c)
    rw [h0, sub_zero] at h3 h4
    have h5 : y (c + δ) + y (c - δ) - (2 : ℝ) • y c = (y (c + δ) - y c) + (y (c - δ) - y c) := by
      module
    rw [e1, e2, e3, h5, real_inner_comm, inner_add_right, ← h3, ← h4]
    positivity
  have h3 := ((continuous_shiftPath_apply c).tendsto y).eventually
    (eventually_touches (v := v) (shiftPath y c) (I := ∅) (w := grad v m)
      (fun _ h => absurd h (notMem_empty _)) hδ hc)
  filter_upwards [h3] with z hz hzr
  obtain ⟨Γ, hΓ, -, hs⟩ := periodicRay_shiftPath hzr c
  have h4 := hz Γ hΓ hs
  push Not at h4
  obtain ⟨t, ht, h5⟩ := h4
  have h6 : ¬ ∀ n ∉ (∅ : Set Face), 0 < bary v n (z (t + c)) := h5
  push Not at h6
  obtain ⟨n, -, h7⟩ := h6
  exact ⟨t + c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, n, h7⟩

/-- At a position off all faces the momentum is periodic. -/
theorem momentum_add_period {Γ : ℝ → Phase v} (hΓ : Covariant Γ L) {u : ℝ}
    (hu : ∀ m, 0 < bary v m (space (Γ u))) : momentum Γ (u + L) = momentum Γ u := by
  have h1 : piChar (lift (Γ (u + L))) = piChar (shiftLift L (lift (Γ u))) := by
    have h2 : D L (piChar (lift (Γ u))) = piChar (shiftLift L (lift (Γ u))) := rfl
    rw [piChar_lift, hΓ u, ← h2, piChar_lift]
  have h3 : Same v (lift (Γ (u + L))).val (shiftLift L (lift (Γ u))).val := Quotient.exact h1
  have h4 : space (Γ (u + L)) = space (Γ u) := by
    rw [← lift_space, ← lift_space]
    exact h3.1
  refine ext_inner_left ℝ fun w => h3.2.2.2 w fun m hm => ?_
  rw [mem_faces, lift_space, h4] at hm
  exact absurd hm (hu m).ne'

namespace MirrorTriangle

variable (T : MirrorTriangle v i j k l A B P Q κ L)

include T

/-- The two corners on the mirror faces are different points. -/
theorem corners_ne : P ≠ Q := by
  rintro rfl
  exact T.open_contacts.1.2.2.ne' T.Q_l

/-- A closed ray that turns about the active edge without meeting it and is reflected once in
each mirror face does not have the length of the least triangle. -/
theorem no_turn {z : Path} {Γ : ℝ → Phase v} (hΓ : Normalized v Γ) (hcov : Covariant Γ L)
    (hs : ∀ u, space (Γ u) = z u) {δ b c₁ c₂ : ℝ} (hδ : 0 < δ) (D : EdgeWedge v (edgeRegion v i j))
    (hf : D.foot = A) (hgi : grad v i = ‖grad v i‖ • D.b)
    (hgj : grad v j = ‖grad v j‖ • (Real.sin (dihedral v i j) • D.a -
      Real.cos (dihedral v i j) • D.b))
    (hae : ⟪D.a, D.e⟫ = 0) (hbe : ⟪D.b, D.e⟫ = 0) (hee : ⟪D.e, D.e⟫ = 1)
    (hW : ∀ t ∈ Icc (-δ) δ, z t ∈ edgeRegion v i j)
    (hang : along D.ang Γ δ = along D.ang Γ (-δ) ∧ along D.ang Γ (-δ) ≠ 0)
    (w₀ : ∀ t ∈ Icc (-δ) δ, 0 < bary v k (z t) ∧ 0 < bary v l (z t))
    (w₁ : ∀ t ∈ Icc δ b, 0 < bary v i (z t) ∧ 0 < bary v j (z t) ∧ 0 < bary v l (z t))
    (w₂ : ∀ t ∈ Icc b (L - δ), 0 < bary v i (z t) ∧ 0 < bary v j (z t) ∧ 0 < bary v k (z t))
    (hc₁ : c₁ ∈ Icc δ b) (hc₂ : c₂ ∈ Icc b (L - δ)) (h₁ : bary v k (z c₁) = 0)
    (h₂ : bary v l (z c₂) = 0) : False := by
  have hle : -δ ≤ δ := by linarith
  have b₁ : δ ≤ b := hc₁.1.trans hc₁.2
  have b₂ : b ≤ L - δ := hc₂.1.trans hc₂.2
  have hper : z (L - δ) = z (-δ) := by
    have h1 : CompressedRays.D L (Γ (-δ)) = Γ (L - δ) := by
      rw [← hcov]
      congr 1
      ring
    rw [← hs, ← hs, ← h1]
    exact Quotient.inductionOn (Γ (-δ)) fun _ => rfl
  have p₀ := w₀ δ (right_mem_Icc.mpr hle)
  have p₀' := w₀ (-δ) (left_mem_Icc.mpr hle)
  have p₁ := w₁ b (right_mem_Icc.mpr b₁)
  have p₂ := w₂ b (left_mem_Icc.mpr b₂)
  have p₂' := w₂ (L - δ) (right_mem_Icc.mpr b₂)
  rw [hper] at p₂'
  obtain ⟨m₁, m₂⟩ := mirror_passage hΓ (grad_ne_zero T.independent k) hc₁ (fun t ht n hn => by
      rw [hs]
      rcases T.cover n with h | h | h | h <;> rw [h]
      · exact (w₁ t ht).1
      · exact (w₁ t ht).2.1
      · exact absurd h hn
      · exact (w₁ t ht).2.2) (by rw [hs]; exact p₀.1) (by rw [hs]; exact p₂.2.2)
    (by rw [hs, h₁])
  obtain ⟨m₃, m₄⟩ := mirror_passage hΓ (grad_ne_zero T.independent l) hc₂ (fun t ht n hn => by
      rw [hs]
      rcases T.cover n with h | h | h | h <;> rw [h]
      · exact (w₂ t ht).1
      · exact (w₂ t ht).2.1
      · exact (w₂ t ht).2.2
      · exact absurd h hn) (by rw [hs]; exact p₁.2.2) (by rw [hs, hper]; exact p₀'.2)
    (by rw [hs, h₂])
  have m₅ : momentum Γ (L - δ) = momentum Γ (-δ) := by
    rw [← momentum_add_period hcov (u := -δ)]
    · congr 1
      ring
    · intro n
      rw [hs]
      rcases T.cover n with h | h | h | h <;> rw [h]
      · exact p₂'.1
      · exact p₂'.2.1
      · exact p₂'.2.2
      · exact p₀'.2
  rw [m₅, m₁] at m₃
  rw [hs, hs, hper, m₁] at m₄
  rw [hs, hs] at m₂
  rw [m₂] at m₄
  obtain ⟨f, -, -⟩ := D.passage_path hΓ hs hδ hW
  obtain ⟨-, r₁, e₁, g₁, -⟩ := f δ (right_mem_Icc.mpr hle)
  obtain ⟨R, r₂, e₂, g₂, K⟩ := f (-δ) (left_mem_Icc.mpr hle)
  change ⟪momentum Γ δ, D.e⟫ = _ at e₁
  change ⟪momentum Γ (-δ), D.e⟫ = _ at e₂
  have eang (t : ℝ) : along D.ang Γ t = ⟪z t - D.foot, D.a⟫ * ⟪momentum Γ t, D.b⟫ -
      ⟪z t - D.foot, D.b⟫ * ⟪momentum Γ t, D.a⟫ := by
    rw [along, EdgeWedge.ang, lift_space, hs, momentum]
  have erad (t : ℝ) : along D.radial Γ t = ⟪z t - D.foot, D.a⟫ * ⟪momentum Γ t, D.a⟫ +
      ⟪z t - D.foot, D.b⟫ * ⟪momentum Γ t, D.b⟫ := by
    rw [along, EdgeWedge.radial, lift_space, hs, momentum]
  rw [erad] at r₁ r₂
  rw [eang, eang] at hang
  rw [eang] at K
  have hnorm := D.norm_sq (momentum Γ (-δ))
  rw [norm_momentum hΓ, one_pow, e₂] at hnorm
  have hpos : 0 < D.distSq (z (-δ)) := by
    apply D.distSq_pos' _ (hW _ (left_mem_Icc.mpr hle))
    rw [← hs, ← lift_space]
    exact (lift (Γ _)).property.1
  set π₀ := ⟪(lift (Γ 0)).val.2.1, D.e⟫
  have hcurv : D.curvature δ z = 1 - π₀ ^ 2 := by
    apply mul_left_cancel₀ hpos.ne'
    have h1 : D.distSq (z (-δ)) * (1 - π₀ ^ 2) =
        (⟪z (-δ) - D.foot, D.a⟫ * ⟪momentum Γ (-δ), D.b⟫ -
          ⟪z (-δ) - D.foot, D.b⟫ * ⟪momentum Γ (-δ), D.a⟫) ^ 2 +
        (⟪z (-δ) - D.foot, D.a⟫ * ⟪momentum Γ (-δ), D.a⟫ +
          ⟪z (-δ) - D.foot, D.b⟫ * ⟪momentum Γ (-δ), D.b⟫) ^ 2 := by
      rw [EdgeWedge.distSq]
      linear_combination (⟪z (-δ) - D.foot, D.a⟫ ^ 2 + ⟪z (-δ) - D.foot, D.b⟫ ^ 2) * hnorm
    rw [h1, K, r₂, R, EdgeWedge.momentumSq]
    ring
  refine D.no_screw T.independent (k := k) (l := l) (L := L) (δ := δ) (s := b - δ)
    (r := L - δ - b) (u := z (-δ)) (p := momentum Γ (-δ)) (U := z δ) (q := momentum Γ δ)
    (by rw [real_inner_comm, hae]) (by rw [real_inner_comm, hbe]) hee T.gram_pos ?_
    (by rw [hf, T.size]) (norm_momentum hΓ _) (by ring) ?_ (e₁.trans e₂.symm) ?_ hang.1 hang.2
    m₃ m₄
  · rintro ⟨h3, h4⟩
    have h5 : A + D.e = A := by
      apply eq_of_bary T.independent
      intro m
      have h6 := bary_sub v m (A + D.e) A
      rw [add_sub_cancel_left] at h6
      have h7 : ⟪grad v m, D.e⟫ = 0 := by
        rcases T.cover m with h | h | h | h <;> rw [h]
        · rw [hgi, real_inner_smul_left, hbe, mul_zero]
        · rw [hgj, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
            real_inner_smul_left, hae, hbe]
          ring
        · exact h3
        · exact h4
      linarith
    rw [add_eq_left.mp h5, inner_zero_left] at hee
    exact zero_ne_one hee
  · rw [D.inner_eq, D.inner_eq (z (-δ) - D.foot), r₁, r₂, g₁, g₂, e₁, e₂, hcurv]
    ring
  · rw [g₁, g₂, e₂]
    ring

/-- Periodic rays close to a ray along the least triangle visit its corners in the same
order. -/
theorem eventually_visits (hreg : RegularAngle v i j A B) {y : Path} (hy : PeriodicRay v L y)
    (hA : y 0 = A) (hP : y (dist A P) = P) (hQ : y (dist A P + dist P Q) = Q) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → OrderedVisits z L (A, P, Q) := by
  have hlip := lipschitz_of_periodicRay hy
  have yper := PeriodicRay.periodic hy
  obtain ⟨⟨Pi, Pj, Pl⟩, Qi, Qj, Qk⟩ := T.open_contacts
  have hsum := T.perimeter
  have pos₁ : 0 < dist A P := dist_pos.mpr fun h => T.A_k.ne' (h ▸ T.P_k)
  have pos₂ : 0 < dist P Q := dist_pos.mpr T.corners_ne
  have pos₃ : 0 < dist Q A := dist_pos.mpr fun h => T.A_l.ne' (h ▸ T.Q_l)
  have hdQ : dist A Q = dist Q A := dist_comm A Q
  set d₁ := dist A P with hd₁
  set d₂ := dist P Q with hd₂
  set d₃ := dist Q A with hd₃
  have hL : y L = A := by
    have h1 := yper 0
    rwa [zero_add, hA] at h1
  have hQ' : y (-d₃) = Q := by
    rw [← yper (-d₃), ← hQ]
    congr 1
    linarith
  have s₁ : dist (y 0) (y d₁) = d₁ - 0 := by rw [hA, hP, sub_zero]
  have s₂ : dist (y d₁) (y (d₁ + d₂)) = d₁ + d₂ - d₁ := by rw [hP, hQ, add_sub_cancel_left]
  have s₃ : dist (y (-d₃)) (y 0) = 0 - -d₃ := by rw [hA, hQ', sub_neg_eq_add, zero_add]
  have s₄ : dist (y (d₁ + d₂)) (y L) = L - (d₁ + d₂) := by rw [hQ, hL]; linarith
  obtain ⟨δ, hδ, hδ₁, hδ₃⟩ : ∃ δ, 0 < δ ∧ δ < d₁ ∧ δ < d₃ :=
    ⟨min d₁ d₃ / 2, half_pos (lt_min pos₁ pos₃),
      (half_lt_self (lt_min pos₁ pos₃)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min pos₁ pos₃)).trans_le (min_le_right _ _)⟩
  have hle : -δ ≤ δ := by linarith
  let b : ℝ := d₁ + d₂ / 2
  have hb₁ : d₁ < b := by simp only [b]; linarith
  have hb₂ : b < d₁ + d₂ := by simp only [b]; linarith
  have hin (u : ℝ) : Inside v (y u) := by
    obtain ⟨Γ, -, -, hs⟩ := hy
    rw [← hs, ← lift_space]
    exact (lift (Γ u)).property.1
  have window₀ (t : ℝ) (ht : t ∈ Icc (-δ) δ) : 0 < bary v k (y t) ∧ 0 < bary v l (y t) := by
    rcases le_total 0 t with h | h
    · have ht' : t ∈ Icc 0 d₁ := ⟨h, by linarith [ht.2]⟩
      have h1 (m : Face) (hm : 0 < bary v m A) : 0 < bary v m (y t) :=
        side_pos hlip pos₁ s₁ ht' (hin _ m) (hin _ m)
          (Or.inl ⟨by rw [hA]; exact hm, by linarith [ht.2]⟩)
      exact ⟨h1 k T.A_k, h1 l T.A_l⟩
    · have ht' : t ∈ Icc (-d₃) 0 := ⟨by linarith [ht.1], h⟩
      have h1 (m : Face) (hm : 0 < bary v m A) : 0 < bary v m (y t) :=
        side_pos hlip (by linarith) s₃ ht' (hin _ m) (hin _ m)
          (Or.inr ⟨by rw [hA]; exact hm, by linarith [ht.1]⟩)
      exact ⟨h1 k T.A_k, h1 l T.A_l⟩
  have window₁ (t : ℝ) (ht : t ∈ Icc δ b) :
      0 < bary v i (y t) ∧ 0 < bary v j (y t) ∧ 0 < bary v l (y t) := by
    have h1 (m : Face) (hm : 0 < bary v m P) : 0 < bary v m (y t) := by
      rcases le_total t d₁ with h | h
      · exact side_pos hlip pos₁ s₁ ⟨by linarith [ht.1], h⟩ (hin _ m) (hin _ m)
          (Or.inr ⟨by rw [hP]; exact hm, by linarith [ht.1]⟩)
      · exact side_pos hlip (by linarith) s₂ ⟨h, by linarith [ht.2]⟩ (hin _ m) (hin _ m)
          (Or.inl ⟨by rw [hP]; exact hm, by linarith [ht.2]⟩)
    exact ⟨h1 i Pi, h1 j Pj, h1 l Pl⟩
  have window₂ (t : ℝ) (ht : t ∈ Icc b (L - δ)) :
      0 < bary v i (y t) ∧ 0 < bary v j (y t) ∧ 0 < bary v k (y t) := by
    have h1 (m : Face) (hm : 0 < bary v m Q) : 0 < bary v m (y t) := by
      rcases le_total t (d₁ + d₂) with h | h
      · exact side_pos hlip (by linarith) s₂ ⟨by linarith [ht.1], h⟩ (hin _ m) (hin _ m)
          (Or.inr ⟨by rw [hQ]; exact hm, by linarith [ht.1]⟩)
      · exact side_pos hlip (by linarith) s₄ ⟨h, by linarith [ht.2]⟩ (hin _ m) (hin _ m)
          (Or.inl ⟨by rw [hQ]; exact hm, by linarith [ht.2]⟩)
    exact ⟨h1 i Qi, h1 j Qj, h1 k Qk⟩
  have hbar (m : Face) : IsOpen {x : Point | 0 < bary v m x} :=
    isOpen_lt continuous_const (continuous_bary m)
  have ev₀ := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc
    ((hbar k).inter (hbar l)) window₀
  have ev₁ := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc
    ((hbar i).inter ((hbar j).inter (hbar l))) window₁
  have ev₂ := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc
    ((hbar i).inter ((hbar j).inter (hbar k))) window₂
  obtain ⟨ε₁, hε₁, ε₁a, ε₁b⟩ : ∃ ε, 0 < ε ∧ δ ≤ d₁ - ε ∧ d₁ + ε ≤ b :=
    ⟨min (d₁ - δ) (b - d₁), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (d₁ - δ) (b - d₁)], by linarith [min_le_right (d₁ - δ) (b - d₁)]⟩
  obtain ⟨ε₂, hε₂, ε₂a, ε₂b⟩ : ∃ ε, 0 < ε ∧ b ≤ d₁ + d₂ - ε ∧ d₁ + d₂ + ε ≤ L - δ :=
    ⟨min (d₁ + d₂ - b) (d₃ - δ), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (d₁ + d₂ - b) (d₃ - δ)],
      by linarith [min_le_right (d₁ + d₂ - b) (d₃ - δ)]⟩
  have touch₁ := eventually_contact (v := v) (L := L) (y := y) (m := k) (c := d₁) hε₁
    (side_pos hlip pos₁ s₁ ⟨by linarith, by linarith⟩ (hin _ k) (hin _ k)
      (Or.inl ⟨by rw [hA]; exact T.A_k, by linarith⟩))
    (side_pos hlip (by linarith) s₂ ⟨by linarith, by linarith⟩ (hin _ k) (hin _ k)
      (Or.inr ⟨by rw [hQ]; exact Qk, by linarith⟩)) (by rw [hP, T.P_k])
  have touch₂ := eventually_contact (v := v) (L := L) (y := y) (m := l) (c := d₁ + d₂) hε₂
    (side_pos hlip (by linarith) s₂ ⟨by linarith, by linarith⟩ (hin _ l) (hin _ l)
      (Or.inl ⟨by rw [hP]; exact Pl, by linarith⟩))
    (side_pos hlip (by linarith) s₄ ⟨by linarith, by linarith⟩ (hin _ l) (hin _ l)
      (Or.inr ⟨by rw [hL]; exact T.A_l, by linarith⟩)) (by rw [hQ, T.Q_l])
  obtain ⟨D, hf, hν, hgi, hgj, ni, nj, hα, haa, hbb, hab, hae, hbe, hee⟩ :=
    exists_edgeWedge T.independent T.ne_ij T.A_i T.A_j
  have hM : y δ - A = δ • ((dist A P)⁻¹ • (P - A)) := by
    rw [side hlip pos₁ s₁ ⟨hδ.le, hδ₁.le⟩, hA, hP, sub_zero, sub_zero, add_sub_cancel_left,
      smul_smul, div_eq_mul_inv]
  have hN : y (-δ) - A = δ • ((dist A Q)⁻¹ • (Q - A)) := by
    rw [side hlip (by linarith) s₃ ⟨by linarith, by linarith⟩, hA, hQ', hdQ, smul_smul]
    have h1 : (-δ - -d₃) / (0 - -d₃) = 1 - δ * d₃⁻¹ := by
      have h0 : d₃ ≠ 0 := pos₃.ne'
      rw [zero_sub, neg_neg]
      field_simp
      ring
    rw [h1]
    module
  have pδ := window₁ δ ⟨le_rfl, by linarith⟩
  have pδ' := window₂ (L - δ) ⟨by linarith, le_rfl⟩
  have hper : y (L - δ) = y (-δ) := by
    rw [← yper (-δ)]
    congr 1
    ring
  rw [hper] at pδ'
  have region (x : Point) (h1 : 0 < bary v i x) (h2 : 0 < bary v k x) (h3 : 0 < bary v l x) :
      x ∈ edgeRegion v i j := by
    refine ⟨Or.inl h1, fun m hi hj => ?_⟩
    rcases T.cover m with h | h | h | h
    · exact absurd h hi
    · exact absurd h hj
    · rw [h]; exact h2
    · rw [h]; exact h3
  obtain ⟨c₁, c₂, c₃⟩ := T.corner hreg D hf hν hgi hgj ni nj hα haa hbb hab hae hbe hδ hM hN
    (hin _) (hin _) pδ.1
  have wδ := window₀ δ (right_mem_Icc.mpr hle)
  have wδ' := window₀ (-δ) (left_mem_Icc.mpr hle)
  have sense := D.eventually_same_sense y hδ c₁
    (by rw [hA, EdgeWedge.distSq, hf, sub_self, inner_zero_left, inner_zero_left]; ring) c₂ rfl
    (hin _) (hin _) (region _ pδ'.1 wδ'.1 wδ'.2) (region _ pδ.1 wδ.1 wδ.2) c₃
  filter_upwards [ev₀, ev₁, ev₂, touch₁, touch₂, sense] with z z₀ z₁ z₂ z₃ z₄ z₅ hz
  have zlip := lipschitz_of_periodicRay hz
  have zper := PeriodicRay.periodic hz
  have zin (u : ℝ) (m : Face) : 0 ≤ bary v m (z u) := by
    obtain ⟨Γ, -, -, hs⟩ := hz
    rw [← hs, ← lift_space]
    exact (lift (Γ u)).property.1 m
  obtain ⟨t₁, ht₁, n₁, e₁⟩ := z₃ hz
  obtain ⟨t₂, ht₂, n₂, e₂⟩ := z₄ hz
  have ht₁' : t₁ ∈ Icc δ b := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have ht₂' : t₂ ∈ Icc b (L - δ) := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have k₁ : bary v k (z t₁) = 0 := by
    have h1 := z₁ ht₁'
    rcases T.cover n₁ with h | h | h | h <;> rw [h] at e₁
    · exact absurd h1.1 (not_lt.mpr e₁)
    · exact absurd h1.2.1 (not_lt.mpr e₁)
    · exact le_antisymm e₁ (zin _ _)
    · exact absurd h1.2.2 (not_lt.mpr e₁)
  have k₂ : bary v l (z t₂) = 0 := by
    have h1 := z₂ ht₂'
    rcases T.cover n₂ with h | h | h | h <;> rw [h] at e₂
    · exact absurd h1.1 (not_lt.mpr e₂)
    · exact absurd h1.2.1 (not_lt.mpr e₂)
    · exact absurd h1.2.2 (not_lt.mpr e₂)
    · exact le_antisymm e₂ (zin _ _)
  by_cases hW : ∀ t ∈ Icc (-δ) δ, z t ∈ edgeRegion v i j
  · obtain ⟨Γ, hΓ, hcov, hs⟩ := hz
    exact (T.no_turn hΓ hcov hs hδ D hf hgi hgj hae hbe hee hW (z₅ Γ hΓ hs hW)
      (fun t ht => z₀ ht) (fun t ht => z₁ ht) (fun t ht => z₂ ht) ht₁' ht₂' k₁ k₂).elim
  · push Not at hW
    obtain ⟨t₀, ht₀, h1⟩ := hW
    have h2 : ¬(0 < bary v i (z t₀) ∨ 0 < bary v j (z t₀)) := by
      intro h
      refine h1 ⟨h, fun m hi hj => ?_⟩
      rcases T.cover m with h3 | h3 | h3 | h3
      · exact absurd h3 hi
      · exact absurd h3 hj
      · rw [h3]; exact (z₀ ht₀).1
      · rw [h3]; exact (z₀ ht₀).2
    push Not at h2
    have o₁ : t₀ ≤ t₁ := ht₀.2.trans ht₁'.1
    have o₂ : t₁ ≤ t₂ := ht₁'.2.trans ht₂'.1
    have o₃ : t₂ ≤ t₀ + L := by linarith [ht₀.1, ht₂'.2]
    have hd (a b : ℝ) (h : a ≤ b) : dist (z a) (z b) ≤ b - a := by
      have h1 := zlip.dist_le_mul a b
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        at h1
    have h3 := hd _ _ o₁
    have h4 := hd _ _ o₂
    have h5 := hd _ _ o₃
    rw [zper t₀] at h5
    obtain ⟨x₁, x₂, x₃⟩ := T.triangle (le_antisymm h2.1 (zin _ _)) (le_antisymm h2.2 (zin _ _))
      k₁ k₂ (by linarith)
    exact ⟨t₀, t₁, t₂, o₁, o₂, o₃, x₁, x₂, x₃⟩

end MirrorTriangle

end HearingTetrahedra.Wave.OrbitCover
