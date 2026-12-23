import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustHinge
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustWedge

/-!
# Rays close to a tied end of the family

Tied ends. The end of the family at a width tie is the common perpendicular of the active edge
and the opposite edge. A closed ray of length two close to it meets the active edge near time
zero, and then it is this perpendicular, or it passes around the edge. In the second case it
touches the base only once near time zero. Two base contacts would have a contact with the other
active face between them, and the angles swept around the edge would have a sum of at least `π`.
So the ray has one open base contact in each period and belongs to the family.
-/

noncomputable section

open Filter Set InnerProductGeometry
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point}

/-- After a contact point a path is straight as long as it touches only faces through this
point. -/
theorem RayLaws.segment {L : ℝ} {y : Path} (h : RayLaws v L y) {I : Set Face} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hI : ∀ k ∈ I, bary v k (y c) = 0)
    (hoff : ∀ t ∈ Ioo a b, y t ∈ offFaces v I) {e t : ℝ} (he : e ∈ Icc a b) (ht : t ∈ Icc a b)
    (hsign : 0 ≤ (t - c) * (e - c)) {m : Face} (hm : m ∈ I) :
    (e - c) * bary v m (y t) = (t - c) * bary v m (y e) := by
  have h1 := h.dist_contact hc hI hoff t ht
  have h2 := h.dist_contact hc hI hoff e he
  have h3 : ‖(y t - y c) - (y e - y c)‖ ^ 2 ≤ (t - e) ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← sq_abs (t - e)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.speed t e) 2
  rw [norm_sub_sq_real, h1, h2] at h3
  have h4 : ‖(e - c) • (y t - y c) - (t - c) • (y e - y c)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, h1, h2, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h5 : (t - c) * (e - c) * ((t - c) * (e - c)) ≤
        (t - c) * (e - c) * ⟪y t - y c, y e - y c⟫ :=
      mul_le_mul_of_nonneg_left (by linarith) hsign
    linarith
  have h5 : (e - c) • (y t - y c) - (t - c) • (y e - y c) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h4 (sq_nonneg _)))
  have h6 := congrArg (fun x : Point => ⟪grad v m, x⟫) (sub_eq_zero.mp h5)
  simp only [real_inner_smul_right, ← bary_sub, hI m hm, sub_zero] at h6
  exact h6

/-- The directions of the base and of the side face at a tie, seen from the active edge, and the
direction of the tied end: twice the angle of the wedge and twice the angle between this direction
and the base have a sum larger than `π`. -/
theorem pi_lt_wedge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n K : E} {X : ℝ}
    (hX0 : 0 < X) (hX : X < 1 / 2) (hn : ⟪n, n⟫ = 1) (hnK : ⟪n, K⟫ = X) (hK : ⟪K, K⟫ = 2 * X) :
    Real.pi < angle (K - n) (K - X • n) + angle (K - X • n) ((1 / 2 : ℝ) • K - n) +
      angle ((1 / 2 : ℝ) • K - n) (K - X • n) + angle (K - X • n) (K - n) := by
  have hKn : ⟪K, n⟫ = X := by rw [real_inner_comm, hnK]
  have a1 : ⟪K - n, K - n⟫ = 1 := by
    simp only [inner_sub_left, inner_sub_right, hn, hnK, hKn, hK]
    ring
  have a2 : ⟪K - X • n, K - X • n⟫ = X * (2 - X) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hn, hnK, hKn, hK]
    ring
  have a3 : ⟪(1 / 2 : ℝ) • K - n, (1 / 2 : ℝ) • K - n⟫ = (2 - X) / 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hn, hnK, hKn, hK]
    ring
  have a4 : ⟪K - n, K - X • n⟫ = X * (2 - X) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, hn, hnK, hKn, hK]
    ring
  have a5 : ⟪K - X • n, (1 / 2 : ℝ) • K - n⟫ = X * (2 - X) / 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hn, hnK, hKn, hK]
    ring
  have hcos (x z : E) : Real.cos (angle x z) ^ 2 * (⟪x, x⟫ * ⟪z, z⟫) = ⟪x, z⟫ ^ 2 := by
    rw [← cos_angle_mul_norm_mul_norm x z, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have b1 := hcos (K - n) (K - X • n)
  have b2 := hcos (K - X • n) ((1 / 2 : ℝ) • K - n)
  rw [a1, a2, a4] at b1
  rw [a2, a3, a5] at b2
  rw [angle_comm ((1 / 2 : ℝ) • K - n) (K - X • n), angle_comm (K - X • n) (K - n)]
  set θ := angle (K - n) (K - X • n) with hθ
  set α := angle (K - X • n) ((1 / 2 : ℝ) • K - n) with hα
  have hP : 0 < X * (2 - X) := mul_pos hX0 (by linarith)
  have c1 : Real.cos θ ^ 2 = X * (2 - X) := mul_right_cancel₀ hP.ne' (by linarith)
  have c2 : Real.cos α ^ 2 = X / 2 := by
    refine mul_right_cancel₀ (b := X * (2 - X) * ((2 - X) / 2)) ?_ (by rw [b2]; ring)
    exact (mul_pos hP (by linarith)).ne'
  by_contra! hle
  have h1 : θ ≤ Real.pi / 2 - α := by linarith
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  have hα0 : 0 ≤ α := angle_nonneg _ _
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_two_sub] at h2
  have h3 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (angle_le_pi _ _)
  have h4 := pow_le_pow_left₀ h3 h2 2
  rw [c1, Real.sin_sq, c2] at h4
  nlinarith

namespace ProductChart

variable (G : ProductGeometry v)

/-- The direction of the active edge. -/
theorem exists_edge : ∃ u : Point, ⟪u, u⟫ = 1 ∧ ⟪altitudeBaseNormal v, u⟫ = 0 ∧
    ⟪altitudeNormals v G.k, u⟫ = 0 ∧ ∀ x : Point, ⟪x, altitudeBaseNormal v⟫ = 0 →
      ⟪x, altitudeNormals v G.k⟫ = 0 → ⟪x, u⟫ = 0 → x = 0 := by
  have hs := G.scale_pos
  have hF := coneForm G
  have hk0 : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_k]
  have hkd : ⟪altitudeNormals v G.k, dualJ G⟫ = 0 := by
    rw [inner_dualJ, inner_kj, inner_kk]
    ring
  set e : Point := G.scale • dualJ G - G.axis with he
  have e1 : ⟪altitudeBaseNormal v, e⟫ = 0 := by
    rw [he, inner_sub_right, real_inner_smul_right, inner_n_dualJ, inner_na, mul_one, sub_self]
  have e2 : ⟪altitudeNormals v G.k, e⟫ = 0 := by
    rw [he, inner_sub_right, real_inner_smul_right, hkd, hk0, mul_zero, sub_self]
  have e3 (x : Point) (h1 : ⟪x, altitudeBaseNormal v⟫ = 0) (h2 : ⟪x, altitudeNormals v G.k⟫ = 0)
      (h3 : ⟪x, e⟫ = 0) : x = 0 := by
    rw [G.base_decomposition, inner_add_right, inner_add_right, real_inner_smul_right, h2] at h1
    rw [he, inner_sub_right, real_inner_smul_right, inner_dualJ, h2] at h3
    have hg := gram_pos G
    have hy : 0 < sqK G := by linarith [hF.guard_y, hF.X_pos]
    have h4 : ⟪x, altitudeNormals v G.j⟫ * (1 + G.scale ^ 2 * sqK G / gram G) = 0 := by
      linear_combination h1 + G.scale * h3
    have h5 := (mul_eq_zero.mp h4).resolve_right (by positivity)
    have h6 : ⟪x, G.axis⟫ = 0 := by
      rw [h5] at h1
      have h7 : G.scale * ⟪x, G.axis⟫ = 0 := by linarith
      exact (mul_eq_zero.mp h7).resolve_left hs.ne'
    apply ext_heights G
    · rw [h5, inner_zero_left]
    · rw [h2, inner_zero_left]
    · rw [h6, inner_zero_left]
  have e4 : e ≠ 0 := by
    intro h
    have h1 : ⟪G.axis, e⟫ = -1 := by
      rw [he, inner_sub_right, real_inner_smul_right, (inner_axis_dual G).1,
        real_inner_self_eq_norm_sq, G.norm_axis]
      norm_num
    rw [h, inner_zero_right] at h1
    norm_num at h1
  have e5 : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr e4
  refine ⟨‖e‖⁻¹ • e, ?_, ?_, ?_, fun x h1 h2 h3 => e3 x h1 h2 ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  · rw [real_inner_smul_right, e1, mul_zero]
  · rw [real_inner_smul_right, e2, mul_zero]
  · rw [real_inner_smul_right] at h3
    exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero e5)

/-- The displacement from the line through `P` with unit direction `u`, orthogonal to it. -/
def fromEdge (P u x : Point) : Point := (x - P) - ⟪x - P, u⟫ • u

section fromEdge

variable {P u : Point}

/-- The displacement depends continuously on the point. -/
theorem continuous_fromEdge : Continuous (fromEdge P u) := by
  unfold fromEdge
  fun_prop

/-- The component along a vector orthogonal to the edge. -/
theorem inner_fromEdge {e : Point} (he : ⟪e, u⟫ = 0) (x : Point) :
    ⟪fromEdge P u x, e⟫ = ⟪x - P, e⟫ := by
  rw [fromEdge, inner_sub_left, real_inner_smul_left, real_inner_comm e u, he, mul_zero,
    sub_zero]

/-- The displacement is orthogonal to the edge. -/
theorem inner_fromEdge_self (hu : ⟪u, u⟫ = 1) (x : Point) : ⟪fromEdge P u x, u⟫ = 0 := by
  rw [fromEdge, inner_sub_left, real_inner_smul_left, hu, mul_one, sub_self]

/-- The squared length of the displacement. -/
theorem norm_fromEdge (hu : ⟪u, u⟫ = 1) (x : Point) :
    ‖fromEdge P u x‖ ^ 2 = ‖x - P‖ ^ 2 - ⟪x - P, u⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fromEdge, inner_sub_right, real_inner_smul_right,
    ← fromEdge, inner_fromEdge_self hu, fromEdge, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (x - P) u]
  ring

/-- The difference of two displacements. -/
theorem norm_fromEdge_sub (hu : ⟪u, u⟫ = 1) (x z : Point) :
    ‖fromEdge P u x - fromEdge P u z‖ ^ 2 = ‖x - z‖ ^ 2 - ⟪x - z, u⟫ ^ 2 := by
  have h : fromEdge P u x - fromEdge P u z = fromEdge z u x := by
    simp only [fromEdge, inner_sub_left]
    module
  rw [h, norm_fromEdge hu]

/-- Scaled displacements along vectors orthogonal to the edge. -/
theorem fromEdge_of_orthogonal {e x : Point} (he : ⟪e, u⟫ = 0) (hx : x - P = e) :
    fromEdge P u x = e := by
  rw [fromEdge, hx, he, zero_smul, sub_zero]

end fromEdge

/-- Around the edge between two active faces, a ray that does not meet the edge touches the base
at most once in a short interval. -/
theorem not_two_contacts {y : Path} {L δ X : ℝ} (h : RayLaws v L y) (hδ : 0 < δ) {m : Face}
    {P u : Point} (hP0 : bary v 0 P = 0) (hPm : bary v m P = 0)
    (hu : ⟪u, u⟫ = 1) (hnu : ⟪altitudeBaseNormal v, u⟫ = 0) (hKu : ⟪grad v m, u⟫ = 0)
    (hext : ∀ x : Point, ⟪x, altitudeBaseNormal v⟫ = 0 → ⟪x, grad v m⟫ = 0 → ⟪x, u⟫ = 0 → x = 0)
    (hX0 : 0 < X) (hX : X < 1 / 2) (hn : ⟪altitudeBaseNormal v, altitudeBaseNormal v⟫ = 1)
    (hnK : ⟪altitudeBaseNormal v, grad v m⟫ = X) (hK : ⟪grad v m, grad v m⟫ = 2 * X)
    (hoff : ∀ t ∈ Icc (-δ) δ, ∀ k, k ≠ 0 → k ≠ m → 0 < bary v k (y t))
    (hr1 : ‖fromEdge P u (y 0)‖ ^ 2 < ‖fromEdge P u (y δ)‖ ^ 2)
    (hr2 : ‖fromEdge P u (y 0)‖ ^ 2 < ‖fromEdge P u (y (-δ))‖ ^ 2)
    (hangle : Real.pi < angle (fromEdge P u (y (-δ))) (grad v m - X • altitudeBaseNormal v) +
      angle (grad v m - X • altitudeBaseNormal v) ((1 / 2 : ℝ) • grad v m - altitudeBaseNormal v) +
      angle ((1 / 2 : ℝ) • grad v m - altitudeBaseNormal v) (grad v m - X • altitudeBaseNormal v) +
      angle (grad v m - X • altitudeBaseNormal v) (fromEdge P u (y δ)))
    (hedge : ∀ t ∈ Ioo (-δ) δ, ¬(bary v 0 (y t) = 0 ∧ bary v m (y t) = 0)) {T₁ T₃ : ℝ}
    (h1 : -δ < T₁) (h13 : T₁ < T₃) (h3 : T₃ < δ) (hT1 : bary v 0 (y T₁) = 0)
    (hT3 : bary v 0 (y T₃) = 0) : False := by
  set n := altitudeBaseNormal v with hndef
  set K := grad v m with hKdef
  have hKn : ⟪K, n⟫ = X := by rw [real_inner_comm, hnK]
  have hb0 (x : Point) : bary v 0 x = -⟪x - P, n⟫ := by
    have g1 := bary_sub (v := v) 0 x P
    rw [hP0, sub_zero] at g1
    rw [g1, hndef, altitudeBaseNormal, inner_neg_right, neg_neg, real_inner_comm]
  have hbm (x : Point) : bary v m x = ⟪x - P, K⟫ := by
    have g1 := bary_sub (v := v) m x P
    rw [hPm, sub_zero] at g1
    rw [g1, real_inner_comm]
  have hBu : ⟪K - X • n, u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hKu, hnu, mul_zero, sub_self]
  have p1 : ⟪K - X • n, n⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hKn, hn]
    ring
  have p2 : ⟪K - X • n, K⟫ = X * (2 - X) := by
    rw [inner_sub_left, real_inner_smul_left, hnK, hK]
    ring
  have p3 : ⟪(1 / 2 : ℝ) • K - n, n⟫ = -(1 - X / 2) := by
    rw [inner_sub_left, real_inner_smul_left, hKn, hn]
    ring
  have p4 : ⟪(1 / 2 : ℝ) • K - n, K⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hnK, hK]
    ring
  have onBase (x : Point) (x0 : bary v 0 x = 0) (xm : 0 < bary v m x) :
      ∃ l : ℝ, 0 < l ∧ fromEdge P u x = l • (K - X • n) := by
    have hd : 0 < X * (2 - X) := mul_pos hX0 (by linarith)
    refine ⟨bary v m x / (X * (2 - X)), div_pos xm hd, sub_eq_zero.mp (hext _ ?_ ?_ ?_)⟩
    · rw [inner_sub_left, inner_fromEdge hnu, real_inner_smul_left, p1]
      rw [hb0] at x0
      linarith
    · rw [inner_sub_left, inner_fromEdge hKu, real_inner_smul_left, p2, ← hbm,
        div_mul_cancel₀ _ hd.ne', sub_self]
    · rw [inner_sub_left, inner_fromEdge_self hu, real_inner_smul_left, hBu, mul_zero, sub_self]
  have onSide (x : Point) (x0 : 0 < bary v 0 x) (xm : bary v m x = 0) :
      ∃ l : ℝ, 0 < l ∧ fromEdge P u x = l • ((1 / 2 : ℝ) • K - n) := by
    have hd : 0 < 1 - X / 2 := by linarith
    refine ⟨bary v 0 x / (1 - X / 2), div_pos x0 hd, sub_eq_zero.mp (hext _ ?_ ?_ ?_)⟩
    · rw [inner_sub_left, inner_fromEdge hnu, real_inner_smul_left, p3, mul_neg,
        div_mul_cancel₀ _ hd.ne', hb0]
      ring
    · rw [inner_sub_left, inner_fromEdge hKu, real_inner_smul_left, p4, ← hbm, xm,
        mul_zero, sub_self]
    · rw [inner_sub_left, inner_fromEdge_self hu, real_inner_smul_left, inner_sub_left,
        real_inner_smul_left, hKu, hnu]
      ring
  have hoff' : ∀ t ∈ Ioo (-δ) δ, y t ∈ offFaces v {0, m} := fun t ht k hk =>
    hoff t (Ioo_subset_Icc_self ht) k (fun h => hk (Or.inl h)) fun h => hk (Or.inr h)
  obtain ⟨c₁, p, w1⟩ := h.affine {0, m} u (fun k hk => by
    rcases hk with rfl | hk
    · rw [hndef, altitudeBaseNormal, inner_neg_left] at hnu
      linarith
    · rw [mem_singleton_iff.mp hk]
      exact hKu) (-δ) δ (by linarith) hoff'
  obtain ⟨c₂, p₂, w2⟩ := h.radial {0, m} P (fun k hk => by
    rcases hk with rfl | hk
    · exact hP0
    · rw [mem_singleton_iff.mp hk]
      exact hPm) (-δ) δ (by linarith) hoff'
  set κ := 1 - p ^ 2 with hκ
  set B := p₂ - 2 * p * (c₁ - ⟪P, u⟫) with hB
  set C := c₂ - (c₁ - ⟪P, u⟫) ^ 2 with hC
  have hrad (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      ‖fromEdge P u (y t)‖ ^ 2 = C + B * t + κ * t ^ 2 := by
    rw [norm_fromEdge hu, w2 t ht, inner_sub_left, w1 t ht, hκ, hB, hC]
    ring
  rw [hrad 0 ⟨by linarith, hδ.le⟩, hrad δ ⟨by linarith, le_rfl⟩] at hr1
  rw [hrad 0 ⟨by linarith, hδ.le⟩, hrad (-δ) ⟨le_rfl, by linarith⟩] at hr2
  have hκ0 : 0 < κ := by
    have g1 : 0 < κ * δ ^ 2 := by linarith
    exact (mul_pos_iff_of_pos_right (by positivity)).mp g1
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, B = -2 * κ * t₁ := ⟨-B / (2 * κ), by field_simp⟩
  have ht1 : t₁ ∈ Ioo (-δ) δ := by
    have g1 : 0 < κ * δ * (δ - 2 * t₁) := by
      rw [ht₁] at hr1
      linarith
    have g2 : 0 < κ * δ * (δ + 2 * t₁) := by
      rw [ht₁] at hr2
      linarith
    have g3 := (mul_pos_iff_of_pos_left (mul_pos hκ0 hδ)).mp g1
    have g4 := (mul_pos_iff_of_pos_left (mul_pos hκ0 hδ)).mp g2
    constructor <;> linarith
  set μ := ‖fromEdge P u (y t₁)‖ ^ 2 with hμdef
  have hμ : 0 < μ := by
    refine lt_of_le_of_ne (sq_nonneg _) fun g1 => hedge t₁ ht1 ?_
    have g2 : fromEdge P u (y t₁) = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp g1.symm)
    constructor
    · rw [hb0, ← inner_fromEdge hnu, g2, inner_zero_left, neg_zero]
    · rw [hbm, ← inner_fromEdge hKu, g2, inner_zero_left]
  have hμC : μ = C - κ * t₁ ^ 2 := by
    rw [hμdef, hrad t₁ (Ioo_subset_Icc_self ht1), ht₁]
    ring
  have hq2 : μ * √(κ / μ) ^ 2 = κ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have W : WedgeMotion μ √(κ / μ) t₁ (-δ) δ fun t => fromEdge P u (y t) :=
    { μ_pos := hμ
      q_pos := Real.sqrt_pos.mpr (div_pos hκ0 hμ)
      radius := fun t ht => by
        rw [hrad t ht, ht₁]
        linear_combination -hμC - (t - t₁) ^ 2 * hq2
      speed := fun s hs t ht => by
        rw [norm_fromEdge_sub hu, inner_sub_left, w1 s hs, w1 t ht]
        have g1 := pow_le_pow_left₀ (norm_nonneg _) (h.speed s t) 2
        rw [sq_abs] at g1
        have g2 : μ * (√(κ / μ) * (s - t)) ^ 2 = κ * (s - t) ^ 2 := by
          linear_combination (s - t) ^ 2 * hq2
        rw [g2, hκ]
        linarith }
  have m1 : T₁ ∈ Ioo (-δ) δ := ⟨h1, by linarith⟩
  have m3 : T₃ ∈ Ioo (-δ) δ := ⟨by linarith, h3⟩
  obtain ⟨l₁, hl1, r1⟩ := onBase _ hT1
    (lt_of_le_of_ne (h.inside _ _) fun g => hedge T₁ m1 ⟨hT1, g.symm⟩)
  obtain ⟨l₃, hl3, r3⟩ := onBase _ hT3
    (lt_of_le_of_ne (h.inside _ _) fun g => hedge T₃ m3 ⟨hT3, g.symm⟩)
  obtain ⟨T₂, hT2, hT2m⟩ : ∃ T₂ ∈ Ioo T₁ T₃, bary v m (y T₂) = 0 := by
    by_contra! hno
    refine W.not_same_ray h1.le h13 h3.le r1 r3 ?_
    obtain ⟨c, q, g1⟩ := h.affine {0} (K - X • n) (fun k hk => by
      rw [mem_singleton_iff.mp hk, ← neg_eq_zero, ← inner_neg_left]
      change ⟪n, K - X • n⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, hnK, hn, mul_one, sub_self]) T₁ T₃ h13
      fun t ht k hk => by
        by_cases g2 : k = m
        · rw [g2]
          exact lt_of_le_of_ne (h.inside _ _) (hno t ht).symm
        · exact hoff t ⟨by linarith [ht.1], by linarith [ht.2]⟩ k hk g2
    simp only [inner_fromEdge hBu, inner_sub_left (y _)]
    rw [g1 T₁ ⟨le_rfl, h13.le⟩, g1 T₃ ⟨h13.le, le_rfl⟩,
      g1 ((T₁ + T₃) / 2) ⟨by linarith, by linarith⟩]
    ring
  obtain ⟨l₂, hl2, r2⟩ := onSide _ (lt_of_le_of_ne (h.inside _ _) fun g =>
    hedge T₂ ⟨by linarith [hT2.1], by linarith [hT2.2]⟩ ⟨g.symm, hT2m⟩) hT2m
  have hsum := W.angle_sum_lt h1.le hT2.1.le hT2.2.le h3.le
  simp only [r1, r2, r3, angle_smul_left_of_pos _ _ hl1, angle_smul_right_of_pos _ _ hl1,
    angle_smul_left_of_pos _ _ hl2, angle_smul_right_of_pos _ _ hl2,
    angle_smul_left_of_pos _ _ hl3, angle_smul_right_of_pos _ _ hl3] at hsum
  linarith

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
