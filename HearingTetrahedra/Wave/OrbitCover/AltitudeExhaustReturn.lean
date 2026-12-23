import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed returns to the base of a product cone

A closed path of length two leaves the base plane of a product cone at normal incidence and does
not meet it again before its end. Its coordinates along the three edges of the cone are affine
while the opposite face is not touched, and its squared distance to the vertex is a quadratic
polynomial with leading coefficient one. These two laws determine the path: it reaches the cap
exactly at half time, and either it is the altitude or a width tie holds and it is reflected
once before half time. No angle is measured and no reflection is counted. A contact with a side
face is the vanishing of its coordinate, so contacts with an edge of the cone and with the
vertex are contacts with each face through them.
-/

noncomputable section

open Set

namespace HearingTetrahedra.Wave.OrbitCover

/-- The planar form of two normals with squares `x`, `y` and scalar product `-X`, and an axial
square `A`, for a base normal of length one and both width guards. -/
structure ConeForm (x y X A : ℝ) : Prop where
  /-- The planar normals form an obtuse pair. -/
  X_pos : 0 < X
  /-- The axial part does not vanish. -/
  A_pos : 0 < A
  /-- The width guard at the first planar normal. -/
  guard_x : 2 * X ≤ x
  /-- The width guard at the second planar normal. -/
  guard_y : 2 * X ≤ y
  /-- The base normal is a unit vector. -/
  unit : A + x + y - 2 * X = 1

/-- A coordinate is affine on every interval on which its face is not touched. -/
def AffineOff (f b : ℝ → ℝ) : Prop :=
  ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 2 → (∀ t ∈ Ioo s u, 0 < b t) →
    ∃ c m : ℝ, ∀ t ∈ Icc s u, f t = c + m * t

/-- The coordinates of a closed return in the cone: `p` and `q` belong to the planar normals and
`z` to the axial normal. -/
structure ConeReturn (x y X A w : ℝ) (p q z : ℝ → ℝ) : Prop where
  /-- The first planar coordinate is continuous. -/
  cont_p : Continuous p
  /-- The second planar coordinate is continuous. -/
  cont_q : Continuous q
  /-- The axial coordinate is continuous. -/
  cont_z : Continuous z
  /-- The path is on the inner side of the first planar face. -/
  nonneg_p : ∀ t, 0 ≤ x * p t - X * q t
  /-- The path is on the inner side of the second planar face. -/
  nonneg_q : ∀ t, 0 ≤ y * q t - X * p t
  /-- The path is on the inner side of the cap. -/
  nonneg_z : ∀ t, 0 ≤ z t
  /-- The squared distance to the vertex. -/
  radius : ∀ t ∈ Icc (0 : ℝ) 2,
    x * p t ^ 2 + y * q t ^ 2 - 2 * X * p t * q t + A * z t ^ 2 = w + (1 - t) ^ 2
  /-- The path starts on the base. -/
  base : (x * p 0 - X * q 0) + (y * q 0 - X * p 0) + A * z 0 = 1
  /-- The start is off the first planar face. -/
  start_p : 0 < x * p 0 - X * q 0
  /-- The start is off the second planar face. -/
  start_q : 0 < y * q 0 - X * p 0
  /-- The start is off the cap. -/
  start_z : 0 < z 0
  /-- The first coordinate off its face. -/
  affine_p : AffineOff p fun t => x * p t - X * q t
  /-- The second coordinate off its face. -/
  affine_q : AffineOff q fun t => y * q t - X * p t
  /-- The axial coordinate off the cap. -/
  affine_z : AffineOff z z
  /-- Normal incidence at both ends. -/
  incidence : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) ε,
    p t = p 0 - t ∧ q t = q 0 - t ∧ z t = z 0 - t ∧
      p (2 - t) = p 0 - t ∧ q (2 - t) = q 0 - t ∧ z (2 - t) = z 0 - t

/-- Between two zeros a continuous function vanishes, if it vanishes on every interval that is
free of zeros and has zeros as ends. -/
theorem zero_between {f : ℝ → ℝ} (hc : Continuous f) {a b t : ℝ} (ha : f a = 0) (hb : f b = 0)
    (ht : t ∈ Icc a b)
    (hgap : ∀ r s : ℝ, r < s → f r = 0 → f s = 0 → (∀ u ∈ Ioo r s, f u ≠ 0) → a ≤ r → s ≤ b →
      ∀ u ∈ Ioo r s, f u = 0) : f t = 0 := by
  by_contra hn
  let A := Icc a t ∩ f ⁻¹' {0}
  let B := Icc t b ∩ f ⁻¹' {0}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hB : IsCompact B := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨h1, h2⟩ := hA.sSup_mem ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  obtain ⟨h3, h4⟩ := hB.sInf_mem ⟨b, ⟨ht.2, le_rfl⟩, hb⟩
  have h5 : sSup A < t := lt_of_le_of_ne h1.2 fun h => hn (h ▸ h2)
  have h6 : t < sInf B := lt_of_le_of_ne h3.1 fun h => hn (h.symm ▸ h4)
  refine hn (hgap _ _ (h5.trans h6) h2 h4 (fun u hu hz => ?_) h1.1 h3.2 t ⟨h5, h6⟩)
  rcases le_total u t with h | h
  · exact (not_le_of_gt hu.1) (le_csSup hA.bddAbove ⟨⟨h1.1.trans hu.1.le, h⟩, hz⟩)
  · exact (not_le_of_gt hu.2) (csInf_le hB.bddBelow ⟨⟨h, hu.2.le.trans h3.2⟩, hz⟩)

/-- The affine law for the reversed coordinate. -/
theorem AffineOff.reverse {f b : ℝ → ℝ} (h : AffineOff f b) :
    AffineOff (fun t => f (2 - t)) fun t => b (2 - t) := by
  intro s u hs hsu hu hpos
  obtain ⟨c, m, h1⟩ := h (2 - u) (2 - s) (by linarith) (by linarith) (by linarith) fun t ht => by
    have h2 := hpos (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using h2
  refine ⟨c + 2 * m, -m, fun t ht => ?_⟩
  simp only
  rw [h1 (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  ring

/-- A continuous function that is positive at the origin and vanishes later has a first zero. -/
theorem exists_first_zero {b : ℝ → ℝ} (hb : Continuous b) (h0 : 0 < b 0) {s : ℝ} (hs : 0 ≤ s)
    (hbs : b s ≤ 0) : ∃ T, 0 < T ∧ T ≤ s ∧ b T = 0 ∧ ∀ t ∈ Ico 0 T, 0 < b t := by
  let S : Set ℝ := Icc 0 s ∩ b ⁻¹' Iic 0
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hb)
  have hne : S.Nonempty := ⟨s, ⟨hs, le_rfl⟩, hbs⟩
  obtain ⟨h1, h2⟩ := hS.sInf_mem hne
  have h3 (t : ℝ) (ht : t ∈ Ico 0 (sInf S)) : 0 < b t := by
    by_contra h4
    exact absurd (csInf_le hS.bddBelow ⟨⟨ht.1, ht.2.le.trans h1.2⟩, not_lt.mp h4⟩)
      (not_le.mpr ht.2)
  have h4 : 0 < sInf S := lt_of_le_of_ne h1.1 fun h => by
    rw [← h] at h2
    exact absurd h0 (not_lt.mpr h2)
  refine ⟨sInf S, h4, h1.2, le_antisymm h2 ?_, h3⟩
  refine ge_of_tendsto (x := nhdsWithin (sInf S) (Iio (sInf S)))
    ((hb.tendsto _).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT h4] with t ht
  exact (h3 t ⟨ht.1.le, ht.2⟩).le

/-- Up to its first contact a coordinate decreases with unit rate. -/
theorem AffineOff.unit_rate {f b : ℝ → ℝ} (h : AffineOff f b) {ε : ℝ} (hε : 0 < ε)
    (hi : ∀ t ∈ Icc (0 : ℝ) ε, f t = f 0 - t) {T : ℝ} (hT : T ≤ 2)
    (hpos : ∀ t ∈ Ioo 0 T, 0 < b t) : ∀ t ∈ Icc 0 T, f t = f 0 - t := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, sub_zero]
  have hT0 : 0 < T := h0.trans_le ht.2
  obtain ⟨c, m, h1⟩ := h 0 T le_rfl hT0 hT hpos
  have h2 := h1 0 ⟨le_rfl, hT0.le⟩
  have hm : 0 < min ε T := lt_min hε hT0
  have h3 := h1 (min ε T) ⟨hm.le, min_le_right _ _⟩
  rw [hi _ ⟨hm.le, min_le_left _ _⟩] at h3
  have h4 : m = -1 := by
    have h5 : (m + 1) * min ε T = 0 := by linarith
    have h6 := (mul_eq_zero.mp h5).resolve_right hm.ne'
    linarith
  rw [h1 t ht, h4]
  rw [h4] at h2
  linarith

namespace ConeReturn

variable {x y X A w : ℝ} {p q z : ℝ → ℝ}

/-- The reversed return. -/
theorem reverse (R : ConeReturn x y X A w p q z) (hp : p 2 = p 0) (hq : q 2 = q 0)
    (hz : z 2 = z 0) :
    ConeReturn x y X A w (fun t => p (2 - t)) (fun t => q (2 - t)) fun t => z (2 - t) where
  cont_p := R.cont_p.comp (continuous_const.sub continuous_id)
  cont_q := R.cont_q.comp (continuous_const.sub continuous_id)
  cont_z := R.cont_z.comp (continuous_const.sub continuous_id)
  nonneg_p t := R.nonneg_p _
  nonneg_q t := R.nonneg_q _
  nonneg_z t := R.nonneg_z _
  radius t ht := by
    have h1 := R.radius (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [h1]
    ring
  base := by simpa only [sub_zero, hp, hq, hz] using R.base
  start_p := by simpa only [sub_zero, hp, hq, hz] using R.start_p
  start_q := by simpa only [sub_zero, hp, hq, hz] using R.start_q
  start_z := by simpa only [sub_zero, hp, hq, hz] using R.start_z
  affine_p := R.affine_p.reverse
  affine_q := R.affine_q.reverse
  affine_z := R.affine_z.reverse
  incidence := by
    obtain ⟨ε, h1, h2, h3⟩ := R.incidence
    refine ⟨ε, h1, h2, fun t ht => ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h3 t ht
    simp only [sub_zero, hp, hq, hz, sub_sub_cancel]
    exact ⟨g4, g5, g6, g1, g2, g3⟩

/-- The return with the two planar faces exchanged. -/
theorem swap (R : ConeReturn x y X A w p q z) : ConeReturn y x X A w q p z where
  cont_p := R.cont_q
  cont_q := R.cont_p
  cont_z := R.cont_z
  nonneg_p := R.nonneg_q
  nonneg_q := R.nonneg_p
  nonneg_z := R.nonneg_z
  radius t ht := by rw [← R.radius t ht]; ring
  base := by rw [← R.base]; ring
  start_p := R.start_q
  start_q := R.start_p
  start_z := R.start_z
  affine_p := R.affine_q
  affine_q := R.affine_p
  affine_z := R.affine_z
  incidence := by
    obtain ⟨ε, h1, h2, h3⟩ := R.incidence
    refine ⟨ε, h1, h2, fun t ht => ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h3 t ht
    exact ⟨g2, g1, g3, g5, g4, g6⟩

/-- The first planar coordinate up to a time before which its face is not touched. -/
theorem p_eq (R : ConeReturn x y X A w p q z) {T : ℝ} (hT : T ≤ 2)
    (h : ∀ t ∈ Ioo 0 T, 0 < x * p t - X * q t) : ∀ t ∈ Icc 0 T, p t = p 0 - t := by
  obtain ⟨ε, h1, -, h3⟩ := R.incidence
  exact R.affine_p.unit_rate h1 (fun t ht => (h3 t ht).1) hT h

/-- The first contact with the cap. -/
theorem z_first (R : ConeReturn x y X A w p q z) (hz : z 2 = z 0) :
    z 0 ≤ 2 ∧ ∀ t ∈ Icc 0 (z 0), z t = z 0 - t := by
  obtain ⟨ε, h1, -, h3⟩ := R.incidence
  have hrate {T : ℝ} := R.affine_z.unit_rate (T := T) h1 fun t ht => (h3 t ht).2.2.1
  have hex : ∃ s ∈ Icc (0 : ℝ) 2, z s ≤ 0 := by
    by_contra! h
    have h4 := hrate le_rfl (fun t ht => h t (Ioo_subset_Icc_self ht)) 2 ⟨by norm_num, le_rfl⟩
    linarith
  obtain ⟨s, hs, hzs⟩ := hex
  obtain ⟨T, hT0, hTs, hT, hpos⟩ := exists_first_zero R.cont_z R.start_z hs.1 hzs
  have h4 := hrate (hTs.trans hs.2) fun t ht => hpos t ⟨ht.1.le, ht.2⟩
  have h5 := h4 T ⟨hT0.le, le_rfl⟩
  have h6 : z 0 = T := by linarith
  rw [← h6] at h4
  exact ⟨by rw [h6]; exact hTs.trans hs.2, h4⟩

/-- The contacts with the cap form an interval that is symmetric about half time. -/
theorem z_cap (R : ConeReturn x y X A w p q z) (hp : p 2 = p 0) (hq : q 2 = q 0)
    (hz : z 2 = z 0) : z 0 ≤ 1 ∧ ∀ t ∈ Icc (z 0) (2 - z 0), z t = 0 := by
  obtain ⟨h1, h2⟩ := R.z_first hz
  obtain ⟨-, h3⟩ := (R.reverse hp hq hz).z_first (by simp [hz])
  simp only [sub_zero, hz] at h3
  have hpos := R.start_z
  have e1 : z (z 0) = 0 := by rw [h2 _ ⟨hpos.le, le_rfl⟩, sub_self]
  have e2 : z (2 - z 0) = 0 := by rw [h3 _ ⟨hpos.le, le_rfl⟩, sub_self]
  have h4 : z 0 ≤ 1 := by
    by_contra! h5
    have h6 := h2 (2 - z 0) ⟨by linarith, by linarith⟩
    linarith
  refine ⟨h4, fun t ht => zero_between R.cont_z e1 e2 ht ?_⟩
  intro a b hab ha hb hne haz hbz s hs
  obtain ⟨c, m, h5⟩ := R.affine_z a b (hpos.le.trans haz) hab (by linarith) fun t ht =>
    lt_of_le_of_ne (R.nonneg_z t) (hne t ht).symm
  have g1 := h5 a ⟨le_rfl, hab.le⟩
  have g2 := h5 b ⟨hab.le, le_rfl⟩
  have g3 : m * (b - a) = 0 := by linarith
  have g4 := (mul_eq_zero.mp g3).resolve_right (by linarith)
  rw [h5 s (Ioo_subset_Icc_self hs), g4]
  rw [g4] at g1
  linarith

/-- The height over the second planar face, before the cap and before the first contact with
the first planar face. -/
theorem q_height (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (hpt : p t = p 0 - t) (hzt : z t = z 0 - t) :
    y * q t - X * p t = |(y * q 0 - X * p 0) - (y - X) * t| := by
  have h0 := R.radius 0 ⟨le_rfl, by norm_num⟩
  have h1 := R.radius t ht
  have h2 := R.base
  have hu := hF.unit
  rw [← abs_of_nonneg (R.nonneg_q t), abs_eq_abs.mpr]
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hpt, hzt] at h1
  rw [hpt]
  linear_combination y * h1 - y * h0 + 2 * y * t * h2 - y * t ^ 2 * hu

/-- The first planar face is not touched while the unfolded line has not met it. -/
theorem p_open (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z) (hz : z 2 = z 0)
    {T : ℝ} (hTz : T ≤ z 0) (hT1 : T < 1) (hz1 : z 0 ≤ 1)
    (hT : 0 < (x * p 0 - X * q 0) - (x - X) * T) : ∀ t ∈ Icc 0 T, 0 < x * p t - X * q t := by
  intro s hs
  by_contra! h
  have hc : Continuous fun t => x * p t - X * q t :=
    (continuous_const.mul R.cont_p).sub (continuous_const.mul R.cont_q)
  obtain ⟨S, hS0, hSs, hS, hpos⟩ := exists_first_zero hc R.start_p hs.1 h
  have hST : S ≤ T := hSs.trans hs.2
  have h1 := R.p_eq (T := S) (by linarith) (fun t ht => hpos t ⟨ht.1.le, ht.2⟩) S
    ⟨hS0.le, le_rfl⟩
  have h2 := (R.z_first hz).2 S ⟨hS0.le, hST.trans hTz⟩
  have h3 := R.q_height hF ⟨hS0.le, by linarith⟩ h1 h2
  have h4 := R.base
  have hu := hF.unit
  have hX := hF.X_pos
  have hx := hF.guard_x
  have hy := hF.guard_y
  have hA := hF.A_pos
  have h5 : 0 < (x * p 0 - X * q 0) - (x - X) * S := by nlinarith
  have h6 : y * ((x * p 0 - X * q 0) - (x - X) * S) =
      X * ((y * q S - X * p S) - ((y * q 0 - X * p 0) - (y - X) * S)) := by
    rw [h1] at hS ⊢
    linear_combination y * hS
  have hsum : 0 < ((x * p 0 - X * q 0) - (x - X) * S) + ((y * q 0 - X * p 0) - (y - X) * S) := by
    have h7 : ((x * p 0 - X * q 0) - (x - X) * S) + ((y * q 0 - X * p 0) - (y - X) * S) =
        (1 - S) - A * (z 0 - S) := by linear_combination h4 - S * hu
    have hA1 : A < 1 := by linarith
    rw [h7]
    nlinarith
  rw [h3] at h6
  set β := (y * q 0 - X * p 0) - (y - X) * S
  set α := (x * p 0 - X * q 0) - (x - X) * S
  rcases le_total 0 β with h7 | h7
  · rw [abs_of_nonneg h7, sub_self, mul_zero] at h6
    have := mul_pos (show 0 < y by linarith) h5
    linarith
  · rw [abs_of_nonpos h7] at h6
    nlinarith

/-- If the cap is reached before half time off the first planar face, then it is reached on the
second planar face. -/
theorem cap_corner (R : ConeReturn x y X A w p q z) (hA : 0 < A) (hz0 : 0 < z 0)
    (hlt : z 0 < 1) (h1 : 0 < x * p (z 0) - X * q (z 0))
    (h3 : ∀ t ∈ Icc 0 (z 0), z t = z 0 - t) (h4 : ∀ t ∈ Icc (z 0) (2 - z 0), z t = 0) :
    y * q (z 0) - X * p (z 0) = 0 := by
  have hcp : Continuous fun t => x * p t - X * q t :=
    (continuous_const.mul R.cont_p).sub (continuous_const.mul R.cont_q)
  have hcq : Continuous fun t => y * q t - X * p t :=
    (continuous_const.mul R.cont_q).sub (continuous_const.mul R.cont_p)
  by_contra hne
  have g1 : 0 < y * q (z 0) - X * p (z 0) := lt_of_le_of_ne (R.nonneg_q _) (Ne.symm hne)
  have g2 := (hcp.continuousAt.eventually (lt_mem_nhds h1)).and
    (hcq.continuousAt.eventually (lt_mem_nhds g1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp g2
  obtain ⟨η, hη, h6, h7, h8⟩ : ∃ η, 0 < η ∧ 3 * η < r ∧ η < z 0 ∧ 2 * η < 1 - z 0 := by
    refine ⟨min r (min (z 0) (1 - z 0)) / 4, ?_, ?_, ?_, ?_⟩
    · have := lt_min hr (lt_min hz0 (sub_pos.mpr hlt))
      linarith
    · have := min_le_left r (min (z 0) (1 - z 0))
      linarith
    · have := (min_le_right r (min (z 0) (1 - z 0))).trans (min_le_left _ _)
      linarith
    · have := (min_le_right r (min (z 0) (1 - z 0))).trans (min_le_right _ _)
      linarith
  have hin (t : ℝ) (ht : t ∈ Ioo (z 0 - η) (z 0 + 2 * η)) : dist t (z 0) < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨c₁, m₁, k₁⟩ := R.affine_p (z 0 - η) (z 0 + 2 * η) (by linarith) (by linarith)
    (by linarith) fun t ht => (hball (hin t ht)).1
  obtain ⟨c₂, m₂, k₂⟩ := R.affine_q (z 0 - η) (z 0 + 2 * η) (by linarith) (by linarith)
    (by linarith) fun t ht => (hball (hin t ht)).2
  have r₀ := R.radius (z 0 - η) ⟨by linarith, by linarith⟩
  have r₁ := R.radius (z 0) ⟨by linarith, by linarith⟩
  have r₂ := R.radius (z 0 + η) ⟨by linarith, by linarith⟩
  have r₃ := R.radius (z 0 + 2 * η) ⟨by linarith, by linarith⟩
  rw [k₁ _ ⟨by linarith, by linarith⟩, k₂ _ ⟨by linarith, by linarith⟩] at r₀ r₁ r₂ r₃
  rw [h3 (z 0 - η) ⟨by linarith, by linarith⟩] at r₀
  rw [h4 (z 0) ⟨by linarith, by linarith⟩] at r₁
  rw [h4 (z 0 + η) ⟨by linarith, by linarith⟩] at r₂
  rw [h4 (z 0 + 2 * η) ⟨by linarith, by linarith⟩] at r₃
  have : A * η ^ 2 = 0 := by linear_combination r₀ - 3 * r₁ + 3 * r₂ - r₃
  have : 0 < A * η ^ 2 := by positivity
  linarith

/-- If the unfolded line is on the inner side of the first planar face when the cap is reached,
then the cap is reached at half time. -/
theorem cap_half (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z) (hp : p 2 = p 0)
    (hq : q 2 = q 0) (hz : z 2 = z 0) (hlt : z 0 < 1)
    (h : 0 < (x * p 0 - X * q 0) - (x - X) * z 0) : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x * p t - X * q t := by
  have hz0 := R.start_z
  have h1 := R.p_open hF hz le_rfl hlt hlt.le h
  have h2 := R.p_eq (by linarith) fun t ht => h1 t (Ioo_subset_Icc_self ht)
  have h3 := (R.z_first hz).2
  have h4 := (R.z_cap hp hq hz).2
  have h5 := R.q_height hF ⟨hz0.le, by linarith⟩ (h2 _ ⟨hz0.le, le_rfl⟩) (h3 _ ⟨hz0.le, le_rfl⟩)
  have hX := hF.X_pos
  have hy := hF.guard_y
  have hA := hF.A_pos
  have hu := hF.unit
  have hcp : Continuous fun t => x * p t - X * q t :=
    (continuous_const.mul R.cont_p).sub (continuous_const.mul R.cont_q)
  have hβ : (y * q 0 - X * p 0) - (y - X) * z 0 = 0 := by
    rw [R.cap_corner hA hz0 hlt (h1 _ ⟨hz0.le, le_rfl⟩) h3 h4, eq_comm, abs_eq_zero] at h5
    exact h5
  intro s hs
  by_contra! hneg
  obtain ⟨T, hT0, hTs, hT, hpos⟩ := exists_first_zero hcp R.start_p hs.1 hneg
  have hT1 : T ≤ 1 := hTs.trans hs.2
  have hzT : z 0 < T := by
    by_contra! g
    exact (h1 T ⟨hT0.le, g⟩).ne' hT
  have g1 := R.p_eq (T := T) (by linarith) (fun t ht => hpos t ⟨ht.1.le, ht.2⟩) T
    ⟨hT0.le, le_rfl⟩
  have g2 := h4 T ⟨hzT.le, by linarith⟩
  have g3 := R.radius T ⟨hT0.le, by linarith⟩
  have g4 := R.radius 0 ⟨le_rfl, by norm_num⟩
  have g5 := R.base
  set d := T - z 0 with hd
  have hd0 : 0 < d := sub_pos.mpr hzT
  set M := (y - X) ^ 2 + y * A with hM
  have e1 : (y * q T - X * p T) ^ 2 = M * d ^ 2 := by
    have e0 : (y * q 0 - X * p 0) - (y - X) * T = -((y - X) * d) := by
      rw [hd]
      linear_combination hβ
    have e2 : (y * q T - X * p T) ^ 2 =
        ((y * q 0 - X * p 0) - (y - X) * T) ^ 2 + y * A * d ^ 2 := by
      rw [g2, g1] at g3
      rw [g1, hd]
      linear_combination y * g3 - y * g4 + 2 * y * T * g5 - y * T ^ 2 * hu
    rw [e2, e0, hM]
    ring
  have e3 : X * (y * q T - X * p T) = y * (1 - T) + M * d := by
    rw [g1] at hT ⊢
    rw [hM, hd]
    linear_combination (-y) * hT + y * g5 - y * T * hu + (X - y) * hβ
  have hMX : X ^ 2 < M := by
    rw [hM]
    have : 0 < y * A := mul_pos (by linarith) hA
    nlinarith
  have hM0 : 0 < M := lt_trans (by positivity) hMX
  have e4 : M * d ≤ X * (y * q T - X * p T) := by
    rw [e3]
    have : 0 ≤ y * (1 - T) := mul_nonneg (by linarith) (by linarith)
    linarith
  have e5 : (M * d) ^ 2 ≤ X ^ 2 * (M * d ^ 2) := by
    rw [← e1, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) e4 2
  have e6 : 0 < M * d ^ 2 * (M - X ^ 2) := mul_pos (by positivity) (sub_pos.mpr hMX)
  have e7 : (M * d) ^ 2 - X ^ 2 * (M * d ^ 2) = M * d ^ 2 * (M - X ^ 2) := by ring
  linarith

/-- A planar face that is touched neither before nor after half time contradicts the closing of
the path. -/
theorem closes (R : ConeReturn x y X A w p q z) (hp : p 2 = p 0)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x * p t - X * q t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x * p (2 - t) - X * q (2 - t)) : False := by
  have h3 := R.p_eq le_rfl (fun t ht => by
    rcases le_total t 1 with h | h
    · exact h1 t ⟨ht.1.le, h⟩
    · have h4 := h2 (2 - t) ⟨by linarith [ht.2], by linarith⟩
      rwa [sub_sub_cancel] at h4) 2 ⟨by norm_num, le_rfl⟩
  linarith

/-- The path reaches the cap exactly at half time. -/
theorem cap_time (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z) (hp : p 2 = p 0)
    (hq : q 2 = q 0) (hz : z 2 = z 0) : z 0 = 1 := by
  obtain ⟨h1, -⟩ := R.z_cap hp hq hz
  by_contra hne
  have hlt : z 0 < 1 := lt_of_le_of_ne h1 hne
  have key {x y : ℝ} {p q : ℝ → ℝ} (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z)
      (hp : p 2 = p 0) (hq : q 2 = q 0) (h : 0 < (x * p 0 - X * q 0) - (x - X) * z 0) :
      False := by
    refine R.closes hp (R.cap_half hF hp hq hz hlt h) ?_
    apply (R.reverse hp hq hz).cap_half hF
    · simp [hp]
    · simp [hq]
    · simp [hz]
    · simpa [hz] using hlt
    · simpa [hp, hq, hz] using h
  have h2 : ((x * p 0 - X * q 0) - (x - X) * z 0) + ((y * q 0 - X * p 0) - (y - X) * z 0) =
      1 - z 0 := by linear_combination R.base - z 0 * hF.unit
  rcases lt_or_ge 0 ((x * p 0 - X * q 0) - (x - X) * z 0) with h | h
  · exact key hF R hp hq h
  · exact key ⟨hF.X_pos, hF.A_pos, hF.guard_y, hF.guard_x, by linarith [hF.unit]⟩ R.swap hq hp
      (by linarith)

/-- The path before half time: the coordinate of the face that the unfolded line does not cross
is affine, and the height over the other face is reflected. -/
theorem first_half (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z) (hz : z 2 = z 0)
    (hz0 : z 0 = 1) (h : 0 ≤ (x * p 0 - X * q 0) - (x - X)) :
    (∀ t ∈ Ico (0 : ℝ) 1, 0 < x * p t - X * q t) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      p t = p 0 - t ∧ z t = 1 - t ∧ y * q t - X * p t = |(y * q 0 - X * p 0) - (y - X) * t| := by
  have hX := hF.X_pos
  have hx := hF.guard_x
  have h1 (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 0 < x * p t - X * q t := by
    refine R.p_open hF hz (by rw [hz0]; exact ht.2.le) ht.2 hz0.le ?_ t ⟨ht.1, le_rfl⟩
    nlinarith [ht.2]
  have h2 := R.p_eq (by norm_num) fun t ht => h1 t ⟨ht.1.le, ht.2⟩
  have h3 := (R.z_first hz).2
  rw [hz0] at h3
  exact ⟨h1, fun t ht => ⟨h2 t ht, h3 t ht,
    R.q_height hF ⟨ht.1, by linarith [ht.2]⟩ (h2 t ht) (by rw [hz0]; exact h3 t ht)⟩⟩

/-- Classification of the closed returns whose unfolded line does not cross the first planar
face: the start is the foot of the altitude or the width guard at the second planar normal is an
equality, and both halves of the path are given by one reflection in the second planar face. -/
theorem classify (hF : ConeForm x y X A) (R : ConeReturn x y X A w p q z) (hp : p 2 = p 0)
    (hq : q 2 = q 0) (hz : z 2 = z 0) (h : 0 ≤ (x * p 0 - X * q 0) - (x - X)) :
    (x * p 0 - X * q 0 = x - X ∨ y = 2 * X) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (p t = p 0 - t ∧ z t = 1 - t ∧
        y * q t - X * p t = |(y * q 0 - X * p 0) - (y - X) * t|) ∧
      p (2 - t) = p 0 - t ∧ z (2 - t) = 1 - t ∧
        y * q (2 - t) - X * p (2 - t) = |(y * q 0 - X * p 0) - (y - X) * t| := by
  have hz0 := R.cap_time hF hp hq hz
  obtain ⟨h1, h2⟩ := R.first_half hF hz hz0 h
  obtain ⟨g1, g2⟩ := (R.reverse hp hq hz).first_half hF (by simp [hz]) (by simp [hz, hz0])
    (by simpa [hp, hq] using h)
  simp only [sub_zero, hp, hq] at g1 g2
  refine ⟨?_, fun t ht => ⟨h2 t ht, g2 t ht⟩⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmid : x * p 1 - X * q 1 = 0 := by
    by_contra hne
    have h3 : 0 < x * p 1 - X * q 1 := lt_of_le_of_ne (R.nonneg_p 1) (Ne.symm hne)
    refine R.closes hp (fun t ht => ?_) fun t ht => ?_
    · rcases ht.2.eq_or_lt with h4 | h4
      · rw [h4]; exact h3
      · exact h1 t ⟨ht.1, h4⟩
    · rcases ht.2.eq_or_lt with h4 | h4
      · rw [h4]; norm_num; linarith
      · exact g1 t ⟨ht.1, h4⟩
  obtain ⟨e1, -, e2⟩ := h2 1 hone
  have hsum : (y * q 0 - X * p 0) - (y - X) * 1 = -((x * p 0 - X * q 0) - (x - X)) := by
    linear_combination R.base - A * hz0 - hF.unit
  rw [hsum, abs_neg, abs_of_nonneg h] at e2
  have e3 : (y - 2 * X) * ((x * p 0 - X * q 0) - (x - X)) = 0 := by
    rw [e1] at e2 hmid
    linear_combination y * hmid + X * e2 - X * hsum
  rcases mul_eq_zero.mp e3 with h5 | h5
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

end ConeReturn

end HearingTetrahedra.Wave.OrbitCover
