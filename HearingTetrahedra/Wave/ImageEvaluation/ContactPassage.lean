import HearingTetrahedra.Wave.PeriodicTrace.WordBoundMotion
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Straight passages of rays through contact points

A ray that meets only the faces of a set `J` and visits a point on all these faces is at every
time at a distance from this point equal to the elapsed time. Hence it is straight before and after
the contact, and two rays with the same positions at two times around the contact agree between
these times.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {Γ : ℝ → Phase v} {J : Finset Face} {L : ℝ} {y y' : Path}

/-- A curve of unit speed whose ends have the distance of the elapsed time is a segment. -/
theorem eq_lineMap_of_dist {g : ℝ → Point} (hg : LipschitzWith 1 g) {a c : ℝ}
    (h : dist (g a) (g c) = c - a) :
    ∀ s ∈ Icc a c, g s = AffineMap.lineMap (g a) (g c) ((s - a) / (c - a)) := by
  intro s hs
  have hdist (x z : ℝ) (hxz : x ≤ z) : dist (g x) (g z) ≤ z - x := by
    have h1 := hg.dist_le_mul x z
    rwa [NNReal.coe_one, one_mul, dist_comm x z, Real.dist_eq,
      abs_of_nonneg (by linarith)] at h1
  rcases (hs.1.trans hs.2).eq_or_lt with hac | hac
  · subst hac
    have h1 : s = a := le_antisymm hs.2 hs.1
    subst h1
    simp
  have h1 := hdist a s hs.1
  have h2 := hdist s c hs.2
  have h3 := dist_triangle (g a) (g s) (g c)
  have h4 : 0 < c - a := by linarith
  refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
  · rw [h, div_mul_cancel₀ _ h4.ne']
    linarith
  · rw [h, sub_mul, div_mul_cancel₀ _ h4.ne']
    linarith

/-- The tangential part of the displacement of a ray that meets only the faces of `J`. -/
private theorem tangential_displacement (hΓ : Normalized v Γ) {a b : ℝ}
    (hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v J) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (gradSpan v J)ᗮ.starProjection (space (Γ s) - space (Γ t)) =
      (s - t) • (gradSpan v J)ᗮ.starProjection (momentum Γ a) := by
  refine ext_inner_left ℝ fun u => ?_
  have hu : (gradSpan v J)ᗮ.starProjection u ∈ (gradSpan v J)ᗮ :=
    Submodule.starProjection_apply_mem _ u
  have h1 := (tangential_motion hΓ hu hW s hs).2
  have h2 := (tangential_motion hΓ hu hW t ht).2
  rw [← Submodule.inner_starProjection_left_eq_right, real_inner_smul_right,
    ← Submodule.inner_starProjection_left_eq_right, inner_sub_right, h1, h2]
  ring

private theorem norm_sq_split (z : Point) : ‖z‖ ^ 2 =
    ‖(gradSpan v J).starProjection z‖ ^ 2 + ‖(gradSpan v J)ᗮ.starProjection z‖ ^ 2 :=
  Submodule.norm_sq_eq_add_norm_sq_starProjection z (gradSpan v J)

/-- **Distance from a contact point.** While a ray meets only the faces of `J`, its distance from a
visited point on all these faces is the elapsed time. -/
theorem dist_contact (hΓ : Normalized v Γ) {a b t : ℝ} (ht : t ∈ Icc a b)
    (hJ : ∀ k ∈ J, bary v k (space (Γ t)) = 0)
    (hW : ∀ s ∈ Icc a b, space (Γ s) ∈ offFaces v J) :
    ∀ s ∈ Icc a b, dist (space (Γ s)) (space (Γ t)) = |s - t| := by
  intro s hs
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨m, n, h⟩ := PeriodicTrace.radial_motion hΓ hJ hW
  obtain ⟨t1, t2, t3⟩ := h t ht
  obtain ⟨-, -, s3⟩ := h s hs
  obtain ⟨a1, -, -⟩ := h a (left_mem_Icc.mpr hab)
  rw [sub_self, map_zero, inner_zero_left] at t2
  rw [sub_self, map_zero, norm_zero] at t3
  have h1 := norm_sq_split (v := v) (J := J) (momentum Γ a)
  rw [a1, norm_momentum hΓ] at h1
  have h2 := norm_sq_split (v := v) (J := J) (space (Γ s) - space (Γ t))
  rw [tangential_displacement hΓ hW hs ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s3] at h2
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, h2]
  have h3 : ‖(gradSpan v J)ᗮ.starProjection (momentum Γ a)‖ ^ 2 = 1 - n := by linarith
  have h4 : m = -(n * (t - a)) := by linarith
  rw [h3]
  subst h4
  linear_combination -t3

/-- A ray that meets only the faces of `J` during `[a, b]`, and at the time `c` a point on all these
faces. -/
structure Passage (v : Fin 4 → Point) (y : Path) (J : Finset Face) (a b c : ℝ) : Prop where
  /-- The time of the contact lies between the ends. -/
  mem : c ∈ Icc a b
  /-- The contact point lies on the faces of `J`. -/
  contact : ∀ k ∈ J, bary v k (y c) = 0
  /-- All points that can be reached in this time are off the other faces. -/
  room : Metric.closedBall (y a) (b - a) ⊆ offFaces v J
  /-- The way to the contact point is straight. -/
  before : dist (y a) (y c) = c - a
  /-- The way from the contact point is straight. -/
  after : dist (y c) (y b) = b - c

/-- Rays stay in the reachable ball. -/
private theorem ray_mem_closedBall_of_mem_Icc (hy : PeriodicRay v L y) {a b s : ℝ} (hs : s ∈ Icc a b) :
    y s ∈ Metric.closedBall (y a) (b - a) := by
  have h1 := (lipschitz_of_periodicRay hy).dist_le_mul s a
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])] at h1
  exact Metric.mem_closedBall.mpr (h1.trans (by linarith [hs.2]))

/-- **Two rays with the same ends of a passage agree during the passage.** -/
theorem Passage.eq_of_ends {a b c : ℝ} (h : Passage v y J a b c) (hab : a < b)
    (hy : PeriodicRay v L y) (hy' : PeriodicRay v L y') (ha : y' a = y a) (hb : y' b = y b) :
    ∀ s ∈ Icc a b, y' s = y s := by
  have hlip := lipschitz_of_periodicRay hy
  have hlip' := lipschitz_of_periodicRay hy'
  have hball {s : ℝ} (hs : s ∈ Icc a b) : y s ∈ offFaces v J := h.room (ray_mem_closedBall_of_mem_Icc hy hs)
  have hball' {s : ℝ} (hs : s ∈ Icc a b) : y' s ∈ offFaces v J :=
    h.room (ha ▸ ray_mem_closedBall_of_mem_Icc hy' hs)
  have hc : y' c = y c := by
    obtain ⟨Γ, hΓ, -, hs⟩ := hy
    obtain ⟨Γ', hΓ', -, hs'⟩ := hy'
    have hla := left_mem_Icc.mpr hab.le
    have hrb := right_mem_Icc.mpr hab.le
    have hW : ∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v J := fun t ht => hs t ▸ hball ht
    have hW' : ∀ t ∈ Icc a b, space (Γ' t) ∈ offFaces v J := fun t ht => hs' t ▸ hball' ht
    have hJ : ∀ k ∈ J, bary v k (y c) = 0 := h.contact
    -- the tangential parts of the momenta agree
    have e1 := tangential_displacement hΓ hW hrb hla
    have e2 := tangential_displacement hΓ' hW' hrb hla
    rw [hs, hs] at e1
    rw [hs', hs', ha, hb, e1] at e2
    have e3 := smul_right_injective Point (sub_pos.mpr hab).ne' e2
    beta_reduce at e3
    -- the tangential parts of the positions agree
    have f1 := tangential_displacement hΓ hW h.mem hla
    have f2 := tangential_displacement hΓ' hW' h.mem hla
    rw [hs, hs] at f1
    rw [hs', hs', ha, ← e3, ← f1] at f2
    obtain ⟨m, n, r⟩ := PeriodicTrace.radial_motion hΓ hJ hW
    obtain ⟨m', n', r'⟩ := PeriodicTrace.radial_motion hΓ' hJ hW'
    have hn : n' = n := by
      have g1 := norm_sq_split (v := v) (J := J) (momentum Γ a)
      have g2 := norm_sq_split (v := v) (J := J) (momentum Γ' a)
      rw [(r a hla).1, norm_momentum hΓ] at g1
      rw [(r' a hla).1, norm_momentum hΓ', ← e3] at g2
      linarith
    have k1 := (r b hrb).2.2
    have k2 := (r' b hrb).2.2
    have k3 := (r c h.mem).2.2
    have k4 := (r' c h.mem).2.2
    simp only [hs] at k1 k3
    simp only [hs', ha, hb] at k2 k4
    rw [sub_self, map_zero, norm_zero] at k3
    have hm : m' = m := by
      have h1 : (b - a) * (m' - m) = 0 := by
        rw [hn] at k2
        linarith
      linarith [(mul_eq_zero.mp h1).resolve_left (sub_pos.mpr hab).ne']
    rw [hn, hm, ← k3] at k4
    have k5 : (gradSpan v J).starProjection (y' c - y c) = 0 := by
      have : ‖(gradSpan v J).starProjection (y' c - y c)‖ = 0 := by
        have h1 : ‖(gradSpan v J).starProjection (y' c - y c)‖ ^ 2 = 0 := by
          rw [k4]
          ring
        exact pow_eq_zero_iff two_ne_zero |>.mp h1
      exact norm_eq_zero.mp this
    have k6 : (gradSpan v J)ᗮ.starProjection (y' c - y c) = 0 := by
      have h1 : y' c - y c = (y' c - y a) - (y c - y a) := by abel
      rw [h1, map_sub, f2, sub_self]
    have k7 := norm_sq_split (v := v) (J := J) (y' c - y c)
    rw [k5, k6, norm_zero] at k7
    have k8 : ‖y' c - y c‖ = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.mp ?_
      rw [k7]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp k8)
  intro s hs
  rcases le_total s c with hsc | hsc
  · rw [eq_lineMap_of_dist hlip h.before s ⟨hs.1, hsc⟩,
      eq_lineMap_of_dist hlip' (by rw [ha, hc]; exact h.before) s ⟨hs.1, hsc⟩, ha, hc]
  · rw [eq_lineMap_of_dist hlip h.after s ⟨hsc, hs.2⟩,
      eq_lineMap_of_dist hlip' (by rw [hb, hc]; exact h.after) s ⟨hsc, hs.2⟩, hb, hc]

/-- The faces that contain a point. -/
def contactFaces (v : Fin 4 → Point) (x : Point) : Finset Face :=
  Finset.univ.filter fun k => bary v k x = 0

/-- Around every time a ray passes the point at this time. -/
theorem exists_passage (hy : PeriodicRay v L y) (t : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧
    Metric.closedBall (y t) (3 * ρ) ⊆ offFaces v (contactFaces v (y t)) ∧
    ∀ a ∈ Icc (t - ρ) t, ∀ b ∈ Icc t (t + ρ), Passage v y (contactFaces v (y t)) a b t := by
  have hlip := lipschitz_of_periodicRay hy
  have h0 : y t ∈ offFaces v (contactFaces v (y t) : Set Face) := fun k hk =>
    (PeriodicRay.inside hy t k).lt_of_ne' fun h => hk (by simpa [contactFaces] using h)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_offFaces _) _ h0
  have hroom : Metric.closedBall (y t) (3 * (r / 4)) ⊆
      offFaces v (contactFaces v (y t) : Set Face) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hdist (s : ℝ) : dist (y s) (y t) ≤ |s - t| := by
    have h1 := hlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  refine ⟨r / 4, by positivity, hroom, fun a ha b hb => ?_⟩
  have hW : ∀ s ∈ Icc a b, y s ∈ offFaces v (contactFaces v (y t) : Set Face) := fun s hs =>
    hroom (Metric.mem_closedBall.mpr ((hdist s).trans (abs_le.mpr
      ⟨by linarith [hs.1, ha.1], by linarith [hs.2, hb.2]⟩)))
  have hJ : ∀ k ∈ contactFaces v (y t), bary v k (y t) = 0 := fun k hk => by
    simpa [contactFaces] using hk
  have key : ∀ s ∈ Icc a b, dist (y s) (y t) = |s - t| := by
    obtain ⟨Γ, hΓ, -, hs⟩ := hy
    have h1 := dist_contact (J := contactFaces v (y t)) hΓ (t := t) ⟨ha.2, hb.1⟩
      (by rw [hs]; exact hJ) (fun s hs' => by rw [hs]; exact hW s hs')
    simpa only [hs] using h1
  have hab : a ≤ b := ha.2.trans hb.1
  refine ⟨⟨ha.2, hb.1⟩, hJ, ?_, ?_, ?_⟩
  · refine (Metric.closedBall_subset_closedBall' ?_).trans hroom
    have h1 := (hdist a).trans_eq (abs_of_nonpos (by linarith [ha.2]))
    linarith [ha.1, hb.2]
  · rw [key a (left_mem_Icc.mpr hab), abs_of_nonpos (by linarith [ha.2])]
    ring
  · rw [dist_comm, key b (right_mem_Icc.mpr hab), abs_of_nonneg (by linarith [hb.1])]

/-- Near a time at which the ray is off all faces, every time is the contact time of a passage
without contacts. -/
theorem exists_free_passage (hy : PeriodicRay v L y) {t : ℝ} (ht : ∀ k, 0 < bary v k (y t)) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ s ∈ Icc (t - ρ) (t + ρ), ∀ k, 0 < bary v k (y s)) ∧
      ∀ a b : ℝ, t - ρ ≤ a → b ≤ t + ρ → ∀ c ∈ Icc a b, Passage v y ∅ a b c := by
  have h0 : contactFaces v (y t) = ∅ := Finset.filter_eq_empty_iff.mpr fun k _ => (ht k).ne'
  obtain ⟨ρ, hρ, hroom, -⟩ := exists_passage hy t
  rw [h0] at hroom
  have hlip := lipschitz_of_periodicRay hy
  have hdist (s : ℝ) : dist (y s) (y t) ≤ |s - t| := by
    have h1 := hlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  have hin (s : ℝ) (hs : s ∈ Icc (t - ρ) (t + ρ)) :
      y s ∈ offFaces v ((∅ : Finset Face) : Set Face) :=
    hroom (Metric.mem_closedBall.mpr ((hdist s).trans (abs_le.mpr
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)))
  refine ⟨ρ, hρ, fun s hs k => hin s hs k (by simp), fun a b ha hb c hc => ?_⟩
  have key : ∀ s ∈ Icc a b, dist (y s) (y c) = |s - c| := by
    obtain ⟨Γ, hΓ, -, hs⟩ := hy
    have h1 := dist_contact (J := ∅) hΓ hc (by simp) (fun s hs' => by
      rw [hs]
      exact hin s ⟨ha.trans hs'.1, hs'.2.trans hb⟩)
    simpa only [hs] using h1
  have hab : a ≤ b := hc.1.trans hc.2
  refine ⟨hc, by simp, ?_, ?_, ?_⟩
  · refine (Metric.closedBall_subset_closedBall' ?_).trans hroom
    have h1 := (hdist a).trans
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |a - t| ≤ ρ)
    linarith
  · rw [key a (left_mem_Icc.mpr hab), abs_of_nonpos (by linarith [hc.1])]
    ring
  · rw [dist_comm, key b (right_mem_Icc.mpr hab), abs_of_nonneg (by linarith [hc.2])]

/-- At a time at which the ray is off all faces it is straight. -/
theorem exists_straight (hy : PeriodicRay v L y) {t : ℝ} (ht : ∀ k, 0 < bary v k (y t)) :
    ∃ (ρ : ℝ) (d : Point), 0 < ρ ∧ ‖d‖ = 1 ∧ ∀ u, |u| < ρ → y (t + u) = y t + u • d := by
  obtain ⟨ρ, hρ, -, h⟩ := exists_free_passage hy ht
  have h1 := h (t - ρ) (t + ρ) le_rfl le_rfl (t - ρ) ⟨le_rfl, by linarith⟩
  have h2 : dist (y (t - ρ)) (y (t + ρ)) = t + ρ - (t - ρ) := h1.after
  have h3 := eq_lineMap_of_dist (lipschitz_of_periodicRay hy) h2
  have h4 : t + ρ - (t - ρ) = 2 * ρ := by ring
  have h5 (u : ℝ) (hu : |u| ≤ ρ) :
      y (t + u) = y (t - ρ) + ((u + ρ) / (2 * ρ)) • (y (t + ρ) - y (t - ρ)) := by
    obtain ⟨h6, h7⟩ := abs_le.mp hu
    rw [h3 (t + u) ⟨by linarith, by linarith⟩, AffineMap.lineMap_apply, h4,
      show t + u - (t - ρ) = u + ρ by ring, vsub_eq_sub, vadd_eq_add, add_comm]
  refine ⟨ρ, (2 * ρ)⁻¹ • (y (t + ρ) - y (t - ρ)), hρ, ?_, fun u hu => ?_⟩
  · rw [norm_smul, ← dist_eq_norm, dist_comm, h2, h4, norm_inv, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]
  · have h6 := h5 0 (by rw [abs_zero]; exact hρ.le)
    rw [add_zero] at h6
    rw [h5 u hu.le, h6, add_assoc, smul_smul, ← add_smul]
    congr 2
    field_simp
    ring

/-- Every interval of times contains a time at which the ray is off all faces. -/
def Transversal (v : Fin 4 → Point) (y : Path) : Prop :=
  ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, ∀ k, 0 < bary v k (y s)

/-- On a segment that begins on a face and lies in the tetrahedron the barycentric coordinate of
the face vanishes identically or only at the beginning. -/
private theorem bary_lineMap (k : Face) (x z : Point) (r : ℝ) :
    bary v k (AffineMap.lineMap x z r) = (1 - r) * bary v k x + r * bary v k z := by
  rw [AffineMap.lineMap_apply_module]
  exact OrbitCover.bary_combination k x z (by ring)

/-- A transversal ray is off all faces at the other times of a passage. -/
theorem Passage.interior {a b c : ℝ} (h : Passage v y J a b c) (hy : PeriodicRay v L y)
    (ht : Transversal v y) : ∀ s ∈ Icc a b, s ≠ c → ∀ k, 0 < bary v k (y s) := by
  intro s hs hsc k
  have hlip := lipschitz_of_periodicRay hy
  by_cases hk : k ∈ J
  swap
  · exact h.room (ray_mem_closedBall_of_mem_Icc hy hs) k (by simpa using hk)
  refine (PeriodicRay.inside hy s k).lt_of_ne' fun h0 => ?_
  have hc := h.contact k hk
  rcases lt_or_gt_of_ne hsc with hlt | hlt
  · obtain ⟨u, hu, hpos⟩ := ht s c hlt
    have h1 : dist (y s) (y c) = c - s := by
      have e1 := hlip.dist_le_mul s c
      have e2 := hlip.dist_le_mul a s
      rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, abs_of_neg (by linarith)] at e1
      rw [NNReal.coe_one, one_mul, dist_comm a, Real.dist_eq,
        abs_of_nonneg (by linarith [hs.1])] at e2
      rw [dist_comm (y c)] at e1
      have e3 := dist_triangle (y a) (y s) (y c)
      rw [h.before] at e3
      linarith
    have h2 := eq_lineMap_of_dist hlip h1 u ⟨hu.1.le, hu.2.le⟩
    have h3 := hpos k
    rw [h2, bary_lineMap, h0, hc] at h3
    simp at h3
  · obtain ⟨u, hu, hpos⟩ := ht c s hlt
    have h1 : dist (y c) (y s) = s - c := by
      have e1 := hlip.dist_le_mul c s
      have e2 := hlip.dist_le_mul s b
      rw [NNReal.coe_one, one_mul, dist_comm c, Real.dist_eq, abs_of_pos (by linarith)] at e1
      rw [NNReal.coe_one, one_mul, dist_comm s, Real.dist_eq,
        abs_of_nonneg (by linarith [hs.2])] at e2
      have e3 := dist_triangle (y c) (y s) (y b)
      rw [h.after] at e3
      linarith
    have h2 := eq_lineMap_of_dist hlip h1 u ⟨hu.1.le, hu.2.le⟩
    have h3 := hpos k
    rw [h2, bary_lineMap, h0, hc] at h3
    simp at h3

end HearingTetrahedra.Wave.ImageEvaluation
