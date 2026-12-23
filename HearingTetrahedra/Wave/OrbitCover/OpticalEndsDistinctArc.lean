import HearingTetrahedra.Wave.ImageEvaluation.ImageBandPath
import HearingTetrahedra.Wave.ImageEvaluation.LawContinuation

/-!
# Uniqueness of the paths with the image law

A path that arrives at a point along a straight segment and leaves it along the folded
continuation of this segment has a straight germ there. Two paths with straight germs that agree
on a first interval agree up to the end.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- The path is straight before the time `t`, and after it the path is the fold of the
straight continuation. -/
def FoldGerm (v : Fin 4 → Point) (z : ℝ → Point) (t : ℝ) : Prop :=
  ∃ e : Point, ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Icc (t - δ) t, z s = z t + (s - t) • e) ∧
    ∀ s ∈ Icc t (t + δ), z s = fold v (z t) (z t + (s - t) • e)

/-- A point of the closed tetrahedron is its own fold. -/
theorem fold_of_inside (hv : AffineIndependent ℝ v) {x₀ x : Point} (hch : HasChart v x₀)
    (hin₀ : ∀ k, 0 ≤ bary v k x₀) (hin : ∀ k, 0 ≤ bary v k x) : fold v x₀ x = x := by
  obtain ⟨I, U, e, hc⟩ := hch
  exact fold_eq hv hc hin₀ (M := 1) (one_mem _) fun k _ => hin k

/-- A straight segment in the tetrahedron has a straight germ. -/
theorem foldGerm_of_straight (hv : AffineIndependent ℝ v) {z : ℝ → Point} {t η : ℝ} (hη : 0 < η)
    (hch : HasChart v (z t)) (hin : ∀ s ∈ Icc (t - η) (t + η), ∀ k, 0 ≤ bary v k (z s))
    {e : Point} (h : ∀ s ∈ Icc (t - η) (t + η), z s = z t + (s - t) • e) : FoldGerm v z t := by
  refine ⟨e, η, hη, fun s hs => h s ⟨hs.1, by linarith [hs.2]⟩, fun s hs => ?_⟩
  have hs' : s ∈ Icc (t - η) (t + η) := ⟨by linarith [hs.1], hs.2⟩
  rw [← h s hs']
  exact (fold_of_inside hv hch (hin t ⟨by linarith, by linarith⟩) (hin s hs')).symm

private theorem smul_sub_eq_of_dist {p x q : Point} {α β : ℝ} (hβ : 0 < β) (hα : 0 ≤ α)
    (h1 : dist p x ≤ α) (h2 : dist x q ≤ β) (h : dist p q = α + β) :
    β • (x - p) = α • (q - x) := by
  have h3 := dist_triangle p x q
  have e1 : dist p x = α := by linarith
  have e2 : dist x q = β := by linarith
  have hc : 0 < α + β := by linarith
  have h4 : x = AffineMap.lineMap p q (α / (α + β)) := by
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · rw [h, div_mul_cancel₀ _ hc.ne', e1]
    · rw [h, sub_mul, div_mul_cancel₀ _ hc.ne', e2]
      ring
  rw [AffineMap.lineMap_apply_module'] at h4
  have h5 : (α + β) • (x - p) = α • (q - p) := by
    conv_lhs => rw [h4]
    rw [add_sub_cancel_right, smul_smul, mul_div_cancel₀ _ hc.ne']
  linear_combination (norm := module) h5

/-- A path in the tetrahedron that has speed at most one and follows the image law at the time
`t` has a straight germ there. -/
theorem foldGerm_of_law (hv : AffineIndependent ℝ v) {z : ℝ → Point} {t η : ℝ} (hη : 0 < η)
    (hch : HasChart v (z t)) (hin : ∀ s ∈ Icc (t - η) (t + η), ∀ k, 0 ≤ bary v k (z s))
    (hlip : ∀ a ∈ Icc (t - η) (t + η), ∀ b ∈ Icc (t - η) (t + η), dist (z a) (z b) ≤ |a - b|)
    (hlaw : ∃ M ∈ contactGroup v (contactFaces v (z t)), ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Ioo (t - δ) t, ∀ u ∈ Ioo t (t + δ), dist (z s) (M (z u)) = u - s) :
    FoldGerm v z t := by
  obtain ⟨M, hM, δ₁, hδ₁, h₁⟩ := hlaw
  have ht : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
  have hfix : M (z t) = z t := by
    obtain ⟨I, U, e, hc⟩ := hch
    exact motion_fixes hc hM
  obtain ⟨d, hd, hdδ, hdη⟩ : ∃ d : ℝ, 0 < d ∧ d < δ₁ ∧ d ≤ η :=
    ⟨min (δ₁ / 2) η, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have key (s u : ℝ) (hs : s ∈ Ico (t - d) t) (hu : u ∈ Ioc t (t + d)) :
      (u - t) • (z t - z s) = (t - s) • (M (z u) - z t) := by
    refine smul_sub_eq_of_dist (by linarith [hu.1]) (by linarith [hs.2]) ?_ ?_ ?_
    · have h1 := hlip s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht
      rwa [abs_of_nonpos (by linarith [hs.2]), neg_sub] at h1
    · have h1 := hlip t ht u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [abs_of_nonpos (by linarith [hu.1]), neg_sub] at h1
      rwa [← M.dist_map, hfix] at h1
    · rw [h₁ s ⟨by linarith [hs.1], hs.2⟩ u ⟨hu.1, by linarith [hu.2]⟩]
      ring
  set e : Point := d⁻¹ • (M (z (t + d)) - z t) with he
  have hu0 : t + d ∈ Ioc t (t + d) := ⟨by linarith, le_rfl⟩
  have hs0 : t - d ∈ Ico (t - d) t := ⟨le_rfl, by linarith⟩
  have hleft (s : ℝ) (hs : s ∈ Ico (t - d) t) : z t - z s = (t - s) • e := by
    have h1 := key s (t + d) hs hu0
    rw [show t + d - t = d by ring] at h1
    calc z t - z s = d⁻¹ • d • (z t - z s) := by rw [inv_smul_smul₀ hd.ne']
      _ = (t - s) • e := by rw [h1, smul_comm]
  refine ⟨e, d, hd, fun s hs => ?_, fun u hu => ?_⟩
  · rcases hs.2.eq_or_lt with rfl | hst
    · simp
    have h1 := hleft s ⟨hs.1, hst⟩
    linear_combination (norm := module) -h1
  · have huI : u ∈ Icc (t - η) (t + η) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 : M (z u) = z t + (u - t) • e := by
      rcases hu.1.eq_or_lt with rfl | htu
      · simp [hfix]
      have h1 := key (t - d) u hs0 ⟨htu, hu.2⟩
      rw [hleft _ hs0, show t - (t - d) = d by ring, smul_comm] at h1
      have h3 := congrArg (fun z => d⁻¹ • z) h1
      simp only [inv_smul_smul₀ hd.ne'] at h3
      rw [h3]
      abel
    rw [← h2]
    have h4 := fold_of_inside hv hch (hin t ht) (hin u huI)
    obtain ⟨I, U, e, hc⟩ := hch
    rw [fold_motion hv hc (hin t ht) hM, h4]

/-- A periodic ray with the image law has a straight germ at every chart point. -/
theorem foldGerm_of_ray (hv : AffineIndependent ℝ v) {y : Path} (hy : PeriodicRay v L y)
    (hlaw : FollowsImageLaw v y) {t : ℝ} (hch : HasChart v (y t)) : FoldGerm v y t := by
  refine foldGerm_of_law hv one_pos hch (fun s _ => PeriodicRay.inside hy s)
    (fun a _ b _ => ?_) (hlaw t)
  have h1 := (lipschitz_of_periodicRay hy).dist_le_mul a b
  rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h1

/-- Straight germs are local. -/
theorem FoldGerm.congr {z z' : ℝ → Point} {t : ℝ} (h : FoldGerm v z t)
    (he : ∀ᶠ s in 𝓝 t, z' s = z s) : FoldGerm v z' t := by
  obtain ⟨e, δ, hδ, h1, h2⟩ := h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
  have h0 : z' t = z t := he.self_of_nhds
  have hm1 := min_le_left δ (r / 2)
  have hm2 := min_le_right δ (r / 2)
  refine ⟨e, min δ (r / 2), lt_min hδ (half_pos hr), fun s hs => ?_, fun s hs => ?_⟩
  · rw [hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]), h0]
    exact h1 s ⟨by linarith [hs.1], hs.2⟩
  · rw [hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]), h0]
    exact h2 s ⟨hs.1, by linarith [hs.2]⟩

/-- Straight germs are carried along by a change of the origin of time. -/
theorem FoldGerm.shift {z : ℝ → Point} {t a : ℝ} (h : FoldGerm v z (t + a)) :
    FoldGerm v (fun s => z (s + a)) t := by
  obtain ⟨e, δ, hδ, h1, h2⟩ := h
  refine ⟨e, δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
  · have h3 := h1 (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_add_right_eq_sub] at h3
  · have h3 := h2 (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_add_right_eq_sub] at h3

/-- A straight germ read backwards is a straight germ. -/
theorem FoldGerm.reverse (hv : AffineIndependent ℝ v) {z : ℝ → Point} {t η : ℝ} (hη : 0 < η)
    (hch : HasChart v (z t)) (hin : ∀ s ∈ Icc (t - η) t, ∀ k, 0 ≤ bary v k (z s))
    (h : FoldGerm v z t) : FoldGerm v (fun s => z (-s)) (-t) := by
  obtain ⟨e, δ, hδ, h1, h2⟩ := h
  have ht : ∀ k, 0 ≤ bary v k (z t) := hin t ⟨by linarith, le_rfl⟩
  obtain ⟨M, hM, δ', hδ', h3⟩ := exists_fold_side hv hch ht (z t) e
  have hfix : M (z t) = z t := by
    obtain ⟨I, U, f, hc⟩ := hch
    exact motion_fixes hc hM
  obtain ⟨m, hm, m1, m2, m3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ η ∧ m ≤ δ ∧ m ≤ δ' :=
    ⟨min η (min δ δ'), lt_min hη (lt_min hδ hδ'), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨-M.linearIsometryEquiv e, m, hm, fun s hs => ?_, fun s hs => ?_⟩
  · change z (-s) = z (- -t) + (s - -t) • -M.linearIsometryEquiv e
    rw [neg_neg, h2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      h3 (-s - t) ⟨by linarith [hs.2], by linarith [hs.1]⟩, motion_add, hfix, map_smul]
    module
  · have h4 := h1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h5 : z t + (s - -t) • -M.linearIsometryEquiv e = M (z (-s)) := by
      rw [h4, motion_add, hfix, map_smul]
      module
    have h6 := fold_of_inside hv hch ht (hin (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    change z (-s) = fold v (z (- -t)) (z (- -t) + (s - -t) • -M.linearIsometryEquiv e)
    rw [neg_neg, h5]
    obtain ⟨I, U, f, hc⟩ := hch
    rw [fold_motion hv hc ht hM, h6]

/-- **Uniqueness.** Two continuous paths with straight germs that agree on a first interval
agree up to the end. -/
theorem eqOn_of_foldGerm {z z' : ℝ → Point} {a b η : ℝ} (hη : 0 < η)
    (hc : ContinuousOn z (Icc a b)) (hc' : ContinuousOn z' (Icc a b))
    (hz : ∀ t ∈ Ioo a b, FoldGerm v z t) (hz' : ∀ t ∈ Ioo a b, FoldGerm v z' t)
    (h : ∀ s ∈ Icc a (a + η), z s = z' s) : EqOn z z' (Icc a b) := by
  by_contra hcon
  obtain ⟨r₀, hr₀, hne⟩ : ∃ r ∈ Icc a b, z r ≠ z' r := by
    simpa only [EqOn, not_forall, exists_prop] using hcon
  set B : Set ℝ := {r | r ∈ Icc a b ∧ z r ≠ z' r} with hB
  have hBn : B.Nonempty := ⟨r₀, hr₀, hne⟩
  have hBb : BddBelow B := ⟨a, fun r hr => hr.1.1⟩
  set T := sInf B with hT
  have hlow : a + η ≤ T := le_csInf hBn fun r hr => by
    by_contra! hlt
    exact hr.2 (h r ⟨hr.1.1, hlt.le⟩)
  have hTr : T ≤ r₀ := csInf_le hBb ⟨hr₀, hne⟩
  have hbefore : ∀ r ∈ Ico a T, z r = z' r := fun r hr => by
    by_contra hcon
    exact not_le.mpr hr.2 (csInf_le hBb ⟨⟨hr.1, by linarith [hr.2, hr₀.2]⟩, hcon⟩)
  have hTI : T ∈ Icc a b := ⟨by linarith, hTr.trans hr₀.2⟩
  have hTeq : z T = z' T := by
    have hsub : Ioo a T ⊆ Icc a b := fun r hr => ⟨hr.1.le, hr.2.le.trans hTI.2⟩
    have h1 : Tendsto z (𝓝[Ioo a T] T) (𝓝 (z T)) := (hc T hTI).mono hsub
    have h2 : Tendsto z' (𝓝[Ioo a T] T) (𝓝 (z' T)) := (hc' T hTI).mono hsub
    have : (𝓝[Ioo a T] T).NeBot := right_nhdsWithin_Ioo_neBot (by linarith)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hbefore r ⟨hr.1.le, hr.2⟩
  have hTb : T < b := by
    refine (hTr.lt_of_ne fun he => ?_).trans_le hr₀.2
    exact hne (he ▸ hTeq)
  have hTo : T ∈ Ioo a b := ⟨by linarith, hTb⟩
  obtain ⟨e, δ, hδ, h1, h2⟩ := hz T hTo
  obtain ⟨e', δ', hδ', h1', h2'⟩ := hz' T hTo
  set m := min η (min δ δ') with hm
  have hm0 : 0 < m := lt_min hη (lt_min hδ hδ')
  have m1 : m ≤ η := min_le_left _ _
  have m2 : m ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  have hee : e = e' := by
    have g1 := h1 (T - m) ⟨by linarith, by linarith⟩
    have g2 := h1' (T - m) ⟨by linarith, by linarith⟩
    rw [hbefore (T - m) ⟨by linarith, by linarith⟩, g2, hTeq] at g1
    have g3 := add_left_cancel g1
    rw [show T - m - T = -m by ring] at g3
    exact (smul_right_injective Point (neg_ne_zero.mpr hm0.ne') g3).symm
  have hle : T + m ≤ T := le_csInf hBn fun r hr => by
    by_contra! hlt
    have hrT : T ≤ r := csInf_le hBb hr
    refine hr.2 ?_
    rw [h2 r ⟨hrT, by linarith⟩, h2' r ⟨hrT, by linarith⟩, hTeq, hee]
  linarith

end HearingTetrahedra.Wave.OrbitCover
