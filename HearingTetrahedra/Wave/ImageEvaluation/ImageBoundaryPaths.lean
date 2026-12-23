import HearingTetrahedra.Wave.ImageEvaluation.ImageBoundaryTurns
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawEdges
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed paths on the boundary of a tetrahedron

A periodic ray that lies on the boundary at all times visits all faces. If it does not visit two
opposite edges and visits no vertex, then it stays in one face and visits the three sides of this
face. If all edges that it visits have right openings, it cannot exist.
-/

noncomputable section

open Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path}

/-- The ray visits a common point of two faces. -/
def Meets (v : Fin 4 → Point) (y : Path) (i j : Face) : Prop :=
  ∃ t, bary v i (y t) = 0 ∧ bary v j (y t) = 0

/-- Meeting two faces at a common point is symmetric. -/
theorem Meets.symm {i j : Face} (h : Meets v y i j) : Meets v y j i := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h2, h1⟩

private theorem dist_le_sub (hy : PeriodicRay v L y) {a b : ℝ} (hab : a ≤ b) :
    dist (y a) (y b) ≤ b - a := by
  have h := (lipschitz_of_periodicRay hy).dist_le_mul a b
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h

/-- Three points of a closed path have perimeter at most the period. -/
theorem perimeter_le_period (hL : 0 < L) (hy : PeriodicRay v L y) (r s t : ℝ) :
    dist (y r) (y s) + dist (y s) (y t) + dist (y t) (y r) ≤ L := by
  have hper := PeriodicRay.periodic hy
  have key {a b : ℝ} (ha : a ∈ Ico r (r + L)) (hb : b ∈ Ico r (r + L)) (hab : a ≤ b) :
      dist (y r) (y a) + dist (y a) (y b) + dist (y b) (y r) ≤ L := by
    have h1 := dist_le_sub hy ha.1
    have h2 := dist_le_sub hy hab
    have h3 := dist_le_sub hy hb.2.le
    rw [hper r] at h3
    linarith
  obtain ⟨a, ha, hsa⟩ := hper.exists_mem_Ico hL s r
  obtain ⟨b, hb, htb⟩ := hper.exists_mem_Ico hL t r
  rw [hsa, htb]
  rcases le_total a b with h | h
  · exact key ha hb h
  · have h1 := key hb ha h
    rw [dist_comm (y r) (y a), dist_comm (y a) (y b), dist_comm (y b) (y r)]
    linarith

/-- Two points of a closed path have distance at most half the period. -/
theorem dist_le_half_period (hL : 0 < L) (hy : PeriodicRay v L y) (s t : ℝ) :
    dist (y s) (y t) ≤ L / 2 := by
  have h := perimeter_le_period hL hy s t t
  rw [dist_self, dist_comm (y t) (y s)] at h
  linarith

/-- If two points of a closed path have distance half the period, the path visits their
midpoint. -/
theorem exists_midpoint (hL : 0 < L) (hy : PeriodicRay v L y) {s t : ℝ}
    (h : L / 2 ≤ dist (y s) (y t)) : ∃ m, y m = midpoint ℝ (y s) (y t) := by
  have hper := PeriodicRay.periodic hy
  obtain ⟨t', ht, he⟩ := hper.exists_mem_Ico hL t s
  rw [he] at h ⊢
  have h1 := dist_le_sub hy ht.1
  have h2 := dist_le_sub hy ht.2.le
  rw [hper s, dist_comm] at h2
  have ht' : t' = s + L / 2 := by linarith
  subst ht'
  have h3 := dist_le_sub hy (show s ≤ s + L / 4 by linarith)
  have h4 := dist_le_sub hy (show s + L / 4 ≤ s + L / 2 by linarith)
  have h5 := dist_triangle (y s) (y (s + L / 4)) (y (s + L / 2))
  refine ⟨s + L / 4, eq_midpoint_of_dist_eq_half ?_ ?_⟩ <;> linarith

/-- The coordinates of a midpoint. -/
theorem bary_midpoint (k : Face) (p q : Point) :
    bary v k (midpoint ℝ p q) = (bary v k p + bary v k q) / 2 := by
  rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, OrbitCover.bary_combination k p q (by norm_num)]
  ring

/-- A boundary path visits a common point of a face in `S` and a face outside `S`, if `S` is
neither empty nor the set of all faces. -/
theorem exists_meets (hvis : ∀ i, ∃ t, bary v i (y t) = 0)
    (hbd : ∀ t, ∃ k, bary v k (y t) = 0) {S : Finset Face} {a b : Face} (ha : a ∈ S)
    (hb : b ∉ S) : ∃ i ∈ S, ∃ j ∉ S, Meets v y i j := by
  have hc (k : Face) : IsClosed {t | bary v k (y t) = 0} :=
    isClosed_eq ((continuous_bary k).comp y.continuous) continuous_const
  have h1 : IsClosed (⋃ k ∈ S, {t | bary v k (y t) = 0}) :=
    isClosed_biUnion_finset fun k _ => hc k
  have h2 : IsClosed (⋃ k ∈ Sᶜ, {t | bary v k (y t) = 0}) :=
    isClosed_biUnion_finset fun k _ => hc k
  obtain ⟨s, hs⟩ := hvis a
  obtain ⟨t, ht⟩ := hvis b
  obtain ⟨r, -, hr1, hr2⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ (α := ℝ)) _ _ h1 h2 (fun u _ => by
      obtain ⟨k, hk⟩ := hbd u
      by_cases hkS : k ∈ S
      · exact Or.inl (mem_iUnion₂.mpr ⟨k, hkS, hk⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_compl.mpr hkS, hk⟩))
    ⟨s, mem_univ _, mem_iUnion₂.mpr ⟨a, ha, hs⟩⟩
    ⟨t, mem_univ _, mem_iUnion₂.mpr ⟨b, Finset.mem_compl.mpr hb, ht⟩⟩
  obtain ⟨i, hi, hri⟩ := mem_iUnion₂.mp hr1
  obtain ⟨j, hj, hrj⟩ := mem_iUnion₂.mp hr2
  exact ⟨i, hi, j, Finset.mem_compl.mp hj, r, hri, hrj⟩

private theorem two_others :
    ∀ i j : Face, i ≠ j → ∃ k l : Face, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  decide

/-- Two distinct faces are completed by two others. -/
theorem exists_four {i j : Face} (h : i ≠ j) : ∃ k l, Four i j k l := by
  obtain ⟨k, l, h1, h2, h3, h4, h5⟩ := two_others i j h
  exact ⟨k, l, h, h1.symm, h3.symm, h2.symm, h4.symm, h5⟩

private theorem star_of_path {E : Face → Face → Prop} (symm : ∀ i j, E i j → E j i)
    (conn : ∀ (S : Finset Face) (a b : Face), a ∈ S → b ∉ S → ∃ i ∈ S, ∃ j ∉ S, E i j)
    (disj : ∀ a b c d, Four a b c d → E a b → ¬ E c d) {a b c d : Face} (f : Four a b c d)
    (h1 : E a b) (h2 : E a c) :
    ∀ i, i ≠ a → E a i ∧ ∀ j, j ≠ a → j ≠ i → ¬ E i j := by
  have n1 : ¬ E c d := disj a b c d f h1
  have n2 : ¬ E b d := disj a c b d ⟨f.ac, f.ab, f.ad, f.bc.symm, f.cd, f.bd⟩ h2
  have h3 : E a d := by
    obtain ⟨i, hi, j, hj, h⟩ := conn {d} d a (by simp) (by simpa using f.ad)
    rw [Finset.mem_singleton] at hi hj
    subst hi
    rcases f.cases j with rfl | rfl | rfl | rfl
    · exact symm _ _ h
    · exact absurd (symm _ _ h) n2
    · exact absurd (symm _ _ h) n1
    · exact absurd rfl hj
  have n3 : ¬ E b c := disj a d b c ⟨f.ad, f.ab, f.ac, f.bd.symm, f.cd.symm, f.bc⟩ h3
  have n1' : ¬ E d c := fun h => n1 (symm _ _ h)
  have n2' : ¬ E d b := fun h => n2 (symm _ _ h)
  have n3' : ¬ E c b := fun h => n3 (symm _ _ h)
  intro i hi
  rcases f.cases i with rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · refine ⟨h1, fun j hj hji => ?_⟩
    rcases f.cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj, absurd rfl hji, n3, n2]
  · refine ⟨h2, fun j hj hji => ?_⟩
    rcases f.cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj, n3', absurd rfl hji, n1]
  · refine ⟨h3, fun j hj hji => ?_⟩
    rcases f.cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj, n2', n1', absurd rfl hji]

/-- A connected graph on the four faces without two disjoint edges is a star. -/
private theorem exists_star {E : Face → Face → Prop} (symm : ∀ i j, E i j → E j i)
    (conn : ∀ (S : Finset Face) (a b : Face), a ∈ S → b ∉ S → ∃ i ∈ S, ∃ j ∉ S, E i j)
    (disj : ∀ a b c d, Four a b c d → E a b → ¬ E c d) :
    ∃ k, ∀ i, i ≠ k → E k i ∧ ∀ j, j ≠ k → j ≠ i → ¬ E i j := by
  obtain ⟨a, ha, b, hb, h1⟩ := conn {0} 0 1 (by simp) (by simp)
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  obtain ⟨c, d, f⟩ := exists_four hab
  obtain ⟨x, hx, z, hz, h2⟩ := conn {a, b} a c (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f.ac.symm, f.bc.symm⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hz
  have f1 : Four a b d c := ⟨f.ab, f.ad, f.ac, f.bd, f.bc, f.cd.symm⟩
  have f2 : Four b a c d := ⟨f.ab.symm, f.bc, f.bd, f.ac, f.ad, f.cd⟩
  have f3 : Four b a d c := ⟨f.ab.symm, f.bd, f.bc, f.ad, f.ac, f.cd.symm⟩
  rcases hx with rfl | rfl <;> rcases f.cases z with rfl | rfl | rfl | rfl
  · exact absurd rfl hz.1
  · exact absurd rfl hz.2
  · exact ⟨_, star_of_path symm conn disj f h1 h2⟩
  · exact ⟨_, star_of_path symm conn disj f1 h1 h2⟩
  · exact absurd rfl hz.1
  · exact absurd rfl hz.2
  · exact ⟨_, star_of_path symm conn disj f2 (symm _ _ h1) h2⟩
  · exact ⟨_, star_of_path symm conn disj f3 (symm _ _ h1) h2⟩

/-- An excursion from the face `k` inside another face does not exist. -/
private theorem no_excursion (hy : PeriodicRay v L y) {k i : Face} (hik : i ≠ k) {s₁ s₂ : ℝ}
    (hs : s₁ < s₂) (h₁ : bary v k (y s₁) = 0) (h₂ : bary v k (y s₂) = 0)
    (hin : ∀ t ∈ Ioo s₁ s₂, bary v i (y t) = 0 ∧ ∀ j, j ≠ i → 0 < bary v j (y t)) : False := by
  have hstep : ∀ a ∈ Ioo s₁ s₂, ∀ b ∈ Ioo a s₂, dist (y a) (y b) = b - a := by
    intro a ha b hb
    have hmem : ∀ t ∈ Icc a b, t ∈ Ioo s₁ s₂ := fun t ht =>
      ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    obtain ⟨p, hp, -, hline⟩ := exists_uniform_of_on_faces (J := {i}) hy hb.1 le_rfl
      (fun t ht j hj => (hin t (hmem t ht)).2 j (by simpa using hj))
      (fun t ht j hj => by
        rw [Finset.mem_singleton] at hj
        exact hj ▸ (hin t (hmem t ht)).1)
    rw [hline b ⟨hb.1.le, le_rfl⟩, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hp,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hb.1])]
  have hstep' : ∀ a ∈ Ioo s₁ s₂, dist (y a) (y s₂) = s₂ - a := by
    intro a ha
    have hc : IsClosed {b | dist (y a) (y b) = b - a} :=
      isClosed_eq (continuous_const.dist y.continuous) (continuous_id.sub continuous_const)
    have h := closure_minimal (show Ioo a s₂ ⊆ {b | dist (y a) (y b) = b - a} from hstep a ha) hc
    rw [closure_Ioo ha.2.ne] at h
    exact h ⟨ha.2.le, le_rfl⟩
  have hall : dist (y s₁) (y s₂) = s₂ - s₁ := by
    have hc : IsClosed {a | dist (y a) (y s₂) = s₂ - a} :=
      isClosed_eq (y.continuous.dist continuous_const) (continuous_const.sub continuous_id)
    have h := closure_minimal (show Ioo s₁ s₂ ⊆ {a | dist (y a) (y s₂) = s₂ - a} from hstep') hc
    rw [closure_Ioo hs.ne] at h
    exact h ⟨le_rfl, hs.le⟩
  have hm : (s₁ + s₂) / 2 ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have h3 := eq_lineMap_of_dist (lipschitz_of_periodicRay hy) hall _ ⟨hm.1.le, hm.2.le⟩
  have h4 := (hin _ hm).2 k hik.symm
  rw [h3, AffineMap.lineMap_apply_module, OrbitCover.bary_combination k _ _ (by ring), h₁, h₂, mul_zero,
    mul_zero, add_zero] at h4
  exact lt_irrefl _ h4

/-- **One face.** A periodic ray on the boundary that visits all faces, but no two opposite edges,
lies in one face and meets the three sides of this face. -/
theorem exists_face_of_boundary (hL : 0 < L) (hy : PeriodicRay v L y)
    (hvis : ∀ i, ∃ t, bary v i (y t) = 0) (hbd : ∀ t, ∃ k, bary v k (y t) = 0)
    (hopp : ∀ a b c d, Four a b c d → Meets v y a b → ¬ Meets v y c d) :
    ∃ k, (∀ t, bary v k (y t) = 0) ∧ ∀ i, i ≠ k → Meets v y k i := by
  obtain ⟨k, hk⟩ := exists_star (E := Meets v y) (fun _ _ => Meets.symm)
    (fun _ _ _ ha hb => exists_meets hvis hbd ha hb) hopp
  refine ⟨k, fun t₀ => ?_, fun i hi => (hk i hi).1⟩
  by_contra h₀
  have hper := PeriodicRay.periodic hy
  have hc (j : Face) : IsClosed {t | bary v j (y t) = 0} :=
    isClosed_eq ((continuous_bary j).comp y.continuous) continuous_const
  obtain ⟨r, hr⟩ := hvis k
  obtain ⟨a, ha, hra⟩ := hper.exists_mem_Ico hL r (t₀ - L)
  obtain ⟨b, hb, hrb⟩ := hper.exists_mem_Ico hL r t₀
  rw [hra] at hr
  have hrb' : bary v k (y b) = 0 := by rw [← hrb, hra, hr]
  have hC1 : IsCompact (Icc a t₀ ∩ {t | bary v k (y t) = 0}) := isCompact_Icc.inter_right (hc k)
  have hC2 : IsCompact (Icc t₀ b ∩ {t | bary v k (y t) = 0}) := isCompact_Icc.inter_right (hc k)
  obtain ⟨s₁, hs₁, hmax⟩ := hC1.exists_isGreatest ⟨a, ⟨le_rfl, by linarith [ha.2]⟩, hr⟩
  obtain ⟨s₂, hs₂, hmin⟩ := hC2.exists_isLeast ⟨b, ⟨hb.1, le_rfl⟩, hrb'⟩
  have hlt1 : s₁ < t₀ := hs₁.1.2.lt_of_ne fun h => h₀ (h ▸ hs₁.2)
  have hlt2 : t₀ < s₂ := hs₂.1.1.lt_of_ne fun h => h₀ (h ▸ hs₂.2)
  have hnot : ∀ t ∈ Ioo s₁ s₂, bary v k (y t) ≠ 0 := by
    intro t ht h
    rcases le_total t t₀ with h1 | h1
    · exact ht.1.not_ge (hmax ⟨⟨hs₁.1.1.trans ht.1.le, h1⟩, h⟩)
    · exact ht.2.not_ge (hmin ⟨⟨h1, ht.2.le.trans hs₂.1.2⟩, h⟩)
  obtain ⟨i, hi⟩ := hbd t₀
  have hik : i ≠ k := fun h => h₀ (h ▸ hi)
  have hother : ∀ t ∈ Ioo s₁ s₂, ∀ j, j ≠ i → bary v j (y t) ≠ 0 := by
    intro t ht j hji hj
    have hjk : j ≠ k := fun h => hnot t ht (h ▸ hj)
    have hB : IsClosed (⋃ m ∈ (Finset.univ.erase i : Finset Face), {t | bary v m (y t) = 0}) :=
      isClosed_biUnion_finset fun m _ => hc m
    obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Ioo (a := s₁) (b := s₂)) _ _ (hc i) hB (fun u _ => by
        obtain ⟨m, hm⟩ := hbd u
        by_cases hmi : m = i
        · exact Or.inl (hmi ▸ hm)
        · exact Or.inr (mem_iUnion₂.mpr ⟨m, by simp [hmi], hm⟩))
      ⟨t₀, ⟨hlt1, hlt2⟩, hi⟩ ⟨t, ht, mem_iUnion₂.mpr ⟨j, by simp [hji], hj⟩⟩
    obtain ⟨m, hm, hum⟩ := mem_iUnion₂.mp hu2
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    exact (hk i hik).2 m (fun h => hnot u hu (h ▸ hum)) hmi ⟨u, hu1, hum⟩
  refine no_excursion hy hik (hlt1.trans hlt2) hs₁.2 hs₂.2 fun t ht => ⟨?_, fun j hj =>
    (PeriodicRay.inside hy t j).lt_of_ne' (hother t ht j hj)⟩
  obtain ⟨m, hm⟩ := hbd t
  by_cases hmi : m = i
  · exact hmi ▸ hm
  · exact absurd hm (hother t ht m hmi)

/-- **Right openings.** A periodic ray with the image law that visits all faces and does not run
along an edge leaves the boundary, if all edges that it visits have right openings. -/
theorem false_of_right_openings (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (hoff : OffEdges v y)
    (hvis : ∀ i, ∃ t, bary v i (y t) = 0) (hbd : ∀ t, ∃ k, bary v k (y t) = 0)
    (hright : ∀ i j, i ≠ j → Meets v y i j → ⟪grad v i, grad v j⟫ = 0) : False := by
  have hper := PeriodicRay.periodic hy
  obtain ⟨t₀, -, hcard⟩ := hoff 0 1 one_pos
  obtain ⟨k, hk⟩ := hbd t₀
  have hc : IsClosed {t | bary v k (y t) = 0} :=
    isClosed_eq ((continuous_bary k).comp y.continuous) continuous_const
  -- near a point in the face `k` only
  have honly : ∀ t, bary v k (y t) = 0 → (∀ j, j ≠ k → bary v j (y t) ≠ 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo t (t + δ), bary v k (y s) = 0 := by
    intro t ht hj
    have h1 : ∀ᶠ s in 𝓝 t, ∀ j, j ≠ k → bary v j (y s) ≠ 0 := by
      refine Filter.eventually_all.mpr fun j => ?_
      by_cases hjk : j = k
      · exact Filter.Eventually.of_forall fun s h => absurd hjk h
      · filter_upwards [((continuous_bary j).comp y.continuous).continuousAt.eventually_ne
          (hj j hjk)] with s hs _
        exact hs
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨δ, hδ, fun s hs => ?_⟩
    obtain ⟨m, hm⟩ := hbd s
    by_cases hmk : m = k
    · exact hmk ▸ hm
    · refine absurd hm (h2 (y := s) ?_ m hmk)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
  have hfirst : ∀ j, j ≠ k → bary v j (y t₀) ≠ 0 := by
    intro j hj h
    have h1 : ({k, j} : Finset Face) ⊆ contactFaces v (y t₀) := by
      intro m hm
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      exacts [mem_contactFaces.mpr hk, mem_contactFaces.mpr h]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_pair hj.symm] at h2
    omega
  have hall : ∀ t, t₀ ≤ t → bary v k (y t) = 0 := by
    intro t₁ ht₁
    by_contra hbad
    let S : Set ℝ := {T | T ∈ Icc t₀ t₁ ∧ ∀ t ∈ Icc t₀ T, bary v k (y t) = 0}
    have h0S : t₀ ∈ S := ⟨⟨le_rfl, ht₁⟩, fun t ht => by rwa [le_antisymm ht.2 ht.1]⟩
    have hbdd : BddAbove S := ⟨t₁, fun T hT => hT.1.2⟩
    set T := sSup S with hT
    have h0T : t₀ ≤ T := le_csSup hbdd h0S
    have hTt : T ≤ t₁ := csSup_le ⟨t₀, h0S⟩ fun u hu => hu.1.2
    have hlt : ∀ t ∈ Ico t₀ T, bary v k (y t) = 0 := by
      intro t ht
      obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨t₀, h0S⟩ ht.2
      exact hu.2 t ⟨ht.1, htu.le⟩
    have hle : ∀ t ∈ Icc t₀ T, bary v k (y t) = 0 := by
      intro t ht
      rcases h0T.eq_or_lt with h | h
      · rwa [show t = t₀ by linarith [ht.1, ht.2]]
      · have h1 := closure_minimal (show Ico t₀ T ⊆ {t | bary v k (y t) = 0} from hlt) hc
        rw [closure_Ico h.ne] at h1
        exact h1 ht
    have hTT := hle T ⟨h0T, le_rfl⟩
    have hTlt : T < t₁ := hTt.lt_of_ne fun h => hbad (h ▸ hTT)
    obtain ⟨δ, hδ, hafter⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo T (T + δ), bary v k (y s) = 0 := by
      by_cases h : ∀ j, j ≠ k → bary v j (y T) ≠ 0
      · exact honly T hTT h
      push Not at h
      obtain ⟨j, hj, hjT⟩ := h
      have h0 : t₀ < T := h0T.lt_of_ne fun h1 => hfirst j hj (h1 ▸ hjT)
      exact face_after_right hv hy hlaw (d := T - t₀) (by linarith) hTT
        (fun i hi hik => hright k i hik.symm ⟨T, hTT, mem_contactFaces.mp hi⟩)
        fun t ht => hlt t ⟨by linarith [ht.1], ht.2⟩
    have hr : 0 < min (δ / 2) (t₁ - T) := lt_min (by linarith) (by linarith)
    have hmem : T + min (δ / 2) (t₁ - T) ∈ S := by
      refine ⟨⟨by linarith, by linarith [min_le_right (δ / 2) (t₁ - T)]⟩, fun t ht => ?_⟩
      rcases le_or_gt t T with h1 | h1
      · exact hle t ⟨ht.1, h1⟩
      · exact hafter t ⟨h1, by linarith [ht.2, min_le_left (δ / 2) (t₁ - T)]⟩
    have := le_csSup hbdd hmem
    linarith
  have horth : ∀ i, i ≠ k → ⟪grad v k, grad v i⟫ = 0 := by
    intro i hi
    obtain ⟨t, ht⟩ := hvis i
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico hL t t₀
    exact hright k i hi.symm ⟨t', hall t' ht'.1, he ▸ ht⟩
  have hsum : ⟪grad v k, ∑ i, grad v i⟫ = ⟪grad v k, grad v k⟫ := by
    rw [inner_sum]
    exact Finset.sum_eq_single k (fun i _ hi => horth i hi) (by simp)
  rw [grad_sum, inner_zero_right] at hsum
  exact OrbitCover.grad_ne_zero hv k (inner_self_eq_zero.mp hsum.symm)

end HearingTetrahedra.Wave.ImageEvaluation
