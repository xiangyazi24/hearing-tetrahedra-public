import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedNondegenerate
import HearingTetrahedra.FirstActive.Collinear

/-!
# Retraced contact sets and their canonical metric traversal

A positive-length collinear contact cycle has two extreme endpoints. A 1-Lipschitz periodic path
of period twice their distance that visits both is a metric traversal of the corresponding
retraced segment. This does not identify the intermediate third corner.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- A positive-length collinear contact cycle has extreme endpoints, with the
whole contact set equal to their segment and perimeter twice their distance. -/
theorem collinear_contact_data {q : Triple} {L : ℝ} (hL : 0 < L)
    (hc : CollinearTriple q) (hp : trianglePerimeter q = L) :
    ∃ A B : Point, A ≠ B ∧ contactSet q = segment ℝ A B ∧
      trianglePerimeter q = 2 * dist A B ∧
      ∃ i k : Fin 3, A = corner q i ∧ B = corner q k := by
  obtain ⟨i,j,k,hij,hjk,hik,hseg⟩ := hc
  let A := corner q i
  let B := corner q k
  have hmem : ∀ m : Fin 3, corner q m ∈ segment ℝ A B := by
    have hm : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
      intro m
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
    intro m
    rcases hm m with rfl | rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact hseg
    · exact right_mem_segment ℝ _ _
  have hAi : A ∈ ({q.1,q.2.1,q.2.2} : Set Point) := by
    dsimp [A,corner]
    fin_cases i <;> simp
  have hBk : B ∈ ({q.1,q.2.1,q.2.2} : Set Point) := by
    dsimp [B,corner]
    fin_cases k <;> simp
  have hull : contactSet q = segment ℝ A B := by
    apply Subset.antisymm
    · apply convexHull_min
      · intro P hP
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hP
        rcases hP with rfl | rfl | rfl
        · exact hmem 0
        · exact hmem 1
        · exact hmem 2
      · exact convex_segment A B
    · exact segment_subset_convexHull hAi hBk
  have hsum : dist A (corner q j) + dist (corner q j) B = dist A B :=
    dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hseg)
  have hper : trianglePerimeter q = 2 * dist A B := by
    rw [trianglePerimeter_perm q hij hik hjk]
    dsimp [A,B] at hsum ⊢
    linarith
  have hne : A ≠ B := by
    apply dist_pos.mp
    by_contra hn
    have hz : dist A B = 0 := le_antisymm (le_of_not_gt hn) dist_nonneg
    rw [hz] at hper
    linarith
  exact ⟨A,B,hne,hull,hper,i,k,rfl,rfl⟩

/-- Each corner of a metric contact traversal occurs at some time. -/
theorem exists_corner_visit {y : Path} {L : ℝ} {q : Triple}
    (hq : MetricTrianglePath y L q) (i : Fin 3) : ∃ t : ℝ, y t = corner q i := by
  obtain ⟨t₀,t₁,t₂,_,_,_,h0,h1,h2,_⟩ := hq
  fin_cases i
  · exact ⟨t₀,h0⟩
  · exact ⟨t₁,h1⟩
  · exact ⟨t₂,h2⟩

/-- A 1-Lipschitz periodic path of the least possible endpoint period has a
canonical retraced metric traversal from the first endpoint. -/
theorem metricTrianglePath_of_endpoint {y : Path} {L : ℝ} {A B : Point}
    (hy : Function.Periodic y L) (hL : 0 < L) (hper : L = 2 * dist A B)
    (hlip : LipschitzWith 1 y) {a : ℝ} (ha : y a = A) (hB : ∃ t : ℝ, y t = B) :
    MetricTrianglePath y L (A,B,A) := by
  obtain ⟨b,hb⟩ := hB
  let d := dist A B
  let r := toIcoMod hL a b
  have hr : r ∈ Ico a (a+L) := toIcoMod_mem_Ico hL a b
  have hrdef : r = b-toIcoDiv hL a b • L := rfl
  have hyr : y r = B := by
    rw [hrdef]
    exact (hy.sub_zsmul_eq _).trans hb
  have hdpos : 0 < d := by
    have hnn : 0 ≤ d := dist_nonneg
    by_contra hn
    have hd : d = 0 := le_antisymm (le_of_not_gt hn) hnn
    have hd' : dist A B = 0 := by simpa [d] using hd
    rw [hd'] at hper
    linarith
  have h₁ : d ≤ r-a := by
    have H := dist_le_of_lipschitz hlip a r
    rw [ha,hyr] at H
    have he : |a-r| = r-a := by rw [abs_of_nonpos (by linarith [hr.1])]; ring
    change dist A B ≤ r-a
    rwa [he] at H
  have h₂ : d ≤ a+L-r := by
    have H := dist_le_of_lipschitz hlip r (a+L)
    rw [hyr,(hy a).trans ha] at H
    have he : |r-(a+L)| = a+L-r := by rw [abs_of_nonpos (by linarith [hr.2.le])]; ring
    rw [he] at H
    simpa [dist_comm] using H
  have hsum : (r-a)+(a+L-r) = 2*d := by rw [hper]; ring
  have e₁ : d = r-a := by linarith
  have e₂ : d = a+L-r := by linarith
  refine ⟨a,r,a+L,hr.1,hr.2.le,by linarith,ha,hyr,(hy a).trans ha,?_,?_,?_⟩
  · exact metricArc_of_lipschitz hlip ha hyr (by dsimp [d] at e₁; exact e₁)
  · exact metricArc_of_lipschitz hlip hyr ((hy a).trans ha) (by
      dsimp [d] at e₂
      simpa [dist_comm] using e₂)
  · exact metricArc_of_lipschitz hlip ((hy a).trans ha) ((hy a).trans ha) (by simp)

/-- Nondegenerate segments with the same diameter have the same endpoint pair,
up to exchanging the endpoints. -/
theorem endpoint_pair_of_segment_eq {A B C D : Point} (hAB : A ≠ B)
    (hseg : segment ℝ A B = segment ℝ C D) (hlen : dist C D = dist A B) :
    (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  have hC : C ∈ segment ℝ A B := by rw [hseg]; exact left_mem_segment ℝ _ _
  have hD : D ∈ segment ℝ A B := by rw [hseg]; exact right_mem_segment ℝ _ _
  obtain ⟨a,b,ha,hb,hab,hC⟩ := hC
  obtain ⟨c,d,hc,hd,hcd,hD⟩ := hD
  have hCe : C = AffineMap.lineMap A B b := by
    have ha1 : a = 1-b := by linarith
    rw [AffineMap.lineMap_apply,← hC,ha1]
    simp only [vadd_eq_add,vsub_eq_sub,smul_sub,sub_smul,one_smul]
    abel
  have hDe : D = AffineMap.lineMap A B d := by
    have hc1 : c = 1-d := by linarith
    rw [AffineMap.lineMap_apply,← hD,hc1]
    simp only [vadd_eq_add,vsub_eq_sub,smul_sub,sub_smul,one_smul]
    abel
  rw [hCe,hDe,dist_lineMap_lineMap] at hlen
  have hp : 0 < dist A B := dist_pos.mpr hAB
  have he : dist A B * |b-d| = dist A B * 1 := by
    calc
      _ = |b-d| * dist A B := by ring
      _ = dist A B := hlen
      _ = _ := by ring
  have habs : |b-d| = 1 := mul_left_cancel₀ hp.ne' he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp habs with h | h
  · right
    have hb1 : b = 1 := by linarith
    have hd0 : d = 0 := by linarith
    rw [hb1] at hCe
    rw [hd0] at hDe
    simp at hCe hDe
    exact ⟨hCe,hDe⟩
  · left
    have hb0 : b = 0 := by linarith
    have hd1 : d = 1 := by linarith
    rw [hb0] at hCe
    rw [hd1] at hDe
    simp at hCe hDe
    exact ⟨hCe,hDe⟩

/-- Two collinear metric traversals with the same contact hull determine the
same carrier, without any identification of their intermediate corners. -/
theorem carrierOf_eq_of_collinear {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L) (hz : z ∈ rays v L)
    {q u : Triple} (hyq : MetricTrianglePath y L q) (hzu : MetricTrianglePath z L u)
    (hq : CollinearTriple q) (hu : CollinearTriple u)
    (hcontact : contactSet q = contactSet u)
    (hpq : trianglePerimeter q = L) (hpu : trianglePerimeter u = L)
    (hlip : ∀ w ∈ rays v L, LipschitzWith 1 w)
    (hshift : ∀ w ∈ rays v L, ∀ c, shiftPath w c ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L) (hL : 0 < L) :
    carrierOf v L y = carrierOf v L z := by
  obtain ⟨A,B,hAB,hQA,hQB,i,k,rfl,rfl⟩ := collinear_contact_data hL hq hpq
  obtain ⟨C,D,hCD,hUC,hUD,i',k',rfl,rfl⟩ := collinear_contact_data hL hu hpu
  have hseg : segment ℝ (corner q i) (corner q k) = segment ℝ (corner u i') (corner u k') :=
    hQA.symm.trans (hcontact.trans hUC)
  have hlen : dist (corner u i') (corner u k') = dist (corner q i) (corner q k) := by
    calc
      _ = trianglePerimeter u / 2 := by rw [hUD]; ring
      _ = L / 2 := by rw [hpu]
      _ = trianglePerimeter q / 2 := by rw [hpq]
      _ = _ := by rw [hQB]; ring
  have hpair := endpoint_pair_of_segment_eq hAB hseg hlen
  obtain ⟨a,ha⟩ := exists_corner_visit hyq i
  have hyB := exists_corner_visit hyq k
  obtain ⟨c,hc⟩ := exists_corner_visit hzu i'
  obtain ⟨d,hd⟩ := exists_corner_visit hzu k'
  have hyM : MetricTrianglePath y L (corner q i,corner q k,corner q i) :=
    metricTrianglePath_of_endpoint (PeriodicRay.periodic hy) hL (hpq.symm.trans hQB)
      (hlip y hy) ha hyB
  rcases hpair with h | h
  · rcases h with ⟨hCi,hDk⟩
    have hzM0 : MetricTrianglePath z L (corner u i',corner u k',corner u i') :=
      metricTrianglePath_of_endpoint (PeriodicRay.periodic hz) hL (hpu.symm.trans hUD)
        (hlip z hz) hc ⟨d,hd⟩
    have hzM : MetricTrianglePath z L (corner q i,corner q k,corner q i) := by
      rwa [hCi,hDk] at hzM0
    exact carrierOf_eq_of_sameTriangle hy hz hyM hzM hshift hrev hL
  · rcases h with ⟨hCk,hDi⟩
    have hzM0 : MetricTrianglePath z L (corner u k',corner u i',corner u k') :=
      metricTrianglePath_of_endpoint (PeriodicRay.periodic hz) hL
        (hpu.symm.trans (by simpa [dist_comm] using hUD)) (hlip z hz) hd ⟨c,hc⟩
    have hzM : MetricTrianglePath z L (corner q i,corner q k,corner q i) := by
      rwa [hCk,hDi] at hzM0
    exact carrierOf_eq_of_sameTriangle hy hz hyM hzM hshift hrev hL

end HearingTetrahedra.Wave.PeriodicTrace
