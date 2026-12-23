import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.ActiveContacts
import HearingTetrahedra.Wave.ImageEvaluation.CapImages
import HearingTetrahedra.Wave.ImageEvaluation.RayCharts
import HearingTetrahedra.Wave.ImageEvaluation.VertexLength

/-!
# Charts off the active edges

Off the active edges, and at vertices with two right angles, the tetrahedron agrees near every
point with the chamber of a finite reflection group that fixes the point.
-/

noncomputable section

open Set TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path}

private theorem contactFaces_iff {x : Point} {k : Face} :
    k ∈ contactFaces v x ↔ bary v k x = 0 := by
  simp [contactFaces]

private theorem opening (hv : AffineIndependent ℝ v) {k l : Face} (hkl : k ≠ l)
    (h : ¬ ActiveEdge v k l) : ∃ n : ℕ, 1 ≤ n ∧ dihedral v k l = Real.pi / (n + 1) := by
  have h1 : ImageAngle (dihedral v k l) := by
    by_contra h2
    exact h ⟨hkl, h2⟩
  obtain ⟨r, hr, he⟩ := h1
  have h2 := (dihedral_mem_Ioo v hv k l hkl).2
  have h3 : r ≠ 1 := by
    rintro rfl
    rw [he, Nat.cast_one, div_one] at h2
    exact lt_irrefl _ h2
  refine ⟨r - 1, by omega, ?_⟩
  rw [he]
  congr 1
  rw [Nat.cast_sub hr]
  push_cast
  ring

private theorem two_others : ∀ i j : Face, i ≠ j → ∃ k l : Face, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
    k ≠ l ∧ ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide

private theorem offFaces_eq {x : Point} {S : Set Point}
    (h : ∀ w, w ∈ S ↔ ∀ k, bary v k x ≠ 0 → 0 < bary v k w) :
    offFaces v (contactFaces v x) = S := by
  ext w
  rw [h]
  exact forall_congr' fun k => by rw [Finset.mem_coe, contactFaces_iff]

private theorem chart_inside (hv : AffineIndependent ℝ v) {x : Point}
    (h : ∀ k, bary v k x ≠ 0) : HasChart v x := by
  have hJ : contactFaces v x = ∅ :=
    Finset.eq_empty_of_forall_notMem fun k hk => h k (contactFaces_iff.mp hk)
  refine ⟨WaveModel.free.images, ⊤, AffineIsometryEquiv.refl ℝ Point, isChamber_free, ?_,
    fun g => rfl, fun M => ?_⟩
  swap
  · rw [hJ, contactGroup, Finset.coe_empty, image_empty, Subgroup.closure_empty, Subgroup.mem_bot]
    exact ⟨fun hM => ⟨(), hM ▸ rfl⟩, fun ⟨g, hg⟩ => hg ▸ rfl⟩
  rw [offFaces_eq (v := v) (x := x) (S := tetrahedronInterior v) fun w => by
    rw [SetLike.mem_coe, ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
    exact ⟨fun hw k _ => hw k, fun hw k => hw k (h k)⟩]
  ext w
  exact ⟨fun hw => ⟨mem_univ _, hw.1⟩, fun hw => ⟨hw.2, hw.2⟩⟩

private theorem chart_face (hv : AffineIndependent ℝ v) {x : Point} {k : Face}
    (hk : bary v k x = 0) (h : ∀ m ≠ k, bary v m x ≠ 0) : HasChart v x := by
  have hJ : contactFaces v x = {k} := by
    ext m
    rw [contactFaces_iff, Finset.mem_singleton]
    exact ⟨fun hm => by_contra fun hmk => h m hmk hm, fun hm => hm ▸ hk⟩
  obtain ⟨e, h1, h2, h3⟩ := exists_face_chart hv k
  refine ⟨_, _, e, isChamber_image 0, ?_, h2 x hk, hJ ▸ h3⟩
  rw [offFaces_eq (v := v) (x := x) (S := {w | ∀ m ≠ k, 0 < bary v m w}) fun w =>
    ⟨fun hw m hm => hw m fun hmk => hm (hmk ▸ hk), fun hw m hm => hw m (h m hm)⟩]
  exact h1

/-- **Charts at the points of the closed tetrahedron.** A point that lies on no active edge and is
no vertex, except vertices with two right angles, has a chart. -/
theorem hasChart_of_not_active (hv : AffineIndependent ℝ v) {x : Point}
    (hact : ¬ ActiveContact v x) (hvert : ∀ j, x = v j → ProductVertex v j) : HasChart v x := by
  have hpair {k l : Face} (hk : bary v k x = 0) (hl : bary v l x = 0) (hkl : k ≠ l) :
      ∃ n : ℕ, 1 ≤ n ∧ dihedral v k l = Real.pi / (n + 1) := opening hv hkl fun h =>
    hact ⟨k, l, h, mem_faces.mpr hk, mem_faces.mpr hl⟩
  obtain ⟨j, hj⟩ : ∃ j, bary v j x ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := bary_sum v x
    simp [h] at h1
  by_cases hthree : ∀ m ≠ j, bary v m x = 0
  · -- a vertex
    have hxj : x = v j := by
      refine eq_of_bary hv fun m => ?_
      rw [bary_vertex v hv]
      by_cases hm : m = j
      · subst hm
        rw [if_pos rfl, ← bary_sum v x]
        exact (Finset.sum_eq_single m (fun b _ hb => hthree b hb) (by simp)).symm
      · rw [if_neg hm, hthree m hm]
    obtain ⟨i, k, l, hij, hkj, hlj, hik, hil, hkl, h1, h2⟩ := hvert j hxj
    obtain ⟨n, hn, h3⟩ := hpair (hthree k hkj) (hthree l hlj) hkl
    obtain ⟨e, h4, h5, h6⟩ := exists_cap_chart hv hij hkj hlj hik hil hkl hn h1 h2 h3
    have hall : ∀ i j k l : Face, i ≠ j → k ≠ j → l ≠ j → i ≠ k → i ≠ l → k ≠ l →
        ∀ m, m ≠ j ↔ m = i ∨ m = k ∨ m = l := by decide
    have hJ : contactFaces v x = {i, k, l} := by
      ext m
      rw [contactFaces_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        ← hall i j k l hij hkj hlj hik hil hkl m]
      exact ⟨fun hm hmj => hj (hmj ▸ hm), hthree m⟩
    refine ⟨_, _, e, isChamber_product n, ?_, by rw [hxj]; exact h5, hJ ▸ h6⟩
    rw [offFaces_eq (v := v) (x := x) (S := {w | 0 < bary v j w}) fun w =>
      ⟨fun hw m hm => by
        by_cases hmj : m = j
        · exact hmj ▸ hw
        · exact absurd (hthree m hmj) hm, fun hw => hw j hj⟩]
    exact h4
  push Not at hthree
  obtain ⟨i, hij, hi⟩ := hthree
  obtain ⟨k, l, hki, hkj, hli, hlj, hkl, hall⟩ := two_others i j hij
  by_cases hk : bary v k x = 0 <;> by_cases hl : bary v l x = 0
  · -- an edge
    obtain ⟨n, hn, h3⟩ := hpair hk hl hkl
    obtain ⟨e, h4, h5, h6⟩ := exists_edge_chart hv hij hkj hlj hki.symm hli.symm hkl hn h3
    have hJ : contactFaces v x = {k, l} := by
      ext m
      rw [contactFaces_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hm
        rcases hall m with rfl | rfl | rfl | rfl
        exacts [absurd hm hi, absurd hm hj, Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        exacts [hk, hl]
    refine ⟨_, _, e, isChamber_image n, ?_, h5 x hk hl, hJ ▸ h6⟩
    rw [offFaces_eq (v := v) (x := x) (S := {w | 0 < bary v i w ∧ 0 < bary v j w}) fun w =>
      ⟨fun hw m hm => by
        rcases hall m with rfl | rfl | rfl | rfl
        · exact hw.1
        · exact hw.2
        · exact absurd hk hm
        · exact absurd hl hm, fun hw => ⟨hw i hi, hw j hj⟩⟩]
    exact h4
  · refine chart_face hv hk fun m hm => ?_
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hi, hj, absurd rfl hm, hl]
  · refine chart_face hv hl fun m hm => ?_
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hi, hj, hk, absurd rfl hm]
  · refine chart_inside hv fun m => ?_
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hi, hj, hk, hl]

/-- **Charts along the rays of a carrier without least contact set.** -/
theorem hasChart_of_not_carries (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path} (hK : K ∈ carriers v L)
    (hno : ∀ S, HearingTetrahedra.Rigidity.MinimizingContactSet v L S → ¬ Carries v L K S)
    (hy : y ∈ K) (t : ℝ) : HasChart v (y t) := by
  have hr : PeriodicRay v L y := carrier_subset hK hy
  exact hasChart_of_not_active hv (not_activeContact_of_not_carries hv hL hle hK hno hy
    (lipschitz_of_periodicRay hr) (exists_mem_faces_of_periodicRay hv hL hr) t) fun j hj =>
      (productVertex_and_period_eq_of_le_firstActive hv hs hL hle hr ⟨t, hj⟩).1

end HearingTetrahedra.Wave.ImageEvaluation
