import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.ChartExistence
import HearingTetrahedra.Wave.ImageEvaluation.ContactPassage
import HearingTetrahedra.Wave.ImageEvaluation.SilentCarriers

/-!
# A ray with the image law that runs in the faces never leaves them

The product of mirrors that continues a leg in a face straight carries the face to a mirror, and
mirrors do not meet the interior near the point. Hence a ray with the image law that lies on the
boundary during an interval lies on the boundary at all times.
-/

noncomputable section

open Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path} {x : Point}

/-- The mirror of a face fixes the points of its plane. -/
theorem faceReflect_apply_of_bary (hv : AffineIndependent ℝ v) {k : Face} {z : Point}
    (hz : bary v k z = 0) : faceReflect v k z = z := by
  have hk : k ≠ k + 1 := by
    have h : ∀ i : Fin 4, i ≠ i + 1 := by decide
    exact h k
  refine (EuclideanGeometry.reflection_eq_self_iff _).mpr ?_
  refine AffineSubspace.mem_mk'.mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_)
  rw [vsub_eq_sub, ← bary_sub, hz, bary_vertex v hv, if_neg hk, sub_zero]

/-- The mirror of a face is not the identity. -/
theorem faceReflect_ne_one (hv : AffineIndependent ℝ v) (k : Face) : faceReflect v k ≠ 1 := by
  intro h
  have h1 : faceReflect v k (v k) = v k := by rw [h]; rfl
  have h2 := (EuclideanGeometry.reflection_eq_self_iff _).mp h1
  have h3 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (AffineSubspace.mem_mk'.mp h2)
  have hk : k ≠ k + 1 := by
    have h : ∀ i : Fin 4, i ≠ i + 1 := by decide
    exact h k
  rw [vsub_eq_sub, ← bary_sub, bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hk,
    sub_zero] at h3
  exact one_ne_zero h3

/-- The mirrors of the faces at a point fix the point. -/
theorem apply_of_mem_contactGroup (h : HasChart v x) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x)) : M x = x := by
  obtain ⟨I, U, e, hc⟩ := h
  obtain ⟨g, rfl⟩ := (hc.motions M).mp hM
  change e.symm (I.action g (e x)) = x
  rw [hc.fixes g, e.symm_apply_apply]

/-- A product of mirrors of the faces at a point that fixes an interior point near it is the
identity. -/
theorem eq_one_of_mem_contactGroup (h : HasChart v x) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x)) {w : Point}
    (hw : w ∈ tetrahedronInterior v) (hoff : w ∈ offFaces v (contactFaces v x : Set Face))
    (hfix : M w = w) : M = 1 := by
  obtain ⟨I, U, e, hc⟩ := h
  obtain ⟨g, rfl⟩ := (hc.motions M).mp hM
  have hmem : w ∈ (tetrahedronInterior v : Set Point) ∩ offFaces v (contactFaces v x) :=
    ⟨hw, hoff⟩
  rw [hc.agree] at hmem
  have hU : e w ∈ U := by
    have h1 : e w ∈ I.chamber := hmem.1
    rwa [hc.isChamber.chamber] at h1
  have hfix' : I.action g (e w) = e w := by
    have h1 : e.symm (I.action g (e w)) = w := hfix
    have h2 := congrArg e h1
    rwa [e.apply_symm_apply] at h2
  have hg : g = 1 := action_injective hc.isChamber hU (by
    rw [hfix', map_one]
    rfl)
  refine AffineIsometryEquiv.ext fun z => ?_
  change e.symm (I.action g (e z)) = z
  rw [hg, map_one]
  exact e.symm_apply_apply z

/-- A ray that lies on a face until the time `T` stays on the boundary for a while. -/
private theorem exists_boundary_after (hv : AffineIndependent ℝ v) (hy : PeriodicRay v L y)
    (hchart : ∀ t, HasChart v (y t)) (hlaw : FollowsImageLaw v y) {k : Face} {T d : ℝ}
    (hd : 0 < d) (hface : ∀ t ∈ Icc (T - d) T, bary v k (y t) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Ioo T (T + δ), ∃ i, bary v i (y u) = 0 := by
  obtain ⟨ρ, hρ, -, hpass⟩ := exists_passage hy T
  obtain ⟨M, hM, δ, hδ, hlaw⟩ := hlaw T
  have hkJ : k ∈ contactFaces v (y T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hface T ⟨by linarith, le_rfl⟩⟩
  have hMx : M (y T) = y T := apply_of_mem_contactGroup (hchart T) hM
  obtain ⟨r, hr, hrρ, hrd, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ r ≤ d ∧ r ≤ δ :=
    ⟨min ρ (min d δ), lt_min hρ (lt_min hd hδ), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨r, hr, fun u hu => ?_⟩
  by_contra! hint
  have hpos (i : Face) : 0 < bary v i (y u) :=
    (PeriodicRay.inside hy u i).lt_of_ne' (hint i)
  set s := T - (u - T) with hs
  have h1 := hlaw s ⟨by rw [hs]; linarith [hu.2], by rw [hs]; linarith [hu.1]⟩ u
    ⟨hu.1, by linarith [hu.2]⟩
  have hP := hpass s ⟨by rw [hs]; linarith [hu.2], by rw [hs]; linarith [hu.1]⟩ u
    ⟨hu.1.le, by linarith [hu.2]⟩
  have h2 : dist (y s) (y T) = u - T := by
    rw [hP.before, hs]
    ring
  have h3 : dist (y T) (M (y u)) = u - T := by
    conv_lhs => rw [← hMx]
    rw [M.dist_map, hP.after]
  have h4 : y T = midpoint ℝ (y s) (M (y u)) := by
    refine eq_midpoint_of_dist_eq_half ?_ ?_
    · rw [h2, h1, hs]
      ring
    · rw [h3, h1, hs]
      ring
  have h5 : M (y u) - y T = y T - y s := by
    have h6 : (2 : ℝ) • y T = y s + M (y u) := by
      rw [h4, midpoint_eq_smul_add, invOf_eq_inv, smul_smul, mul_inv_cancel₀ two_ne_zero,
        one_smul]
    rw [two_smul] at h6
    linear_combination (norm := module) -h6
  have h7 : bary v k (M (y u)) = 0 := by
    have e1 := bary_sub v k (M (y u)) (y T)
    rw [h5, ← bary_sub, hface T ⟨by linarith, le_rfl⟩,
      hface s ⟨by rw [hs]; linarith [hu.2], by rw [hs]; linarith [hu.1]⟩] at e1
    linarith
  have hmir : faceReflect v k ∈ contactGroup v (contactFaces v (y T)) :=
    Subgroup.subset_closure ⟨k, hkJ, rfl⟩
  have hS : M⁻¹ * faceReflect v k * M = 1 := by
    refine eq_one_of_mem_contactGroup (hchart T)
      (mul_mem (mul_mem (inv_mem hM) hmir) hM) (w := y u)
      ((ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr hpos)
      (fun i _ => hpos i) ?_
    change M.symm (faceReflect v k (M (y u))) = y u
    rw [faceReflect_apply_of_bary hv h7, M.symm_apply_apply]
  refine faceReflect_ne_one hv k ?_
  calc faceReflect v k = M * (M⁻¹ * faceReflect v k * M) * M⁻¹ := by group
    _ = 1 := by rw [hS, mul_one, mul_inv_cancel]

/-- **Boundary rays.** A ray with the image law that lies on the boundary during an interval lies
on the boundary at all times. -/
theorem boundary_of_boundary_interval (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hy : PeriodicRay v L y) (hchart : ∀ t, HasChart v (y t)) (hlaw : FollowsImageLaw v y)
    {a b : ℝ} (hab : a < b) (h : ∀ s ∈ Ioo a b, ∃ k, bary v k (y s) = 0) :
    ∀ t, ∃ k, bary v k (y t) = 0 := by
  have hbary (k : Face) : Continuous fun t => bary v k (y t) := by
    unfold bary
    fun_prop
  have hclosed : IsClosed {t : ℝ | ∃ k, bary v k (y t) = 0} := by
    rw [show {t : ℝ | ∃ k, bary v k (y t) = 0} = ⋃ k : Face, {t | bary v k (y t) = 0} by
      ext
      simp]
    exact isClosed_iUnion_of_finite fun k => isClosed_eq (hbary k) continuous_const
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hright : ∀ t, c ≤ t → ∃ k, bary v k (y t) = 0 := by
    intro t₁ ht₁
    by_contra hbad
    let S : Set ℝ := {T | T ∈ Icc c t₁ ∧ ∀ t ∈ Icc c T, ∃ k, bary v k (y t) = 0}
    have hcS : c ∈ S := ⟨⟨le_rfl, ht₁⟩, fun t ht => by
      rw [le_antisymm ht.2 ht.1]
      exact h c ⟨hac, hcb⟩⟩
    have hbdd : BddAbove S := ⟨t₁, fun T hT => hT.1.2⟩
    set T := sSup S with hT
    have hcT : c ≤ T := le_csSup hbdd hcS
    have hTt : T ≤ t₁ := csSup_le ⟨c, hcS⟩ fun u hu => hu.1.2
    have hleft : ∀ t ∈ Ioo a T, ∃ k, bary v k (y t) = 0 := by
      intro t ht
      rcases lt_or_ge t c with h1 | h1
      · exact h t ⟨ht.1, h1.trans hcb⟩
      obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ ht.2
      exact hu.2 t ⟨h1, htu.le⟩
    have haT : a < T := hac.trans_le hcT
    have hIcc : ∀ t ∈ Ioc a T, ∃ k, bary v k (y t) = 0 := by
      intro t ht
      have h1 := closure_minimal (show Ioo a T ⊆ {t | ∃ k, bary v k (y t) = 0} from hleft)
        hclosed
      rw [closure_Ioo haT.ne] at h1
      exact h1 ⟨ht.1.le, ht.2⟩
    have hTlt : T < t₁ := by
      refine lt_of_le_of_ne hTt fun h1 => hbad ?_
      rw [← h1]
      exact hIcc T ⟨haT, le_rfl⟩
    obtain ⟨ρ, hρ, -, hpass⟩ := exists_passage hy T
    obtain ⟨d, hd, hdρ, hda⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ ρ ∧ d < T - a :=
      ⟨min ρ ((T - a) / 2), lt_min hρ (by linarith), min_le_left _ _,
        (min_le_right _ _).trans_lt (by linarith)⟩
    have hP := hpass (T - d) ⟨by linarith, by linarith⟩ T ⟨le_rfl, by linarith⟩
    have hline := eq_lineMap_of_dist (lipschitz_of_periodicRay hy)
      (a := T - d) (c := T) hP.before
    obtain ⟨k, hk⟩ := hIcc (T - d / 2) ⟨by linarith, by linarith⟩
    have haff (t : ℝ) (ht : t ∈ Icc (T - d) T) : bary v k (y t) =
        (1 - (t - (T - d)) / d) * bary v k (y (T - d)) +
          (t - (T - d)) / d * bary v k (y T) := by
      rw [hline t ht, show T - (T - d) = d by ring, AffineMap.lineMap_apply_module]
      exact OrbitCover.bary_combination k _ _ (by ring)
    have hface : ∀ t ∈ Icc (T - d) T, bary v k (y t) = 0 := by
      intro t ht
      have h1 := haff (T - d / 2) ⟨by linarith, by linarith⟩
      rw [hk, show (T - d / 2 - (T - d)) / d = 1 / 2 by field_simp; ring] at h1
      have h2 := PeriodicRay.inside hy (T - d) k
      have h3 := PeriodicRay.inside hy T k
      have h4 : bary v k (y (T - d)) = 0 := by linarith
      have h5 : bary v k (y T) = 0 := by linarith
      rw [haff t ht, h4, h5, mul_zero, mul_zero, add_zero]
    obtain ⟨δ, hδ, hafter⟩ := exists_boundary_after hv hy hchart hlaw hd hface
    obtain ⟨r, hr, hrδ, hrt⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r ≤ t₁ - T :=
      ⟨min (δ / 2) (t₁ - T), lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    have hmem : T + r ∈ S := by
      refine ⟨⟨by linarith, by linarith⟩, fun t ht => ?_⟩
      rcases le_or_gt t T with h1 | h1
      · exact hIcc t ⟨hac.trans_le ht.1, h1⟩
      · exact hafter t ⟨h1, by linarith [ht.2]⟩
    have := le_csSup hbdd hmem
    linarith
  intro t
  have hper := PeriodicRay.periodic hy
  obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico hL t c
  rw [he]
  exact hright t' ht'.1

/-- **Transversality from one interior time.** A ray with the image law that visits the interior is
off all faces at a dense set of times. -/
theorem transversal_of_exists_interior (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hy : PeriodicRay v L y) (hchart : ∀ t, HasChart v (y t)) (hlaw : FollowsImageLaw v y)
    {t : ℝ} (ht : ∀ k, 0 < bary v k (y t)) : Transversal v y := by
  intro a b hab
  by_contra! h
  have h1 : ∀ s ∈ Ioo a b, ∃ k, bary v k (y s) = 0 := fun s hs => by
    obtain ⟨k, hk⟩ := h s hs
    exact ⟨k, le_antisymm hk (PeriodicRay.inside hy s k)⟩
  obtain ⟨k, hk⟩ := boundary_of_boundary_interval hv hL hy hchart hlaw hab h1 t
  exact (ht k).ne' hk

/-- The rays of silent carriers with the image law are transversal as soon as each of them visits
the interior. -/
theorem imageRaysTransversal_of_exists_interior
    (h : ∀ v L K, SilentCarrier v L K → ∀ y ∈ K, FollowsImageLaw v y →
      ∃ t, ∀ k, 0 < bary v k (y t)) : ImageRaysTransversal := by
  intro v L K hK y hy hlaw
  obtain ⟨t, ht⟩ := h v L K hK y hy hlaw
  exact transversal_of_exists_interior hK.independent hK.pos (carrier_subset hK.carrier hy)
    (fun s => hasChart_of_not_carries hK.independent hK.shape hK.pos hK.le hK.carrier hK.silent
      hy s) hlaw ht

end HearingTetrahedra.Wave.ImageEvaluation
