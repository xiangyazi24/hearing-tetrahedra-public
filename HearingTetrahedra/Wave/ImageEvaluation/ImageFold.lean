import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyMirror
import HearingTetrahedra.Wave.ImageEvaluation.RayCharts

/-!
# The folding map of a chart

At a point with a chart the mirrors of the faces through the point generate a finite group. Every
point has exactly one image under this group in the closed cone of these faces. The map to this
image is constant on orbits and does not increase distances.
-/

noncomputable section

open Set MeasureTheory TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {x₀ : Point} {I : ImageGroup} {U : Opens Point}
  {e : Point ≃ᵃⁱ[ℝ] Point}

/-- The open cone of the faces through `x₀`. -/
def openCone (v : Fin 4 → Point) (x₀ : Point) : Set Point :=
  {z | ∀ k ∈ contactFaces v x₀, 0 < bary v k z}

/-- The closed cone of the faces through `x₀`. -/
def closedCone (v : Fin 4 → Point) (x₀ : Point) : Set Point :=
  {z | ∀ k ∈ contactFaces v x₀, 0 ≤ bary v k z}

private theorem bary_continuous (k : Fin 4) : Continuous (bary v k) := by
  unfold bary
  fun_prop

/-- The open cone is open. -/
theorem isOpen_openCone (v : Fin 4 → Point) (x₀ : Point) : IsOpen (openCone v x₀) := by
  have h : openCone v x₀ = ⋂ k ∈ contactFaces v x₀, {z | 0 < bary v k z} := by
    ext z
    simp [openCone]
  rw [h]
  exact isOpen_biInter_finset fun k _ => isOpen_lt continuous_const (bary_continuous k)

private theorem bary_zero {k : Fin 4} (hk : k ∈ contactFaces v x₀) : bary v k x₀ = 0 := by
  simpa [contactFaces] using hk

private theorem chartMotion_apply (g : I.Element) (z : Point) :
    imageMotion I e g z = e.symm (I.action g (e z)) := rfl

/-- The motions of the group fix the point of the chart. -/
theorem motion_fixes (h : ChartAt v x₀ I U e) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x₀)) : M x₀ = x₀ := by
  obtain ⟨g, rfl⟩ := (h.motions M).mp hM
  rw [chartMotion_apply, h.fixes, e.symm_apply_apply]

/-- The group of a chart is finite. -/
theorem finite_contactGroup (h : ChartAt v x₀ I U e) :
    (contactGroup v (contactFaces v x₀) : Set (Point ≃ᵃⁱ[ℝ] Point)).Finite :=
  (Set.finite_range (imageMotion I e)).subset fun _ hM => (h.motions _).mp hM

/-- The motions are affine about the point of the chart. -/
theorem motion_about (h : ChartAt v x₀ I U e) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x₀)) (w : Point) :
    M (x₀ + w) = x₀ + M.linearIsometryEquiv w := by
  have h1 := M.map_vadd x₀ w
  rw [vadd_eq_add, vadd_eq_add, motion_fixes h hM, add_comm w, add_comm (M.linearIsometryEquiv w)]
    at h1
  exact h1

/-- No motion other than the identity moves a point of the open cone into the open cone. -/
theorem motion_eq_one (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x₀)) {z : Point} (hz : z ∈ openCone v x₀)
    (hMz : M z ∈ openCone v x₀) : M = 1 := by
  obtain ⟨g, hg⟩ := (h.motions M).mp hM
  by_cases hg1 : g = 1
  · subst hg1
    rw [← hg]
    ext1 w
    rw [chartMotion_apply, map_one]
    exact e.symm_apply_apply w
  exfalso
  set W := offFaces v (contactFaces v x₀) with hWdef
  have hW : IsOpen W := isOpen_offFaces _
  have hx₀ : x₀ ∈ W := fun k hk =>
    (hin k).lt_of_ne' fun h0 => hk (by simpa [contactFaces] using h0)
  have hMx : M x₀ = x₀ := motion_fixes h hM
  -- scale towards the point of the chart
  let c : ℝ → Point := fun t => x₀ + t • (z - x₀)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = x₀ := by simp [c]
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ W ∧ M (c t) ∈ W := by
    refine Filter.Eventually.and ?_ ?_
    · exact hc.continuousAt.eventually (hW.mem_nhds (hc0.symm ▸ hx₀))
    · exact (M.continuous.comp hc).continuousAt.eventually (hW.mem_nhds (by
        change M (c 0) ∈ W
        rwa [hc0, hMx]))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  have h3 := h2 (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have hbary (w : Point) (k : Fin 4) (hk : k ∈ contactFaces v x₀) (t : ℝ) :
      bary v k (x₀ + t • w) = t * bary v k (x₀ + w) := by
    rw [bary_add, bary_add, bary_zero hk, real_inner_smul_right, zero_add, zero_add]
  have hcone : ∀ w, x₀ + w ∈ openCone v x₀ → x₀ + (δ / 2) • w ∈ openCone v x₀ := by
    intro w hw k hk
    rw [hbary w k hk]
    exact mul_pos (by positivity) (hw k hk)
  have hzc : c (δ / 2) ∈ openCone v x₀ := hcone _ (by rwa [add_sub_cancel])
  have hMzc : M (c (δ / 2)) ∈ openCone v x₀ := by
    have h4 : M z = x₀ + M.linearIsometryEquiv (z - x₀) := by
      rw [← motion_about h hM, add_sub_cancel]
    change M (x₀ + (δ / 2) • (z - x₀)) ∈ _
    rw [motion_about h hM, map_smul]
    exact hcone _ (h4 ▸ hMz)
  let V : Set Point := openCone v x₀ ∩ W ∩ M ⁻¹' (openCone v x₀ ∩ W)
  have hVo : IsOpen V := ((isOpen_openCone v x₀).inter hW).inter
    (((isOpen_openCone v x₀).inter hW).preimage M.continuous)
  have hVn : V.Nonempty := ⟨c (δ / 2), ⟨hzc, h3.1⟩, hMzc, h3.2⟩
  have hchamber {w : Point} (hw : w ∈ openCone v x₀) (hwW : w ∈ W) : e w ∈ (U : Set Point) := by
    have h5 : w ∈ (tetrahedronInterior v : Set Point) := by
      rw [SetLike.mem_coe, ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
      intro k
      by_cases hk : k ∈ contactFaces v x₀
      · exact hw k hk
      · exact hwW k hk
    have h6 := (h.agree ▸ (show w ∈ (tetrahedronInterior v : Set Point) ∩ W from ⟨h5, hwW⟩)).1
    rwa [mem_preimage, h.isChamber.chamber] at h6
  -- the set of chamber points moved by `g` into the chamber is open and nonempty
  let V' : Set Point := e.symm ⁻¹' V
  have hV'o : IsOpen V' := hVo.preimage e.symm.continuous
  have hV'n : V'.Nonempty := by
    obtain ⟨w, hw⟩ := hVn
    exact ⟨e w, by simpa [V'] using hw⟩
  have hnull : volume V' = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h.isChamber.unique_image)
    rintro ⟨g₀, hg₀⟩
    have h7 : e.symm x ∈ V := hx
    have h8 : I.action 1 x ∈ (U : Set Point) := by
      have h9 := hchamber h7.1.1 h7.1.2
      rw [e.apply_symm_apply] at h9
      rwa [map_one]
    have h10 : I.action g x ∈ (U : Set Point) := by
      have h11 := hchamber h7.2.1 h7.2.2
      rwa [← hg, chartMotion_apply, e.apply_symm_apply, e.apply_symm_apply] at h11
    exact hg1 (((hg₀ g).mp h10).trans ((hg₀ 1).mp h8).symm)
  exact (hV'o.measure_pos volume hV'n).ne' hnull

/-- A mirror brings a point from the wrong side of its face closer to a point on the right side. -/
theorem dist_faceReflect_lt (hv : AffineIndependent ℝ v) (k : Fin 4) {a c : Point}
    (ha : bary v k a < 0) (hc : 0 < bary v k c) : dist (faceReflect v k a) c < dist a c := by
  have hg : 0 < ‖grad v k‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (grad_ne_zero_of_independent hv k)) 2
  have h1 : ⟪a - c, grad v k⟫ = bary v k a - bary v k c := by
    rw [real_inner_comm, ← bary_sub]
  have h2 : ‖faceReflect v k a - c‖ ^ 2 =
      ‖a - c‖ ^ 2 + 4 * bary v k a * bary v k c / ‖grad v k‖ ^ 2 := by
    rw [faceReflect_formula hv, sub_right_comm, norm_sub_sq_real, real_inner_smul_right, h1,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have h3 : 4 * bary v k a * bary v k c / ‖grad v k‖ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [mul_neg_of_neg_of_pos ha hc]) hg
  rw [dist_eq_norm, dist_eq_norm]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp (by linarith)

/-- **Nearest image.** For the group generated by the mirrors of the faces in `J`, finite, every
point has an image in the closed cone that is nearest to a given point of the open cone. -/
theorem exists_nearest (hv : AffineIndependent ℝ v) {J : Finset Face}
    (hfin : (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point)).Finite) {c : Point}
    (hc : ∀ k ∈ J, 0 < bary v k c) (z : Point) :
    ∃ M ∈ contactGroup v J, (∀ k ∈ J, 0 ≤ bary v k (M z)) ∧
      ∀ N ∈ contactGroup v J, dist (M z) c ≤ dist (N z) c := by
  obtain ⟨M, hM, hmin⟩ := Set.exists_min_image (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point))
    (fun M => dist (M z) c) hfin ⟨1, one_mem _⟩
  refine ⟨M, hM, fun k hk => ?_, hmin⟩
  by_contra! hneg
  have h1 : faceReflect v k * M ∈ contactGroup v J :=
    mul_mem (Subgroup.subset_closure ⟨k, hk, rfl⟩) hM
  exact (hmin _ h1).not_gt (dist_faceReflect_lt hv k hneg (hc k hk))

/-- The open cone has a point. -/
theorem openCone_nonempty (hv : AffineIndependent ℝ v) (x₀ : Point) : (openCone v x₀).Nonempty := by
  obtain ⟨w, hw⟩ := interior_nonempty hv
  exact ⟨w, fun k _ => (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv w).mp hw k⟩

private theorem combination_mem {a c : Point} (ha : a ∈ closedCone v x₀) (hc : c ∈ openCone v x₀)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : (1 - t) • a + t • c ∈ openCone v x₀ := by
  intro k hk
  rw [OrbitCover.bary_combination k a c (by ring)]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (ha k hk))
    (mul_pos ht.1 (hc k hk))

private theorem closedCone_subset (hv : AffineIndependent ℝ v) :
    closedCone v x₀ ⊆ closure (openCone v x₀) := by
  intro a ha
  obtain ⟨c, hc⟩ := openCone_nonempty hv x₀
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot one_pos
  have hf : Continuous fun t : ℝ => (1 - t) • a + t • c := by fun_prop
  have h0 : (1 - (0 : ℝ)) • a + (0 : ℝ) • c = a := by simp
  rw [← h0]
  exact mem_closure_of_tendsto (b := 𝓝[Ioc (0 : ℝ) 1] 0)
    (hf.continuousWithinAt (s := Ioc 0 1) (x := 0))
    (eventually_nhdsWithin_of_forall fun t ht => combination_mem ha hc ht)

/-- **The chamber is the set of nearest images.** A point of the closed cone is at least as close
to every point of the closed cone as each of its images. -/
theorem dist_le_dist_motion (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) {a c : Point} (ha : a ∈ closedCone v x₀)
    (hc : c ∈ closedCone v x₀) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x₀)) : dist a c ≤ dist (M a) c := by
  have hopen : ∀ a ∈ openCone v x₀, ∀ c ∈ openCone v x₀,
      ∀ M ∈ contactGroup v (contactFaces v x₀), dist a c ≤ dist (M a) c := by
    intro a ha c hc M hM
    obtain ⟨N, hN, hNa, hmin⟩ := exists_nearest hv (finite_contactGroup h) hc a
    have h1 : N⁻¹ (N a) = a := by
      change (N⁻¹ * N) a = a
      rw [inv_mul_cancel]
      rfl
    have h2 : N⁻¹ = 1 := by
      have h3 : ∀ᶠ w in 𝓝 (N a), N⁻¹ w ∈ openCone v x₀ :=
        (N⁻¹).continuous.continuousAt.eventually ((isOpen_openCone v x₀).mem_nhds (h1.symm ▸ ha))
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp (closedCone_subset hv hNa) _ h3
      exact motion_eq_one hv h hin (inv_mem hN) hw2 hw1
    have h4 : N = 1 := inv_eq_one.mp h2
    have h5 := hmin M hM
    rwa [h4] at h5
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot one_pos
  obtain ⟨p, hp⟩ := openCone_nonempty hv x₀
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, dist ((1 - t) • a + t • p) ((1 - t) • c + t • p) ≤
      dist (M ((1 - t) • a + t • p)) ((1 - t) • c + t • p) := fun t ht =>
    hopen _ (combination_mem ha hp ht) _ (combination_mem hc hp ht) M hM
  have hl : Continuous fun t : ℝ => dist ((1 - t) • a + t • p) ((1 - t) • c + t • p) := by
    fun_prop
  have hr : Continuous fun t : ℝ => dist (M ((1 - t) • a + t • p)) ((1 - t) • c + t • p) :=
    (M.continuous.comp (by fun_prop)).dist (by fun_prop)
  have h := le_of_tendsto_of_tendsto (b := 𝓝[Ioc (0 : ℝ) 1] 0)
    (hl.continuousWithinAt (s := Ioc 0 1) (x := 0))
    (hr.continuousWithinAt (s := Ioc 0 1) (x := 0)) (eventually_nhdsWithin_of_forall key)
  simpa using h

/-- **Uniqueness.** A motion that keeps a point of the closed cone in the closed cone fixes it. -/
theorem motion_eq_self (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) {a : Point} (ha : a ∈ closedCone v x₀)
    {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ contactGroup v (contactFaces v x₀))
    (hMa : M a ∈ closedCone v x₀) : M a = a := by
  have heq : ∀ c ∈ openCone v x₀, ‖c - M a‖ ^ 2 = ‖c - a‖ ^ 2 := by
    intro c hc
    have hc' : c ∈ closedCone v x₀ := fun k hk => (hc k hk).le
    have h1 := dist_le_dist_motion hv h hin ha hc' hM
    have h2 := dist_le_dist_motion hv h hin hMa hc' (inv_mem hM)
    have h3 : M⁻¹ (M a) = a := by
      change (M⁻¹ * M) a = a
      rw [inv_mul_cancel]
      rfl
    rw [h3] at h2
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, le_antisymm h2 h1, dist_comm]
  obtain ⟨c, hc⟩ := openCone_nonempty hv x₀
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c + t • (M a - a) ∈ openCone v x₀ := by
    have hf : Continuous fun t : ℝ => c + t • (M a - a) := by fun_prop
    exact hf.continuousAt.eventually ((isOpen_openCone v x₀).mem_nhds (by simpa using hc))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.mp hnear
  have h2 := heq _ (h1 (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith))
  have h3 := heq c hc
  rw [norm_sub_sq_real, norm_sub_sq_real] at h2 h3
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h2
  have h4 : δ / 2 * ‖M a - a‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right]
    linear_combination (-1/2 : ℝ) * h2 + (1/2 : ℝ) * h3
  have h5 : ‖M a - a‖ = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h4).resolve_left (by positivity))
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)

/-- **The stabilizer of a point of the closed cone** is generated by the mirrors of the faces
through this point. -/
theorem mem_stabilizer (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) {a : Point} (ha : a ∈ closedCone v x₀)
    {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ contactGroup v (contactFaces v x₀)) (hMa : M a = a) :
    M ∈ contactGroup v ((contactFaces v x₀).filter fun k => bary v k a = 0) := by
  set J := (contactFaces v x₀).filter fun k => bary v k a = 0 with hJ
  have hsub : contactGroup v J ≤ contactGroup v (contactFaces v x₀) :=
    contactGroup_mono v (Finset.filter_subset _ _)
  have hfin : (contactGroup v J : Set (Point ≃ᵃⁱ[ℝ] Point)).Finite :=
    (finite_contactGroup h).subset hsub
  have hfix : ∀ N ∈ contactGroup v J, N a = a := by
    intro N hN
    induction hN using Subgroup.closure_induction with
    | mem F hF =>
      obtain ⟨k, hk, rfl⟩ := hF
      exact faceReflect_of_bary_eq_zero hv k (Finset.mem_filter.mp hk).2
    | one => rfl
    | mul F G _ _ hF hG => exact (congrArg F hG).trans hF
    | inv F _ hF =>
      conv_lhs => rw [← hF]
      change (F⁻¹ * F) a = a
      rw [inv_mul_cancel]
      rfl
  -- the cone of the faces through `x₀` near `a`
  have hrest : ∀ᶠ w in 𝓝 a, ∀ k ∈ contactFaces v x₀, bary v k a ≠ 0 → 0 < bary v k w := by
    refine (Filter.eventually_all_finset _).mpr fun k hk => ?_
    by_cases h0 : bary v k a = 0
    · exact .of_forall fun _ h => absurd h0 h
    · exact ((bary_continuous k).continuousAt.eventually
        (lt_mem_nhds ((ha k hk).lt_of_ne' h0))).mono fun _ h _ => h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hrest
  let S : Set Point := openCone v x₀ ∩ Metric.ball a r
  have hSo : IsOpen S := (isOpen_openCone v x₀).inter Metric.isOpen_ball
  have hSn : S.Nonempty := by
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp (closedCone_subset hv ha) _
      (Metric.ball_mem_nhds a hr)
    exact ⟨w, hw2, hw1⟩
  have hkey : ∀ p ∈ S, ∃ N ∈ contactGroup v J, (N * M) p = p := by
    intro p hp
    have hc : ∀ k ∈ J, 0 < bary v k p := fun k hk => hp.1 k (Finset.mem_filter.mp hk).1
    obtain ⟨N, hN, hNpos, -⟩ := exists_nearest hv hfin hc (M p)
    refine ⟨N, hN, ?_⟩
    have hNM : N * M ∈ contactGroup v (contactFaces v x₀) := mul_mem (hsub hN) hM
    have hdist : dist ((N * M) p) a = dist p a := by
      have h1 : (N * M) a = a := (congrArg N hMa).trans (hfix N hN)
      conv_lhs => rw [← h1]
      exact (N * M).dist_map p a
    have hmem : (N * M) p ∈ closedCone v x₀ := by
      intro k hk
      by_cases h0 : bary v k a = 0
      · exact hNpos k (Finset.mem_filter.mpr ⟨hk, h0⟩)
      · exact (hball (hdist ▸ Metric.mem_ball.mp hp.2) k hk h0).le
    exact motion_eq_self hv h hin (fun k hk => (hp.1 k hk).le) hNM hmem
  obtain ⟨p, hp⟩ := hSn
  obtain ⟨N, hN, hNp⟩ := hkey p hp
  have h1 : N * M = 1 :=
    motion_eq_one hv h hin (mul_mem (hsub hN) hM) hp.1 (hNp.symm ▸ hp.1)
  have h2 : M = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  exact h2 ▸ inv_mem hN

open Classical in
/-- **The folding map**: the image of a point under the group of the chart that lies in the closed
cone. -/
def fold (v : Fin 4 → Point) (x₀ z : Point) : Point :=
  if h : ∃ M ∈ contactGroup v (contactFaces v x₀), M z ∈ closedCone v x₀ then h.choose z else z

/-- The folded point is an image in the closed cone. -/
theorem fold_spec (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e) (z : Point) :
    (∃ M ∈ contactGroup v (contactFaces v x₀), M z = fold v x₀ z) ∧
      fold v x₀ z ∈ closedCone v x₀ := by
  obtain ⟨c, hc⟩ := openCone_nonempty hv x₀
  obtain ⟨M, hM, hpos, -⟩ := exists_nearest hv (finite_contactGroup h) hc z
  have hex : ∃ M ∈ contactGroup v (contactFaces v x₀), M z ∈ closedCone v x₀ := ⟨M, hM, hpos⟩
  rw [fold, dif_pos hex]
  exact ⟨⟨_, hex.choose_spec.1, rfl⟩, hex.choose_spec.2⟩

/-- Every image in the closed cone is the folded point. -/
theorem fold_eq (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) {z : Point} {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x₀)) (hMz : M z ∈ closedCone v x₀) :
    fold v x₀ z = M z := by
  obtain ⟨⟨N, hN, hNz⟩, hf⟩ := fold_spec hv h z
  have h1 : (N * M⁻¹) (M z) = fold v x₀ z := by
    have h2 : M⁻¹ (M z) = z := by
      change (M⁻¹ * M) z = z
      rw [inv_mul_cancel]
      rfl
    exact (congrArg N h2).trans hNz
  have h3 := motion_eq_self hv h hin hMz (mul_mem hN (inv_mem hM)) (h1.symm ▸ hf)
  rw [← h1, h3]

/-- The folding map is constant on orbits. -/
theorem fold_motion (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x₀)) (z : Point) :
    fold v x₀ (M z) = fold v x₀ z := by
  obtain ⟨⟨N, hN, hNz⟩, hf⟩ := fold_spec hv h z
  have h1 : (N * M⁻¹) (M z) = N z := by
    have h2 : M⁻¹ (M z) = z := by
      change (M⁻¹ * M) z = z
      rw [inv_mul_cancel]
      rfl
    exact congrArg N h2
  rw [fold_eq hv h hin (mul_mem hN (inv_mem hM)) (h1.symm ▸ hNz.symm ▸ hf), h1, hNz]

/-- **The folding map does not increase distances.** -/
theorem dist_fold_le (hv : AffineIndependent ℝ v) (h : ChartAt v x₀ I U e)
    (hin : ∀ k, 0 ≤ bary v k x₀) (z w : Point) :
    dist (fold v x₀ z) (fold v x₀ w) ≤ dist z w := by
  obtain ⟨⟨M, hM, hMz⟩, hf⟩ := fold_spec hv h z
  obtain ⟨⟨N, hN, hNw⟩, hg⟩ := fold_spec hv h w
  have h1 := dist_le_dist_motion hv h hin hf hg (mul_mem hN (inv_mem hM))
  have h2 : (N * M⁻¹) (fold v x₀ z) = N z := by
    have h3 : M⁻¹ (M z) = z := by
      change (M⁻¹ * M) z = z
      rw [inv_mul_cancel]
      rfl
    rw [← hMz]
    exact congrArg N h3
  rw [h2, ← hNw, N.dist_map] at h1
  rwa [← hNw]

end HearingTetrahedra.Wave.ImageEvaluation
