import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.ContactChain
import HearingTetrahedra.Wave.ImageEvaluation.ItineraryTrace
import HearingTetrahedra.Wave.ImageEvaluation.RayCharts

/-!
# The reflection groups along a closed ray

If the tetrahedron agrees near every point of a closed ray with the chamber of a finite reflection
group that fixes the point, the pieces of the ray with one contact point each have reflection
groups. At most one group element continues a piece straight, because the group acts freely on its
open chamber. So a ray that follows the image law is unfolded by exactly one choice of group
elements.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- A group acts freely on its open chamber. -/
theorem action_injective {I : ImageGroup} {U : Opens Point} (h : IsChamber I U) {x : Point}
    (hx : x ∈ U) {g g' : I.Element} (he : I.action g x = I.action g' x) : g = g' := by
  let k := g'⁻¹ * g
  have hk : I.action k x = x := by
    have h1 : I.action g' (I.action k x) = I.action g' x := by
      rw [← he]
      change (I.action g' * I.action k) x = _
      rw [← map_mul, mul_inv_cancel_left]
    exact (I.action g').injective h1
  have hk1 : k = 1 := by
    by_contra hne
    let V : Set Point := (U : Set Point) ∩ I.action k ⁻¹' U
    have hV : IsOpen V := U.isOpen.inter (U.isOpen.preimage (I.action k).continuous)
    have hxV : x ∈ V := ⟨hx, by
      change I.action k x ∈ (U : Set Point)
      rw [hk]
      exact hx⟩
    have h0 : volume V = 0 := by
      refine measure_mono_null (fun w hw => ?_) (ae_iff.mp h.unique_image)
      rintro ⟨g₀, hg₀⟩
      have h1 : (1 : I.Element) = g₀ := (hg₀ 1).mp (by
        rw [map_one]
        exact hw.1)
      exact hne (((hg₀ k).mp hw.2).trans h1.symm)
    exact (hV.measure_pos volume ⟨x, hxV⟩).ne' h0
  exact (inv_mul_eq_one.mp hk1).symm

/-- The ray leaves the time `t` in the direction `d` for a short time in both directions. -/
def StraightAt (y : ℝ → Point) (t : ℝ) (d : Point) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ u, |u| < ρ → y (t + u) = y t + u • d

private theorem StraightAt.unique {y : ℝ → Point} {t : ℝ} {d d' : Point} (h : StraightAt y t d)
    (h' : StraightAt y t d') : d = d' := by
  obtain ⟨ρ, hρ, h⟩ := h
  obtain ⟨ρ', hρ', h'⟩ := h'
  have h0 : 0 < min ρ ρ' / 2 := by positivity
  have h1 : |min ρ ρ' / 2| < min ρ ρ' := by
    rw [abs_of_pos h0]
    linarith
  have h2 := h _ (h1.trans_le (min_le_left _ _))
  rw [h' _ (h1.trans_le (min_le_right _ _))] at h2
  exact (smul_right_injective Point h0.ne' (add_left_cancel h2)).symm

/-- The contact point lies on the straight line through the place before the contact. -/
private theorem contact_forward {y : Path} {s c : ℝ} (hy : LipschitzWith 1 y) (hsc : s < c)
    (h : dist (y s) (y c) = c - s) {d : Point} (hd : StraightAt y s d) :
    y c = y s + (c - s) • d := by
  obtain ⟨ρ, hρ, hd⟩ := hd
  have hr : 0 < c - s := by linarith
  let u := min (ρ / 2) (c - s)
  have hu : 0 < u := by positivity
  have h1 := hd u (by
    rw [abs_of_pos hu]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hu2 : u ≤ c - s := min_le_right _ _
  have h2 := eq_lineMap_of_dist hy h (s + u) ⟨by linarith, by linarith⟩
  rw [h1, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm, add_left_inj,
    add_sub_cancel_left] at h2
  have h3 : (c - s) • d = y c - y s := by
    refine smul_right_injective Point hu.ne' ?_
    beta_reduce
    rw [smul_comm, h2, smul_smul, mul_div_cancel₀ _ hr.ne']
  rw [h3]
  abel

/-- The contact point lies on the straight line through the place after the contact. -/
private theorem contact_backward {y : Path} {c t : ℝ} (hy : LipschitzWith 1 y) (hct : c < t)
    (h : dist (y c) (y t) = t - c) {d : Point} (hd : StraightAt y t d) :
    y t = y c + (t - c) • d := by
  obtain ⟨ρ, hρ, hd⟩ := hd
  have hr : 0 < t - c := by linarith
  let u := min (ρ / 2) (t - c)
  have hu : 0 < u := by positivity
  have hu2 : u ≤ t - c := min_le_right _ _
  have h1 := hd (-u) (by
    rw [abs_neg, abs_of_pos hu]
    exact (min_le_left _ _).trans_lt (by linarith))
  have h2 := eq_lineMap_of_dist hy h (t + -u) ⟨by linarith, by linarith⟩
  rw [h1, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at h2
  have h3 : (t + -u - c) / (t - c) = 1 - u / (t - c) := by
    field_simp
    ring
  rw [h3, sub_smul, one_smul] at h2
  have h4 : u • d = (u / (t - c)) • (y t - y c) := by
    have h5 : -(u • d) = -((u / (t - c)) • (y t - y c)) := by
      rw [← neg_smul, ← add_right_inj (y t), h2]
      abel
    exact neg_injective h5
  have h5 : (t - c) • d = y t - y c := by
    refine smul_right_injective Point hu.ne' ?_
    beta_reduce
    rw [smul_comm, h4, smul_smul, mul_div_cancel₀ _ hr.ne']
  rw [h5]
  abel

/-- **The image law.** A motion that fixes the contact point and brings the end of the piece to the
distance of the elapsed time continues the piece straight. -/
theorem image_law {y : Path} {s c t : ℝ} (hy : LipschitzWith 1 y) (hsc : s < c) (hct : c < t)
    (h1 : dist (y s) (y c) = c - s) (h2 : dist (y c) (y t) = t - c) {d d' : Point}
    (hd : StraightAt y s d) (hd' : StraightAt y t d') (M : Point ≃ᵃⁱ[ℝ] Point)
    (hM : M (y c) = y c) (hdist : dist (y s) (M (y t)) = t - s) :
    M (y t) = y s + (t - s) • d ∧ M.linearIsometryEquiv d' = d := by
  have e1 := contact_forward hy hsc h1 hd
  have e2 := contact_backward hy hct h2 hd'
  have hr : 0 < c - s := by linarith
  have hr' : 0 < t - c := by linarith
  have hT : 0 < t - s := by linarith
  have h3 : dist (y c) (M (y t)) = t - c := by
    conv_lhs => rw [← hM]
    rw [M.dist_map, h2]
  have h4 : y c = AffineMap.lineMap (y s) (M (y t)) ((c - s) / (t - s)) := by
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · rw [hdist, div_mul_cancel₀ _ hT.ne', h1]
    · rw [hdist, sub_mul, div_mul_cancel₀ _ hT.ne', h3]
      ring
  have h5 : M (y t) = y s + (t - s) • d := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm, e1, add_right_inj] at h4
    have h6 : (t - s) • d = M (y t) - y s := by
      refine smul_right_injective Point hr.ne' ?_
      beta_reduce
      rw [smul_comm, h4, smul_smul, mul_div_cancel₀ _ hT.ne']
    rw [h6]
    abel
  refine ⟨h5, ?_⟩
  have h6 : M.linearIsometryEquiv (y t - y c) = M (y t) - M (y c) := M.map_vsub (y t) (y c)
  rw [hM, h5] at h6
  refine smul_right_injective Point hr'.ne' ?_
  beta_reduce
  rw [← map_smul]
  have h7 : (t - c) • d' = y t - y c := by
    rw [e2]
    abel
  rw [h7, h6, e1, show t - s = (c - s) + (t - c) by ring, add_smul]
  abel

/-- If the pieces before and after a contact point are straight and a motion that fixes the contact
point continues the ray straight near the contact, it continues the whole piece straight. -/
theorem dist_of_dist_near {y : Path} {s c t s' t' : ℝ} (hy : LipschitzWith 1 y) (hs : s ≤ s')
    (hsc : s' < c) (hct : c < t') (ht : t' ≤ t) (h1 : dist (y s) (y c) = c - s)
    (h2 : dist (y c) (y t) = t - c) (M : Point ≃ᵃⁱ[ℝ] Point) (hM : M (y c) = y c)
    (h : dist (y s') (M (y t')) = t' - s') : dist (y s) (M (y t)) = t - s := by
  have hr : 0 < c - s := by linarith
  have hr' : 0 < t - c := by linarith
  have e1 := eq_lineMap_of_dist hy h1 s' ⟨hs, hsc.le⟩
  have e2 := eq_lineMap_of_dist hy h2 t' ⟨hct.le, ht⟩
  let p := y c - y s
  let r := M (y t) - y c
  have hp : ‖p‖ = c - s := by rw [← dist_eq_norm, dist_comm, h1]
  have hr0 : ‖r‖ = t - c := by
    change ‖M (y t) - y c‖ = _
    conv_lhs => rw [← hM]
    rw [← dist_eq_norm, M.dist_map, dist_comm, h2]
  have e3 : y c - y s' = ((c - s') / (c - s)) • p := by
    rw [e1, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show (c - s') / (c - s) = 1 - (s' - s) / (c - s) by field_simp; ring, sub_smul, one_smul]
    change _ = p - ((s' - s) / (c - s)) • p
    change y c - (((s' - s) / (c - s)) • p + y s) = _
    rw [show p = y c - y s from rfl]
    abel
  have e4 : M (y t') - y c = ((t' - c) / (t - c)) • r := by
    rw [e2, ← AffineIsometryEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
      AffineMap.apply_lineMap]
    change AffineMap.lineMap (M (y c)) (M (y t)) _ - y c = _
    rw [hM, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  have hx : 0 < (c - s') / (c - s) := div_pos (by linarith) hr
  have hw : 0 < (t' - c) / (t - c) := div_pos (by linarith) hr'
  have h3 : SameRay ℝ (((c - s') / (c - s)) • p) (((t' - c) / (t - c)) • r) := by
    have n1 : ‖((c - s') / (c - s)) • p‖ = c - s' := by
      rw [norm_smul, hp, Real.norm_eq_abs, abs_of_pos hx, div_mul_cancel₀ _ hr.ne']
    have n2 : ‖((t' - c) / (t - c)) • r‖ = t' - c := by
      rw [norm_smul, hr0, Real.norm_eq_abs, abs_of_pos hw, div_mul_cancel₀ _ hr'.ne']
    have n3 : ((c - s') / (c - s)) • p + ((t' - c) / (t - c)) • r = M (y t') - y s' := by
      rw [← e3, ← e4]
      abel
    rw [sameRay_iff_norm_add, n1, n2, n3, ← dist_eq_norm, dist_comm, h]
    ring
  have h4 : SameRay ℝ p r := by
    have h5 := (h3.pos_smul_left (inv_pos.mpr hx)).pos_smul_right (inv_pos.mpr hw)
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hx.ne', inv_mul_cancel₀ hw.ne', one_smul,
      one_smul] at h5
  have h5 := sameRay_iff_norm_add.mp h4
  rw [hp, hr0, show p + r = M (y t) - y s by simp only [p, r]; abel, ← dist_eq_norm,
    dist_comm] at h5
  rw [h5]
  ring

/-- The data of one gap. -/
private structure Chart where
  /-- The group. -/
  group : ImageGroup
  /-- The chamber. -/
  chamber : Opens Point
  /-- The placement. -/
  place : Point ≃ᵃⁱ[ℝ] Point
  /-- The region. -/
  region : Set Point

/-- The properties of a gap from `x` to `z` of duration `r` with the directions `d` and `d'`. -/
private structure Chart.Fits (D : Chart) (v : Fin 4 → Point) (x z d d' : Point) (r : ℝ) :
    Prop where
  isChamber : IsChamber D.group D.chamber
  isOpen : IsOpen D.region
  agree : (tetrahedronInterior v : Set Point) ∩ D.region =
    D.place ⁻¹' D.group.chamber ∩ D.region
  reach : Metric.closedBall x r ⊆ D.region
  next : z ∈ D.region
  law : ∀ γ, dist x (imageMotion D.group D.place γ z) = r →
    imageMotion D.group D.place γ z = x + r • d ∧
      (imageMotion D.group D.place γ).linearIsometryEquiv d' = d
  straight : ∃ γ, dist x (imageMotion D.group D.place γ z) = r
  adapted : ∃ J : Finset Face, D.region = offFaces v J ∧
    ∀ M, M ∈ contactGroup v J ↔ ∃ γ, imageMotion D.group D.place γ = M

private theorem Chart.Fits.unique {D : Chart} {x z d d' : Point} {r : ℝ}
    (h : D.Fits v x z d d' r) (hz : z ∈ (tetrahedronInterior v : Set Point))
    {γ γ' : D.group.Element}
    (h1 : dist x (imageMotion D.group D.place γ z) = r)
    (h2 : dist x (imageMotion D.group D.place γ' z) = r) : γ = γ' := by
  have h3 : D.place z ∈ D.chamber := by
    have h4 : z ∈ (tetrahedronInterior v : Set Point) ∩ D.region := ⟨hz, h.next⟩
    rw [h.agree, h.isChamber.chamber] at h4
    exact h4.1
  refine action_injective h.isChamber h3 (D.place.symm.injective ?_)
  exact (h.law γ h1).1.trans (h.law γ' h2).1.symm

/-- The first gap has duration zero. -/
private theorem exists_fits_zero (hv : AffineIndependent ℝ v) {x d : Point}
    (hx : x ∈ (tetrahedronInterior v : Set Point)) : ∃ D : Chart, D.Fits v x x d d 0 := by
  have hset : (tetrahedronInterior v : Set Point) = offFaces v ((∅ : Finset Face) : Set Face) := by
    ext w
    rw [SetLike.mem_coe, ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
    exact ⟨fun h k _ => h k, fun h k => h k (by simp)⟩
  refine ⟨⟨WaveModel.free.images, ⊤, AffineIsometryEquiv.refl ℝ Point, tetrahedronInterior v⟩,
    isChamber_free, (tetrahedronInterior v).isOpen, ?_, ?_, hx, fun γ _ => ⟨?_, ?_⟩, ⟨(), ?_⟩,
    ∅, hset, fun M => ?_⟩
  · ext w
    exact ⟨fun h => ⟨mem_univ _, h.1⟩, fun h => ⟨h.2, h.2⟩⟩
  · rw [Metric.closedBall_zero]
    exact singleton_subset_iff.mpr hx
  · rw [zero_smul, add_zero]
    rfl
  · rfl
  · exact dist_self x
  · rw [contactGroup, Finset.coe_empty, image_empty, Subgroup.closure_empty, Subgroup.mem_bot]
    exact ⟨fun hM => ⟨(), hM ▸ rfl⟩, fun ⟨γ, hγ⟩ => hγ ▸ rfl⟩

/-- The gap of one piece. -/
private theorem exists_fits {y : Path} (hy : PeriodicRay v L y) {s t : ℝ} (h : Step v y s t)
    (hchart : ∀ u, HasChart v (y u)) (hlaw : FollowsImageLaw v y) {d d' : Point}
    (hd : StraightAt y s d) (hd' : StraightAt y t d') :
    ∃ D : Chart, D.Fits v (y s) (y t) d d' (t - s) := by
  obtain ⟨c, hc, hp⟩ := h
  obtain ⟨I, U, e, hI⟩ := hchart c
  have hlip := lipschitz_of_periodicRay hy
  have hfix (γ : I.Element) : imageMotion I e γ (y c) = y c := by
    change e.symm (I.action γ (e (y c))) = y c
    rw [hI.fixes, e.symm_apply_apply]
  refine ⟨⟨I, U, e, offFaces v (contactFaces v (y c))⟩, hI.isChamber, isOpen_offFaces _, hI.agree,
    hp.room, hp.room ?_, fun γ hγ => ?_, ?_, _, rfl, hI.motions⟩
  · have h1 := hlip.dist_le_mul t s
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (by linarith [hc.1, hc.2])] at h1
    exact Metric.mem_closedBall.mpr h1
  · exact image_law hlip hc.1 hc.2 hp.before hp.after hd hd' _ (hfix γ) hγ
  · obtain ⟨M, hM, δ, hδ, hδ'⟩ := hlaw c
    obtain ⟨γ, rfl⟩ := (hI.motions M).mp hM
    have h1 : max s (c - δ / 2) < c := max_lt hc.1 (by linarith)
    have h2 : c < min t (c + δ / 2) := lt_min hc.2 (by linarith)
    refine ⟨γ, dist_of_dist_near hlip (le_max_left s (c - δ / 2)) h1 h2 (min_le_left _ _)
      hp.before hp.after _ (hfix γ) (hδ' _ ⟨?_, h1⟩ _ ⟨h2, ?_⟩)⟩
    · linarith [le_max_right s (c - δ / 2)]
    · linarith [min_le_right t (c + δ / 2)]

variable {O : DirectedOrbit v L} {q : ℕ} {a : Fin q → ℝ} {τ : ℕ → ℝ}

/-- The regions of the itinerary are cut out by faces, and the placed motions of its groups are the
products of the mirrors of the other faces. -/
def ImageItinerary.Adapted (I : ImageItinerary O a) : Prop :=
  ∀ j, ∃ J : Finset Face, I.region j = offFaces v J ∧
    ∀ M, M ∈ contactGroup v J ↔ ∃ γ, imageMotion (I.group j) (I.place j) γ = M

namespace PlaceData

/-- The end of the piece `j`. -/
private theorem end_cases (h : PlaceData v O.path L a τ) (j : Fin (q + 1)) :
    (j.succ + 1 = 0 ∧ τ (j + 1) = L) ∨ placeTime L a (j.succ + 1) = τ (j + 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · left
    rw [Fin.succ_last, Fin.val_last, h.last]
    exact ⟨Fin.last_add_one (q + 1), rfl⟩
  · right
    have h1 : j.castSucc.succ + 1 = j.succ.succ := by
      rw [← Fin.castSucc_succ]
      exact Fin.coeSucc_eq_succ
    rw [h1, Fin.val_castSucc]
    exact h.placeTime_succ j.succ

private theorem duration_succ (h : PlaceData v O.path L a τ) (j : Fin (q + 1)) :
    gapDuration L a j.succ = τ (j + 1) - τ j := by
  refine Fin.cases ?_ (fun l => ?_) j
  · change L - 0 - ∑ l, a l = _
    rw [h.sum_eq, Fin.val_zero, zero_add, h.zero]
    ring
  · rw [show gapDuration L a l.succ.succ = a l from delayPoint_later a (0, L) l, h.duration]
    rfl

/-- After the duration of a gap a path of the same period is at the next place. -/
theorem next_place (h : PlaceData v O.path L a τ) {y : Path} (hy : Function.Periodic y L)
    (j : Fin (q + 2)) : y (placeTime L a j + gapDuration L a j) = y (placeTime L a (j + 1)) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · have h1 : placeTime L a (0 + 1) = 0 := by
      rw [zero_add]
      rfl
    rw [h1]
    change y (0 + 0) = y 0
    rw [add_zero]
  · rw [h.duration_succ, h.placeTime_succ, add_sub_cancel]
    rcases h.end_cases j with ⟨h1, h2⟩ | h1
    · rw [h1, h2]
      change y L = y 0
      simpa using hy 0
    · rw [h1]

/-- **Unfolding along the pieces.** A closed ray that follows the image law and has reflection
groups at its points is unfolded by one choice of group elements. -/
theorem exists_itinerary (h : PlaceData v O.path L a τ) (hv : AffineIndependent ℝ v)
    (hchart : ∀ u, HasChart v (O.path u)) (hlaw : FollowsImageLaw v O.path) :
    ∃ I : ImageItinerary O a, I.Adapted := by
  have hy : PeriodicRay v L O.path := O.mem
  have hper := PeriodicRay.periodic hy
  let p (j : Fin (q + 2)) : Point := O.path (placeTime L a j)
  have hbary (j : Fin (q + 2)) : ∀ k, 0 < bary v k (p j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 := h.inside 0 (by omega)
      rw [h.zero] at h1
      exact h1
    · change ∀ k, 0 < bary v k (O.path (placeTime L a j.succ))
      rw [h.placeTime_succ]
      exact h.inside j j.isLt
  have hin (j : Fin (q + 2)) : p j ∈ (tetrahedronInterior v : Set Point) :=
    (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr (hbary j)
  choose ρ d hρ hd1 hd using fun j => exists_straight hy (hbary j)
  have hstraight (j) : StraightAt O.path (placeTime L a j) (d j) := ⟨ρ j, hρ j, hd j⟩
  have hbase (j : Fin (q + 2)) (hj : placeTime L a j = 0) : d j = O.dir := by
    have h1 := hstraight j
    rw [hj] at h1
    refine h1.unique ⟨O.radius, O.radius_pos, fun u hu => ?_⟩
    rw [zero_add]
    exact O.straight u hu
  have hd0 : d 0 = O.dir := hbase 0 rfl
  have hd1' : d 1 = O.dir := hbase 1 rfl
  have hend (j : Fin (q + 1)) : p (j.succ + 1) = O.path (τ (j + 1)) ∧
      StraightAt O.path (τ (j + 1)) (d (j.succ + 1)) := by
    rcases h.end_cases j with ⟨h1, h2⟩ | h1
    · have h3 : O.path L = O.path 0 := by simpa using hper 0
      rw [h1, h2]
      refine ⟨h3.symm, ρ 0, hρ 0, fun u hu => ?_⟩
      have h4 := hd 0 u hu
      change O.path (0 + u) = O.path 0 + u • d 0 at h4
      rw [h3, add_comm, hper u, ← h4, zero_add]
    · have h2 := hstraight (j.succ + 1)
      rw [h1] at h2
      refine ⟨?_, h2⟩
      change O.path (placeTime L a (j.succ + 1)) = _
      rw [h1]
  have hfits (j : Fin (q + 2)) :
      ∃ D : Chart, D.Fits v (p j) (p (j + 1)) (d j) (d (j + 1)) (gapDuration L a j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : d (0 + 1) = d 0 := by rw [zero_add, hd1', hd0]
      rw [h1]
      exact exists_fits_zero hv (hin 0)
    · obtain ⟨h1, h2⟩ := hend j
      have h3 := hstraight j.succ
      have h4 : p j.succ = O.path (τ j) := by
        change O.path (placeTime L a j.succ) = _
        rw [h.placeTime_succ]
      rw [h.placeTime_succ] at h3
      rw [h1, h4, h.duration_succ]
      exact exists_fits hy (h.step j j.isLt) hchart hlaw h3 h2
  choose D hD using hfits
  choose γ hγ using fun j => (hD j).straight
  obtain ⟨r, hr, hle⟩ := exists_pos_le_all hρ
  exact ⟨{
    group := fun j => (D j).group
    chamber := fun j => (D j).chamber
    isChamber := fun j => (hD j).isChamber
    place := fun j => (D j).place
    region := fun j => (D j).region
    isOpen := fun j => (hD j).isOpen
    agree := fun j => (hD j).agree
    reach := fun j => (hD j).reach
    inside := hin
    next := fun j => (hD j).next
    element := γ
    dir := d
    norm_dir := hd1
    dir_zero := hd0
    dir_one := hd1'
    unfold := fun j => ((hD j).law _ (hγ j)).1
    turn := fun j => ((hD j).law _ (hγ j)).2
    unique := fun j γ' h' => (hD j).unique (hin _) h' (hγ j)
    radius := r
    radius_pos := hr
    straight := fun j u hu => hd j u (hu.trans_le (hle j)) }, fun j => (hD j).adapted⟩

end PlaceData

end HearingTetrahedra.Wave.ImageEvaluation
