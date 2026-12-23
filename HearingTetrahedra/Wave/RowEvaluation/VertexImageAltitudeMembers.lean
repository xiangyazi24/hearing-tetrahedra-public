import HearingTetrahedra.Wave.ImageEvaluation.OrbitIsolation
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRays
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctLaw
import HearingTetrahedra.Wave.RowEvaluation.RayDeterminism
import HearingTetrahedra.Wave.RowEvaluation.RemainderPieces
import HearingTetrahedra.Wave.RowEvaluation.VertexImageAltitudeBand

/-!
# The members of the altitude band that the remainder takes

After the end sections the band keeps the members with parameter in a compact set away from the
tied ends, and away from the vertex of the altitude unless both ties hold. These rays form a
compact family. They follow the image law, have balls of images and charts at every point, meet
the interior and are determined by two nearby deep positions, so the remainder is a finite sum
of pieces with image models.
-/

noncomputable section

open Filter Set Function TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open ProductEndpoint HearingTetrahedra.Rigidity HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation
open scoped ContDiff Topology RealInnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.RowEvaluation

open ProductChart

variable {v : Fin 4 → Point} {L : ℝ} {A : MinimumAltitudeChart v}
  {G : ProductGeometry A.vertices}

/-- The mirror of a face through a point acts on displacements from the point by the linear
reflection in the normal of the face. -/
private theorem faceReflect_add (hv : AffineIndependent ℝ v) {a : Fin 4} {x : Point}
    (ha : bary v a x = 0) (w : Point) :
    faceReflect v a (x + w) =
      x + (w - (2 * ⟪grad v a, w⟫ / ‖grad v a‖ ^ 2) • grad v a) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, a ≠ j := by
    have h : ∀ a : Fin 4, ∃ j : Fin 4, a ≠ j := by decide
    exact h a
  have h1 := faceReflect_apply_of_bary hv ha
  rw [ImageEvaluation.faceReflect_apply hv hj] at h1
  rw [ImageEvaluation.faceReflect_apply hv hj]
  have h2 : x + w - v j = (x - v j) + w := by abel
  have h3 : (2 * ⟪‖grad v a‖⁻¹ • grad v a, x - v j⟫) • (‖grad v a‖⁻¹ • grad v a) = 0 :=
    sub_eq_self.mp h1
  rw [h2, inner_add_right, mul_add, add_smul, h3, zero_add, real_inner_smul_left, smul_smul,
    add_sub_assoc]
  congr 3
  ring

/-- The mirror of a face of the chart, in terms of the normals of the chart. -/
private theorem faceReflect_chart (hv : AffineIndependent ℝ v) {m : Fin 3} {x : Point}
    (hm : bary v (A.perm m.succ) x = 0) (w : Point) :
    faceReflect v (A.perm m.succ) (x + w) =
      x + (w - (2 * ⟪altitudeNormals A.vertices m, w⟫ / ‖altitudeNormals A.vertices m‖ ^ 2) •
        altitudeNormals A.vertices m) := by
  have hc := A.scale_pos
  have h : grad v (A.perm m.succ) = A.scale • altitudeNormals A.vertices m := by
    rw [altitudeNormals, chart_grad A hv, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [faceReflect_add hv hm, h, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le,
    smul_smul]
  congr 3
  field_simp

/-- Off the edges a turn is straight or a mirror reflection. -/
private theorem exists_turn_mirror {y : Path} (hy : PeriodicRay v L y) (hv : AffineIndependent ℝ v)
    {t δ : ℝ} {a b : Point} (hδ : 0 < δ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hpre : ∀ s ∈ Icc 0 δ, y (t - s) = y t - s • a)
    (hpost : ∀ s ∈ Icc 0 δ, y (t + s) = y t + s • b) (hcard : (contactFaces v (y t)).card ≤ 1) :
    ∃ M ∈ contactGroup v (contactFaces v (y t)),
      ∀ s : ℝ, M (y t + s • b) = y t + s • a := by
  have hcons (w : Point) (hw : w ∈ tangent v (y t)) : ⟪w, a⟫ = ⟪w, b⟫ := by
    obtain ⟨Γ, hΓ, _, hs⟩ := hy
    obtain ⟨α, hα⟩ := eventually_tangential_motion hΓ t (w := w) (by rwa [hs])
    simp only [hs] at hα
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hα
    obtain ⟨h, h0, h1, h2⟩ : ∃ h : ℝ, 0 < h ∧ h < r ∧ h ≤ δ :=
      ⟨min (r / 2) δ, lt_min (by linarith) hδ, (min_le_left _ _).trans_lt (by linarith),
        min_le_right _ _⟩
    have e1 := hsub (y := t - h) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h0]
      exact h1)
    have e2 := hsub (y := t + h) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]
      exact h1)
    rw [hpre h ⟨h0.le, h2⟩, inner_sub_right, real_inner_smul_right] at e1
    rw [hpost h ⟨h0.le, h2⟩, inner_add_right, real_inner_smul_right] at e2
    have e3 : h * ⟪w, a⟫ = h * ⟪w, b⟫ := by linear_combination -e1 - e2
    exact mul_left_cancel₀ h0.ne' e3
  have hmemc (j : Fin 4) (hj : j ∈ faces v (y t)) : j ∈ contactFaces v (y t) := by
    simpa [contactFaces, mem_faces] using hj
  by_cases hab : a = b
  · exact ⟨1, one_mem _, fun s => by rw [hab]; rfl⟩
  have hcard1 : (contactFaces v (y t)).card = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    swap
    · exact h1
    refine absurd ?_ hab
    have h2 := hcons (a - b) fun j hj => by
      have h3 := hmemc j hj
      rw [Finset.card_eq_zero.mp h0] at h3
      exact absurd h3 (Finset.notMem_empty j)
    rw [← sub_eq_zero, ← inner_sub_right] at h2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
  have hkz : bary v k (y t) = 0 := by
    have h : k ∈ contactFaces v (y t) := by simp [hk]
    simpa [contactFaces] using h
  have htan (w : Point) (hw : ⟪grad v k, w⟫ = 0) : w ∈ tangent v (y t) := fun j hj => by
    have h3 := hmemc j hj
    rw [hk, Finset.mem_singleton] at h3
    rwa [h3]
  have hmem : b - a ∈ (ℝ ∙ grad v k) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ grad v k)]
    refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
    rw [inner_sub_right, hcons w (htan w
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)), sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hg := HearingTetrahedra.FirstActive.grad_ne_zero hv k
  have hg2 : ‖grad v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hbe : b = a + c • grad v k := by
    rw [hc]
    abel
  have hc0 : c ≠ 0 := fun h => by
    rw [h, zero_smul] at hbe
    exact hab (by rw [hbe, add_zero])
  have hbb : 2 * ⟪grad v k, b⟫ = c * ‖grad v k‖ ^ 2 := by
    have h1 : ‖a‖ ^ 2 = ‖b - c • grad v k‖ ^ 2 := by
      rw [hbe, add_sub_cancel_right]
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      ha, hb, real_inner_comm] at h1
    have h2 : c * (2 * ⟪grad v k, b⟫ - c * ‖grad v k‖ ^ 2) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc0)
  refine ⟨faceReflect v k, Subgroup.subset_closure ⟨k, by simp [hk], rfl⟩, fun s => ?_⟩
  rw [faceReflect_add hv hkz, real_inner_smul_right]
  have h1 : 2 * (s * ⟪grad v k, b⟫) / ‖grad v k‖ ^ 2 = s * c := by
    rw [div_eq_iff hg2]
    linear_combination s * hbb
  rw [h1, hbe]
  module

/-- The image law follows from a motion at every time that turns the outgoing germ into the
incoming one. -/
private theorem law_of_turn {y : Path} {t δ : ℝ} {a b : Point} (hδ : 0 < δ) (ha : ‖a‖ = 1)
    (hpre : ∀ s ∈ Icc 0 δ, y (t - s) = y t - s • a)
    (hpost : ∀ s ∈ Icc 0 δ, y (t + s) = y t + s • b) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v (y t)))
    (hturn : ∀ s : ℝ, M (y t + s • b) = y t + s • a) :
    ∃ M ∈ contactGroup v (contactFaces v (y t)), ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Ioo (t - δ) t, ∀ u ∈ Ioo t (t + δ), dist (y s) (M (y u)) = u - s := by
  refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
  have h1 := hpre (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 := hpost (u - t) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [sub_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  rw [h1, h2, hturn, dist_eq_norm,
    show y t - (t - s) • a - (y t + (u - t) • a) = -((u - s) • a) by module, norm_neg,
    norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith [hs.2, hu.1])]

/-- At a turning time of the fold the member retraces its path: both germs run along the last
flight of the member. -/
private theorem member_germ {r : ℝ} (h0 : 0 ≤ r) {t : ℝ} (hτ : foldTime (A.scale * t) = 1)
    {b : Point} (hb : ∀ u : ℝ, 0 ≤ u → u ≤ (if r = 0 then 1 else r) →
      member G r (1 - u) = member G r 1 + u • b) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ s ∈ Icc 0 δ, altitudePath A G r (t - s) = altitudePath A G r t + s • b) ∧
      (∀ s ∈ Icc 0 δ, altitudePath A G r (t + s) = altitudePath A G r t + s • b) := by
  have hc := A.scale_pos
  set ℓ : ℝ := if r = 0 then 1 else min r 1 with hℓ
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    split_ifs with h
    · exact one_pos
    · exact lt_min (lt_of_le_of_ne h0 (Ne.symm h)) one_pos
  have hℓ1 : ℓ ≤ 1 := by
    rw [hℓ]
    split_ifs
    exacts [le_rfl, min_le_right _ _]
  have hℓr : ℓ ≤ if r = 0 then 1 else r := by
    rw [hℓ]
    split_ifs
    exacts [le_rfl, min_le_left _ _]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, A.scale * t = n * 2 + 1 := by
    obtain ⟨n, h | h⟩ := exists_foldTime (A.scale * t)
    · exact ⟨n, by rw [hτ] at h; exact h⟩
    · refine ⟨n - 1, ?_⟩
      rw [hτ] at h
      push_cast
      linarith
  have hfold (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
      foldTime (A.scale * t + u) = 1 - u ∧ foldTime (A.scale * t - u) = 1 - u := by
    have h1 : foldTime (1 - u) = 1 - u := foldTime_eq ⟨by linarith, by linarith⟩
    have h2 (w : ℝ) : foldTime (n * 2 + w) = foldTime w := by
      have h := foldTime_periodic.int_mul n w
      rwa [add_comm] at h
    constructor
    · rw [hn, add_assoc, h2, ← foldTime_neg]
      have h := foldTime_periodic (-(1 + u))
      rw [show -(1 + u) + 2 = 1 - u by ring] at h
      rw [← h, h1]
    · rw [hn, add_sub_assoc, h2, h1]
  have hval (z : ℝ) : altitudePath A G r z =
      A.scale⁻¹ • (A.vertices 0 + member G r (foldTime (A.scale * z))) := by
    rw [altitudePath_apply, path_apply]
  have hgerm (s : ℝ) (hs : s ∈ Icc 0 (ℓ / A.scale)) (z : ℝ)
      (hz : foldTime (A.scale * z) = 1 - A.scale * s) :
      altitudePath A G r z = altitudePath A G r t + s • b := by
    have hu0 : 0 ≤ A.scale * s := mul_nonneg hc.le hs.1
    have hu : A.scale * s ≤ ℓ := by
      have h := mul_le_mul_of_nonneg_left hs.2 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h
    rw [hval, hval, hz, hτ, hb _ hu0 (hu.trans hℓr), ← add_assoc,
      smul_add A.scale⁻¹ (A.vertices 0 + member G r 1), smul_smul, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]
  refine ⟨ℓ / A.scale, div_pos hℓ0 hc, fun s hs => ?_, fun s hs => ?_⟩ <;>
  · have hu0 : 0 ≤ A.scale * s := mul_nonneg hc.le hs.1
    have hu1 : A.scale * s ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hs.2 hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h
      exact h.trans hℓ1
    refine hgerm s hs _ ?_
    first
      | rw [mul_sub]; exact (hfold _ hu0 hu1).2
      | rw [mul_add]; exact (hfold _ hu0 hu1).1

/-- The last flight of a member with nonnegative parameter. -/
private theorem member_last {r : ℝ} (h0 : 0 ≤ r) :
    ∀ u : ℝ, 0 ≤ u → u ≤ (if r = 0 then 1 else r) →
      member G r (1 - u) = member G r 1 + u •
        (if r = 0 then altitudeBaseNormal A.vertices
          else altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.k) := by
  intro u hu hur
  by_cases hr : r = 0
  · rw [if_pos hr] at hur
    rw [if_pos hr, hr, member_zero G (by linarith), member_zero G le_rfl]
    module
  rw [if_neg hr] at hur
  rw [if_neg hr, member, if_pos h0, member, if_pos h0, flight, flight,
    min_eq_right (by linarith : 1 - r ≤ 1 - u), min_eq_right (by linarith : 1 - r ≤ 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - u - (1 - r)),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - (1 - r))]
  module

/-- **The image law for the members with nonnegative parameter.** -/
private theorem law_nonneg (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2) {r : ℝ}
    (hr : r ∈ params G) (h0 : 0 ≤ r) (h1 : r < 1)
    (htie : r = 0 → sqJ G = 2 * pairing G ∧ sqK G = 2 * pairing G) :
    FollowsImageLaw v (altitudePath A G r) := by
  have hc := A.scale_pos
  have hmem : altitudePath A G r ∈ altitudeFamily A G := by
    refine ⟨0, r, hr, ContinuousMap.ext fun s => ?_⟩
    rw [shiftPath_apply, add_zero, scalePath_apply, altitudePath_apply, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul, mul_div_cancel₀ _ hc.ne']
  have hray := altitudeFamily_subset_rays hv hA hmem
  intro t
  obtain ⟨δ, a, b, hδ, ha, hb, hpre, hpost⟩ := exists_straight_germs hray t
  by_cases hcard : (contactFaces v (altitudePath A G r t)).card ≤ 1
  · obtain ⟨M, hM, hturn⟩ := exists_turn_mirror hray hv hδ ha hb hpre hpost hcard
    exact law_of_turn hδ ha hpre hpost hM hturn
  set x := altitudePath A G r t with hx
  have hbary (m : Fin 4) :
      bary v (A.perm m) x = bary A.vertices m (path G r (foldTime (A.scale * t))) := by
    rw [hx, altitudePath_apply, ← chart_bary A hv, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      path_fold]
  have hτ : foldTime (A.scale * t) = 1 := by
    obtain ⟨c, hc', d, hd, hcd⟩ := Finset.one_lt_card.mp (not_le.mp hcard)
    obtain ⟨c', rfl⟩ := A.perm.surjective c
    obtain ⟨d', rfl⟩ := A.perm.surjective d
    have hc0 : bary v (A.perm c') x = 0 := by simpa [contactFaces] using hc'
    have hd0 : bary v (A.perm d') x = 0 := by simpa [contactFaces] using hd
    rcases two_faces G hr (foldTime_mem _) (fun h => hcd (by rw [h]))
      ((hbary _).symm.trans hc0) ((hbary _).symm.trans hd0) with h | ⟨-, h | h⟩
    · exact h
    · exact absurd h h1.ne
    · linarith
  -- the germs retrace the last flight
  set w : Point := if r = 0 then altitudeBaseNormal A.vertices
    else altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.k with hw
  obtain ⟨δ', hδ', hm, hp⟩ := member_germ (A := A) (G := G) h0 hτ (b := w) (member_last h0)
  rw [← hx] at hm hp
  have hμ : 0 < min δ δ' := lt_min hδ hδ'
  have haw : a = -w := by
    have e1 := hpre _ ⟨hμ.le, min_le_left _ _⟩
    have e2 := hm _ ⟨hμ.le, min_le_right _ _⟩
    rw [e1, sub_eq_add_neg, ← smul_neg] at e2
    have e3 := smul_right_injective Point hμ.ne' (add_left_cancel e2)
    rw [← e3, neg_neg]
  have hbw : b = w := by
    have e1 := hpost _ ⟨hμ.le, min_le_left _ _⟩
    have e2 := hp _ ⟨hμ.le, min_le_right _ _⟩
    rw [e1] at e2
    exact smul_right_injective Point hμ.ne' (add_left_cancel e2)
  have hturn (M : Point ≃ᵃⁱ[ℝ] Point) (hM : ∀ s : ℝ, M (x + s • w) = x - s • w) (s : ℝ) :
      M (x + s • b) = x + s • a := by
    rw [hbw, haw, hM, smul_neg, ← sub_eq_add_neg]
  -- the normals of the chart
  obtain ⟨z0, zi, zj, zk⟩ := zeros G hr (foldTime_mem (A.scale * t))
  have hzi : bary v (A.perm G.i.succ) x = 0 := (hbary _).trans (zi.mpr hτ)
  have hzj : bary v (A.perm G.j.succ) x = 0 :=
    (hbary _).trans (zj.mpr (by rw [hτ, min_eq_right h0, add_zero]))
  have hmemJ (m : Fin 4) (hm0 : bary v m x = 0) :
      faceReflect v m ∈ contactGroup v (contactFaces v x) :=
    Subgroup.subset_closure ⟨m, by simpa [contactFaces] using hm0, rfl⟩
  have hjj : ‖altitudeNormals A.vertices G.j‖ ^ 2 = sqJ G := rfl
  have hkk : ‖altitudeNormals A.vertices G.k‖ ^ 2 = sqK G := rfl
  have hii : ‖altitudeNormals A.vertices G.i‖ ^ 2 ≠ 0 := by
    rw [G.axial_normal, norm_smul, G.norm_axis, mul_one, Real.norm_of_nonneg G.scale_pos.le]
    exact pow_ne_zero 2 G.scale_pos.ne'
  have haxis : ⟪G.axis, G.axis⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, G.norm_axis, one_pow]
  have haj := G.orthogonal_j
  have hak := G.orthogonal_k
  have hbase := G.base_decomposition
  have hsqJ : 0 < sqJ G := by
    have h := coneForm G
    have h1 := h.guard_x
    have h2 := h.X_pos
    linarith
  -- the reflection in the axial face negates the axial component
  have hRi (z : Point) (hz : ⟪G.axis, z⟫ = 0) (hz0 : bary v (A.perm G.i.succ) x = 0) (s : ℝ) :
      faceReflect v (A.perm G.i.succ) (x + s • (G.scale • G.axis - z)) =
        x - s • (G.scale • G.axis + z) := by
    rw [faceReflect_chart hv hz0, sub_eq_add_neg x]
    congr 1
    have hn : ‖altitudeNormals A.vertices G.i‖ ^ 2 = G.scale ^ 2 := by
      rw [G.axial_normal, norm_smul, G.norm_axis, mul_one, Real.norm_of_nonneg G.scale_pos.le]
    have hin : ⟪altitudeNormals A.vertices G.i, s • (G.scale • G.axis - z)⟫ =
        s * G.scale ^ 2 := by
      rw [G.axial_normal, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
        real_inner_smul_right, haxis, hz]
      ring
    have h2 : 2 * (s * G.scale ^ 2) / G.scale ^ 2 = 2 * s := by
      have := G.scale_pos.ne'
      field_simp
    rw [hin, hn, h2, G.axial_normal]
    module
  by_cases hr0 : r = 0
  · obtain ⟨hj, hk⟩ := htie hr0
    have hzk : bary v (A.perm G.k.succ) x = 0 :=
      (hbary _).trans (zk.mpr (by rw [hτ, hr0, max_self, sub_zero]))
    have hwe : w = G.scale • G.axis +
        (altitudeNormals A.vertices G.j + altitudeNormals A.vertices G.k) := by
      rw [hw, if_pos hr0, hbase]
    have hP : 0 < pairing G := neg_pos.mpr G.planar_inner_neg
    set nj := altitudeNormals A.vertices G.j with hnj
    set nk := altitudeNormals A.vertices G.k with hnk
    have hjk : ⟪nj, nk⟫ = -pairing G := inner_jk G
    have hkj : ⟪nk, nj⟫ = -pairing G := inner_kj G
    have hjj' : ⟪nj, nj⟫ = 2 * pairing G := (inner_jj G).trans hj
    have hkk' : ⟪nk, nk⟫ = 2 * pairing G := (inner_kk G).trans hk
    have haj' : ⟪nj, G.axis⟫ = 0 := by rw [real_inner_comm]; exact haj
    have hak' : ⟪nk, G.axis⟫ = 0 := by rw [real_inner_comm]; exact hak
    have hsj (z : Point) (c : ℝ) (hz : ⟪nj, z⟫ = c * pairing G) :
        faceReflect v (A.perm G.j.succ) (x + z) = x + (z - c • nj) := by
      rw [faceReflect_chart hv hzj, ← hnj, hz, hnj, hjj, hj, ← hnj]
      congr 3
      field_simp
    have hsk (z : Point) (c : ℝ) (hz : ⟪nk, z⟫ = c * pairing G) :
        faceReflect v (A.perm G.k.succ) (x + z) = x + (z - c • nk) := by
      rw [faceReflect_chart hv hzk, ← hnk, hz, hnk, hkk, hk, ← hnk]
      congr 3
      field_simp
    have hplanar (s : ℝ) : faceReflect v (A.perm G.j.succ) (faceReflect v (A.perm G.k.succ)
        (faceReflect v (A.perm G.j.succ) (x + s • w))) =
          x + s • (G.scale • G.axis - (nj + nk)) := by
      have e1 : ⟪nj, s • w⟫ = s * pairing G := by
        rw [hwe, real_inner_smul_right, inner_add_right, inner_add_right, real_inner_smul_right,
          haj', hjj', hjk]
        ring
      have e2 : s • w - s • nj = s • (G.scale • G.axis + nk) := by
        rw [hwe]
        module
      have e3 : ⟪nk, s • (G.scale • G.axis + nk)⟫ = (2 * s) * pairing G := by
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, hak', hkk']
        ring
      have e4 : s • (G.scale • G.axis + nk) - (2 * s) • nk = s • (G.scale • G.axis - nk) := by
        module
      have e5 : ⟪nj, s • (G.scale • G.axis - nk)⟫ = s * pairing G := by
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, haj', hjk]
        ring
      have e6 : s • (G.scale • G.axis - nk) - s • nj = s • (G.scale • G.axis - (nj + nk)) := by
        module
      rw [hsj _ s e1, e2, hsk _ (2 * s) e3, e4, hsj _ s e5, e6]
    have hz : ⟪G.axis, nj + nk⟫ = 0 := by rw [inner_add_right, haj, hak, add_zero]
    let M := faceReflect v (A.perm G.i.succ) * (faceReflect v (A.perm G.j.succ) *
      (faceReflect v (A.perm G.k.succ) * faceReflect v (A.perm G.j.succ)))
    have hM : M ∈ contactGroup v (contactFaces v x) :=
      mul_mem (hmemJ _ hzi) (mul_mem (hmemJ _ hzj) (mul_mem (hmemJ _ hzk) (hmemJ _ hzj)))
    refine law_of_turn hδ ha hpre hpost hM (hturn M fun s => ?_)
    change faceReflect v (A.perm G.i.succ) (faceReflect v (A.perm G.j.succ)
      (faceReflect v (A.perm G.k.succ) (faceReflect v (A.perm G.j.succ) (x + s • w)))) = _
    rw [hplanar, hRi _ hz hzi, hwe]
  · have hwe : w = G.scale • G.axis + altitudeNormals A.vertices G.j := by
      rw [hw, if_neg hr0, hbase]
      abel
    set nj := altitudeNormals A.vertices G.j with hnj
    have haj' : ⟪nj, G.axis⟫ = 0 := by rw [real_inner_comm]; exact haj
    have hRj (s : ℝ) : faceReflect v (A.perm G.j.succ) (x + s • w) =
        x + s • (G.scale • G.axis - nj) := by
      have e1 : ⟪nj, s • w⟫ = s * sqJ G := by
        rw [hwe, real_inner_smul_right, inner_add_right, real_inner_smul_right, haj']
        rw [mul_zero, zero_add]
        exact congrArg (s * ·) (inner_jj G)
      have h2 : 2 * (s * sqJ G) / sqJ G = 2 * s := by
        have := hsqJ.ne'
        field_simp
      rw [faceReflect_chart hv hzj, ← hnj, e1, hnj, hjj, ← hnj, h2, hwe]
      congr 1
      module
    let M := faceReflect v (A.perm G.i.succ) * faceReflect v (A.perm G.j.succ)
    have hM : M ∈ contactGroup v (contactFaces v x) := mul_mem (hmemJ _ hzi) (hmemJ _ hzj)
    refine law_of_turn hδ ha hpre hpost hM (hturn M fun s => ?_)
    change faceReflect v (A.perm G.i.succ) (faceReflect v (A.perm G.j.succ) (x + s • w)) = _
    rw [hRj, hRi _ haj hzi, hwe]

/-- **The image law along the altitude band.** Every member other than the tied ends follows the
image law; at the member through the vertex of the altitude both ties are needed. -/
theorem followsImageLaw_altitudePath (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2) {r : ℝ}
    (hr : r ∈ params G) (h1 : r ∈ Ioo (-1 : ℝ) 1)
    (htie : r = 0 → sqJ G = 2 * pairing G ∧ sqK G = 2 * pairing G) :
    FollowsImageLaw v (altitudePath A G r) := by
  rcases le_total 0 r with h | h
  · exact law_nonneg hv hA hr h h1.2 htie
  have he : altitudePath A G.swapPlanar (-r) = altitudePath A G r := by
    rw [altitudePath, altitudePath, path_swap, neg_neg]
  rw [← he]
  refine law_nonneg hv hA (G := G.swapPlanar) ?_ (neg_nonneg.mpr h) (by linarith [h1.1])
    fun h0 => ?_
  · rcases hr with h2 | ⟨t, h2⟩ | ⟨t, h2⟩
    · exact Or.inl (by rw [h2, neg_zero])
    · have h3 : r = 0 := le_antisymm h h2.1
      exact Or.inl (by rw [h3, neg_zero])
    · refine Or.inr (Or.inl ⟨?_, by linarith [h2.2], by linarith [h2.1]⟩)
      rw [pairing_swap]
      exact t
  · obtain ⟨hj, hk⟩ := htie (neg_eq_zero.mp h0)
    exact ⟨by rw [pairing_swap]; exact hk, by rw [pairing_swap]; exact hj⟩

end HearingTetrahedra.Wave.RowEvaluation
