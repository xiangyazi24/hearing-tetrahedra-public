import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndLink
import HearingTetrahedra.Wave.RowEvaluation.BandFamily
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements
import HearingTetrahedra.Wave.OrbitCover.AltitudeStraight
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctArc

/-!
# The transverse vector of the altitude band at a tied end

At a tied end the end member is the common perpendicular of the two edges. Along its inner points
the band has one unit transverse vector. Near the foot on the edge with the right angle the squared
height of a member over either face of that edge is a quadratic function of the time, since the
reflections in the two faces preserve it. The members retrace themselves about the time of the foot,
so the transverse vector is parallel to both faces, hence to the edge.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ForbiddenTrace (mem_tetrahedronInterior_iff_bary)

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {x : ℝ → Path} {width sb tA : ℝ} {d : Point}

/-- The band `x` has the unit transverse vector `n`, orthogonal to `d`, at the time `tA - u` of
the member `s₀`. -/
private def AcrossAt (v : Fin 4 → Point) (x : ℝ → Path) (width s₀ tA : ℝ) (d : Point) (u : ℝ)
    (n : Point) : Prop :=
  ‖n‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧ ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ →
    ∀ t ∈ Icc (tA - u - τ) (tA - u + τ),
      x s t = x s₀ t + |s - s₀| • n ∧ x s t ∈ tetrahedronInterior v

/-- The reflections in two orthogonal faces preserve the absolute height over either of them. -/
private theorem abs_bary_contactGroup (hv : AffineIndependent ℝ v) {k l m : Face}
    (hkl : ⟪grad v k, grad v l⟫ = 0) (hm : m = k ∨ m = l) {J : Finset Face} (hJ : J ⊆ {k, l})
    {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ contactGroup v J) (w : Point) :
    |bary v m (M w)| = |bary v m w| := by
  let H : Subgroup (Point ≃ᵃⁱ[ℝ] Point) :=
    { carrier := {M | ∀ w : Point, |bary v m (M w)| = |bary v m w|}
      one_mem' := fun w => by rw [AffineIsometryEquiv.coe_one, id_eq]
      mul_mem' := fun {M M'} h h' w => by
        rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, h, h']
      inv_mem' := fun {M} h w => by
        have h1 := h (M⁻¹ w)
        rw [← Function.comp_apply (f := M), ← AffineIsometryEquiv.coe_mul, mul_inv_cancel,
          AffineIsometryEquiv.coe_one, id_eq] at h1
        exact h1.symm }
  have hle : contactGroup v J ≤ H := by
    refine (Subgroup.closure_le H).2 ?_
    rintro _ ⟨q, hq, rfl⟩ w
    by_cases hqm : q = m
    · rw [hqm, bary_faceReflect_self hv, abs_neg]
    have horth : ⟪grad v m, grad v q⟫ = 0 := by
      have hq' := hJ hq
      rw [Finset.mem_insert, Finset.mem_singleton] at hq'
      rcases hm with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact absurd rfl hqm
      · exact hkl
      · rw [real_inner_comm]; exact hkl
      · exact absurd rfl hqm
    rw [bary_faceReflect_face hv, horth, mul_zero, sub_zero]
  exact hle hM w

/-- The height over a face at a moved point. -/
private theorem bary_add_smul (m : Face) (p w : Point) (c : ℝ) :
    bary v m (p + c • w) = bary v m p + c * ⟪grad v m, w⟫ := by
  have h := bary_sub v m (p + c • w) p
  rw [add_sub_cancel_left, real_inner_smul_right] at h
  linear_combination h

/-- The squared height of a ray over a face of the right-angle edge is analytic at a time at which
it touches no other face. -/
private theorem analyticAt_sq_bary (hv : AffineIndependent ℝ v) {y : Path} (hy : y ∈ rays v L)
    (hlaw : FollowsImageLaw v y) {T : ℝ} (hch : HasChart v (y T)) {k l m : Face}
    (hkl : ⟪grad v k, grad v l⟫ = 0) (hm : m = k ∨ m = l)
    (hfaces : contactFaces v (y T) ⊆ {k, l}) :
    AnalyticAt ℝ (fun t => bary v m (y t) ^ 2) T := by
  obtain ⟨c, η, hη, left, right⟩ := foldGerm_of_ray hv hy hlaw hch
  have germ : (fun t => bary v m (y t) ^ 2) =ᶠ[𝓝 T]
      fun t => (bary v m (y T) + (t - T) * ⟪grad v m, c⟫) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (show T - η < T by linarith) (show T < T + η by linarith)]
      with t ht
    rcases le_total t T with h | h
    · rw [left t ⟨ht.1.le, h⟩, bary_add_smul]
    obtain ⟨M, hM, hMz⟩ : ∃ M ∈ contactGroup v (contactFaces v (y T)),
        M (y T + (t - T) • c) = fold v (y T) (y T + (t - T) • c) := by
      unfold fold
      split_ifs with h
      · exact ⟨_, h.choose_spec.1, rfl⟩
      · exact ⟨1, one_mem _, rfl⟩
    rw [← bary_add_smul, ← sq_abs, right t ⟨h, ht.2.le⟩, ← hMz,
      abs_bary_contactGroup hv hkl hm hfaces hM, sq_abs]
  refine AnalyticAt.congr ?_ germ.symm
  fun_prop

/-- A tied end member is inside between its two feet. -/
private theorem tied_inner (hv : AffineIndependent ℝ v) (hL : 0 < L) {i j k l : Face}
    {A B : Point} (E : TiedCorners v i j k l A B) (hB : B = A + (L / 2) • d) {u : ℝ}
    (hu : u ∈ Ioo 0 (L / 2)) : A + u • d ∈ tetrahedronInterior v := by
  rw [mem_tetrahedronInterior_iff_bary hv]
  intro m
  have hcover : 0 ≤ bary v m A ∧ 0 ≤ bary v m B ∧ 0 < bary v m A + bary v m B := by
    rcases E.cover m with rfl | rfl | rfl | rfl
    · exact ⟨E.A_i.ge, E.B_i.le, by rw [E.A_i, zero_add]; exact E.B_i⟩
    · exact ⟨E.A_j.ge, E.B_j.le, by rw [E.A_j, zero_add]; exact E.B_j⟩
    · exact ⟨E.A_k.le, E.B_k.ge, by rw [E.B_k, add_zero]; exact E.A_k⟩
    · exact ⟨E.A_l.le, E.B_l.ge, by rw [E.B_l, add_zero]; exact E.A_l⟩
  obtain ⟨hmA, hmB, hsum⟩ := hcover
  have hAB : bary v m B = bary v m A + L / 2 * ⟪grad v m, d⟫ := by rw [hB, bary_add_smul]
  have h : L / 2 * bary v m (A + u • d) = (L / 2 - u) * bary v m A + u * bary v m B := by
    rw [bary_add_smul, hAB]
    ring
  have h1 : 0 < L / 2 - u := by linarith [hu.2]
  refine pos_of_mul_pos_right (h ▸ ?_) (by linarith : (0 : ℝ) ≤ L / 2)
  rcases hmA.lt_or_eq with h2 | h2
  · exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (mul_nonneg hu.1.le hmB)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le hmA) (mul_pos hu.1 (by linarith))

/-- The band has a transverse vector at every inner time of the end member. -/
private theorem exists_acrossAt {b : Bool} {ι : Type*}
    (data : DirectedBand (ι := ι) v L width (fun _ => x)) (i₀ : ι) (hw : 0 < width)
    (hsb : sb = endParam width b) {A : Point} (_hd : ‖d‖ = 1)
    (hinner : ∀ u ∈ Ioo 0 (L / 2), A + u • d ∈ tetrahedronInterior v)
    (hback : ∀ u ∈ Icc 0 (L / 2), x sb (tA - u) = A + u • d) {u : ℝ} (hu : u ∈ Ioo 0 (L / 2)) :
    ∃ n, AcrossAt v x width sb tA d u n := by
  have hsbI : sb ∈ Icc 0 width := by
    rw [hsb]
    cases b
    exacts [⟨le_rfl, hw.le⟩, ⟨hw.le, le_rfl⟩]
  have hsign (s : ℝ) (hs : s ∈ Icc 0 width) :
      |s - sb| = (if b then (-1 : ℝ) else 1) * (s - sb) := by
    rw [hsb]
    cases b
    · change |s - 0| = 1 * (s - 0)
      rw [sub_zero, one_mul, abs_of_nonneg hs.1]
    · change |s - width| = -1 * (s - width)
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_one_mul]
  have hpt : x sb (tA - u) ∈ tetrahedronInterior v := by
    rw [hback u ⟨hu.1.le, hu.2.le⟩]
    exact hinner u hu
  obtain ⟨n₀, d₀, τ₀, δ₀, hn₀, hd₀, horth, hτ₀, hδ₀, fam⟩ :=
    data.straight i₀ sb hsbI (tA - u) hpt
  change ∀ s ∈ Icc 0 width, |s - sb| ≤ δ₀ → ∀ t ∈ Icc (tA - u - τ₀) (tA - u + τ₀),
    x s t = x sb (tA - u) + (t - (tA - u)) • d₀ + (s - sb) • n₀ at fam
  have along (t : ℝ) (ht : t ∈ Icc (tA - u - τ₀) (tA - u + τ₀)) :
      x sb t = x sb (tA - u) + (t - (tA - u)) • d₀ := by
    have h := fam sb hsbI (by rw [sub_self, abs_zero]; exact hδ₀.le) t ht
    rwa [sub_self, zero_smul, add_zero] at h
  obtain ⟨η, hη, hητ, hηu, hηL⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ τ₀ ∧ η ≤ u ∧ η ≤ L / 2 - u :=
    ⟨min τ₀ (min u (L / 2 - u)), lt_min hτ₀ (lt_min hu.1 (by linarith [hu.2])),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hdir : d₀ = -d := by
    have h := along (tA - u + η) ⟨by linarith, by linarith⟩
    rw [show tA - u + η = tA - (u - η) by ring, hback (u - η) ⟨by linarith, by linarith [hu.2]⟩,
      hback u ⟨hu.1.le, hu.2.le⟩, show tA - (u - η) - (tA - u) = η by ring] at h
    have h1 : η • d₀ = η • (-d) := by linear_combination (norm := module) -h
    exact smul_right_injective Point hη.ne' h1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if b then (-1 : ℝ) else 1 := ⟨_, rfl⟩
  have hσ1 : σ * σ = 1 := by rw [hσ]; cases b <;> norm_num
  have hσn : |σ| = 1 := by rw [hσ]; cases b <;> norm_num
  have hn : ‖σ • n₀‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσn, hn₀, one_mul]
  have hmem : A + u • d ∈ (tetrahedronInterior v : Set Point) := hinner u hu
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (tetrahedronInterior v).isOpen _ hmem
  refine ⟨σ • n₀, hn, ?_, min η (r / 3), min δ₀ (r / 3), lt_min hη (by linarith),
    lt_min hδ₀ (by linarith), fun s hs hsd t ht => ?_⟩
  · rw [real_inner_smul_left]
    rw [hdir, inner_neg_right, neg_eq_zero] at horth
    rw [horth, mul_zero]
  have htτ : t ∈ Icc (tA - u - τ₀) (tA - u + τ₀) :=
    ⟨by linarith [ht.1, min_le_left η (r / 3)], by linarith [ht.2, min_le_left η (r / 3)]⟩
  have hform : x s t = x sb t + |s - sb| • (σ • n₀) := by
    rw [fam s hs (hsd.trans (min_le_left _ _)) t htτ, ← along t htτ, smul_smul, hsign s hs,
      ← hσ, show σ * (s - sb) * σ = s - sb by linear_combination (s - sb) * hσ1]
  refine ⟨hform, hball ?_⟩
  have htu : |t - (tA - u)| ≤ r / 3 := abs_le.mpr
    ⟨by linarith [ht.1, min_le_right η (r / 3)], by linarith [ht.2, min_le_right η (r / 3)]⟩
  have hp : x s t - (A + u • d) = (t - (tA - u)) • d₀ + |s - sb| • (σ • n₀) := by
    rw [hform, along t htτ, hback u ⟨hu.1.le, hu.2.le⟩]
    module
  rw [Metric.mem_ball, dist_eq_norm, hp]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, hd₀, hn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_abs]
  linarith [hsd.trans (min_le_right δ₀ (r / 3))]

/-- There is only one transverse vector at a time. -/
private theorem acrossAt_unique {b : Bool} (hw : 0 < width) (hsb : sb = endParam width b)
    {u : ℝ} {n n' : Point} (h : AcrossAt v x width sb tA d u n)
    (h' : AcrossAt v x width sb tA d u n') : n = n' := by
  obtain ⟨-, -, τ, δ, hτ, hδ, f⟩ := h
  obtain ⟨-, -, τ', δ', hτ', hδ', f'⟩ := h'
  obtain ⟨s, hs, hpos, h1, h2⟩ : ∃ s ∈ Icc 0 width, 0 < |s - sb| ∧ |s - sb| ≤ δ ∧
      |s - sb| ≤ δ' := by
    obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ δ' ∧ r ≤ width :=
      ⟨min δ (min δ' width), lt_min hδ (lt_min hδ' hw), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    rw [hsb]
    cases b
    · refine ⟨r, ⟨hr.le, hr3⟩, ?_⟩
      change 0 < |r - 0| ∧ |r - 0| ≤ δ ∧ |r - 0| ≤ δ'
      rw [sub_zero, abs_of_pos hr]
      exact ⟨hr, hr1, hr2⟩
    · refine ⟨width - r, ⟨by linarith, by linarith⟩, ?_⟩
      change 0 < |width - r - width| ∧ |width - r - width| ≤ δ ∧ |width - r - width| ≤ δ'
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
      exact ⟨hr, hr1, hr2⟩
  have g := (f s hs h1 (tA - u) ⟨by linarith, by linarith⟩).1
  rw [(f' s hs h2 (tA - u) ⟨by linarith, by linarith⟩).1] at g
  exact (smul_right_injective Point hpos.ne' (add_left_cancel g)).symm

/-- A transverse vector at one time serves at the near times. -/
private theorem acrossAt_near {u : ℝ} {n : Point} (h : AcrossAt v x width sb tA d u n) :
    ∀ᶠ u' in 𝓝 u, AcrossAt v x width sb tA d u' n := by
  obtain ⟨hn, hnd, τ, δ, hτ, hδ, f⟩ := h
  filter_upwards [Metric.ball_mem_nhds u (half_pos hτ)] with u' hu'
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu'
  exact ⟨hn, hnd, τ / 2, δ, half_pos hτ, hδ, fun s hs hsd t ht =>
    f s hs hsd t ⟨by linarith [ht.1, hu'.2], by linarith [ht.2, hu'.1]⟩⟩

/-- **One transverse vector** serves along the whole segment. -/
private theorem exists_const_across {b : Bool} {ι : Type*}
    (data : DirectedBand (ι := ι) v L width (fun _ => x)) (i₀ : ι) (hw : 0 < width)
    (hsb : sb = endParam width b) (hL : 0 < L) {A : Point} (hd : ‖d‖ = 1)
    (hinner : ∀ u ∈ Ioo 0 (L / 2), A + u • d ∈ tetrahedronInterior v)
    (hback : ∀ u ∈ Icc 0 (L / 2), x sb (tA - u) = A + u • d) :
    ∃ nv : Point, ∀ u ∈ Ioo 0 (L / 2), AcrossAt v x width sb tA d u nv := by
  have exist (u : ℝ) (hu : u ∈ Ioo 0 (L / 2)) :=
    exists_acrossAt (tA := tA) data i₀ hw hsb hd hinner hback hu
  have hu₀ : L / 4 ∈ Ioo (0 : ℝ) (L / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨nv, hnv⟩ := exist _ hu₀
  refine ⟨nv, fun u hu => ?_⟩
  have : PreconnectedSpace (Ioo (0 : ℝ) (L / 2)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  choose M hM using fun w : Ioo (0 : ℝ) (L / 2) => exist w.1 w.2
  have lc : IsLocallyConstant M := by
    refine (IsLocallyConstant.iff_eventually_eq M).mpr fun w => ?_
    filter_upwards [(continuous_subtype_val.tendsto w).eventually (acrossAt_near (hM w))]
      with w' hw'
    exact acrossAt_unique hw hsb (hM w') hw'
  have h : M ⟨u, hu⟩ = nv := (lc.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨_, hu₀⟩).trans
    (acrossAt_unique hw hsb (hM ⟨_, hu₀⟩) hnv)
  exact h ▸ hM ⟨u, hu⟩

/-- The members retrace themselves about the time of the second foot of the end member. -/
private theorem members_symmetric (hv : AffineIndependent ℝ v) {hL : 0 < L} {N : ℕ}
    {rows : Fin N → PhysicalRow v hv L hL} {K : Set Path} {carried : Finset (Fin N)}
    {endRow : Bool → Fin N} {middle : Option (Fin N)}
    (data : AltitudeStraightData rows K carried x width endRow middle) (hsbI : sb ∈ Icc 0 width)
    {A : Point} (hrun : ∀ u ∈ Icc (-(L / 2)) (L / 2), x sb (tA + u) = A + |u| • d) :
    ∀ s ∈ Icc 0 width, ∀ u, x s (tA - L / 2 + u) = x s (tA - L / 2 - u) := by
  have hsray : ∀ s ∈ Icc 0 width, x s ∈ rays v L := fun s hs => data.directed.rays_mem 0 s hs
  have hper : ∀ s ∈ Icc 0 width, Function.Periodic (x s) L := fun s hs =>
    PeriodicRay.periodic (hsray s hs)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * tA = (n : ℝ) * L := by
    refine data.primitive sb hsbI (2 * tA) (ContinuousMap.ext fun t => ?_)
    have heven (r : ℝ) : x sb (tA + -r) = x sb (tA + r) := by
      have hP : Function.Periodic (fun r => x sb (tA + r)) L := fun r => by
        change x sb (tA + (r + L)) = x sb (tA + r)
        rw [← add_assoc, hper sb hsbI]
      set q := toIcoMod hL (-(L / 2)) r with hq
      have hm : q ∈ Ico (-(L / 2)) (-(L / 2) + L) := toIcoMod_mem_Ico hL _ r
      have e1 : x sb (tA + r) = x sb (tA + q) := by
        rw [hq, toIcoMod]
        exact (hP.sub_zsmul_eq _).symm
      have e2 : x sb (tA + -r) = x sb (tA + -q) := by
        have h : -q = -r + toIcoDiv hL (-(L / 2)) r • L := by
          rw [hq, toIcoMod]
          ring
        rw [h]
        exact (hP.zsmul (toIcoDiv hL (-(L / 2)) r) (-r)).symm
      rw [e1, e2, hrun q ⟨hm.1, by linarith [hm.2]⟩,
        hrun (-q) ⟨by linarith [hm.2], by linarith [hm.1]⟩, abs_neg]
    rw [timeShift_apply, ← data.retraces sb hsbI t, show t + 2 * tA = tA + -(-t - tA) by ring,
      heven, show tA + (-t - tA) = -t by ring]
  have hsym (s : ℝ) (hs : s ∈ Icc 0 width) (u : ℝ) : x s (tA + u) = x s (tA - u) := by
    rw [show tA + u = -(tA - u) + (n : ℝ) * L by rw [← hn]; ring]
    rw [(hper s hs).int_mul n, data.retraces s hs]
  intro s hs u
  rw [show tA - L / 2 + u = tA + (u - L / 2) by ring, hsym s hs,
    show tA - (u - L / 2) = tA - L / 2 - u + L by ring, hper s hs]

/-- **The transverse vector is parallel to the two faces** of the right-angle edge: the statement
for one member near the end. -/
private theorem across_parallel (hv : AffineIndependent ℝ v) (_hL : 0 < L) {y : Path}
    (hsR : y ∈ rays v L) (hlaw : FollowsImageLaw v y) (hchart : ∀ t, HasChart v (y t))
    {i j k l : Face} {A B nv : Point} (E : TiedCorners v i j k l A B) (hd : ‖d‖ = 1)
    (hnv : ‖nv‖ = 1) (hB : B = A + (L / 2) • d) {T₀ ξ τ r ρ : ℝ} (hT₀ : T₀ = tA - L / 2)
    (hξ : 0 < ξ) (hτ : 0 < τ) (hτξ : τ ≤ ξ / 2) (hr : 0 < r) (hξρ : ξ ≤ ρ / 8)
    (hrρ : r ≤ ρ / 8) (_hρ : 0 < ρ)
    (hball : ∀ p : Point, dist p B < ρ → 0 < bary v i p ∧ 0 < bary v j p)
    (hsym₀ : ∀ u, y (T₀ + u) = y (T₀ - u))
    (hwindow : ∀ t ∈ Icc (T₀ + ξ - τ) (T₀ + ξ + τ), y t = A + (tA - t) • d + r • nv)
    (m : Face) (hm : m = k ∨ m = l) : ⟪grad v m, nv⟫ = 0 := by
  have hnear (T : ℝ) (hT : T ∈ Ioo (T₀ - ξ) (T₀ + ξ + τ)) :
      contactFaces v (y T) ⊆ {k, l} := by
    intro m hm
    have h0 : bary v m (y T) = 0 := (Finset.mem_filter.1 hm).2
    have h1 : dist (y T) (y (T₀ + ξ)) ≤ 2 * ξ + τ := by
      refine ((lipschitz_of_periodicRay hsR).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      constructor <;> linarith [hT.1, hT.2]
    have h2 : dist (y (T₀ + ξ)) B ≤ ξ + r := by
      have e : y (T₀ + ξ) - B = (-ξ) • d + r • nv := by
        rw [hwindow _ ⟨by linarith, by linarith⟩, hB,
          show tA - (T₀ + ξ) = L / 2 - ξ by rw [hT₀]; ring]
        module
      rw [dist_eq_norm, e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hd, hnv, mul_one, mul_one, norm_neg,
        Real.norm_of_nonneg hξ.le, Real.norm_of_nonneg hr.le]
    obtain ⟨hi, hj⟩ := hball (y T) (by linarith [dist_triangle (y T) (y (T₀ + ξ)) B])
    rcases E.cover m with rfl | rfl | rfl | rfl
    · exact absurd h0 hi.ne'
    · exact absurd h0 hj.ne'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hmA : 0 < bary v m A := by
    rcases hm with rfl | rfl
    exacts [E.A_k, E.A_l]
  have hmB : bary v m B = 0 := by
    rcases hm with rfl | rfl
    exacts [E.B_k, E.B_l]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪grad v m, d⟫ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = ⟪grad v m, nv⟫ := ⟨_, rfl⟩
  have haA : bary v m A = -(L / 2 * a) := by
    have h : bary v m B = bary v m A + L / 2 * ⟪grad v m, d⟫ := by rw [hB, bary_add_smul]
    rw [hmB, ← ha] at h
    linear_combination -h
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero] at haA
    exact hmA.ne' haA
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => bary v m (y t) ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => (r * γ - a * (t - T₀)) ^ 2 := ⟨_, rfl⟩
  have hGan (S : Set ℝ) : AnalyticOnNhd ℝ G S := by
    intro t _
    rw [hG]
    fun_prop
  have hFan : AnalyticOnNhd ℝ F (Ioo (T₀ - ξ) (T₀ + ξ + τ)) := by
    intro T hT
    rw [hF]
    exact analyticAt_sq_bary hv hsR hlaw (hchart T) E.orthogonal hm (hnear T hT)
  have h0 : T₀ + ξ ∈ Ioo (T₀ - ξ) (T₀ + ξ + τ) := ⟨by linarith, by linarith⟩
  have hFG : F =ᶠ[𝓝 (T₀ + ξ)] G := by
    filter_upwards [Ioo_mem_nhds (show T₀ + ξ - τ < T₀ + ξ by linarith)
      (show T₀ + ξ < T₀ + ξ + τ by linarith)] with t ht
    rw [hF, hG]
    change bary v m (y t) ^ 2 = (r * γ - a * (t - T₀)) ^ 2
    rw [hwindow t ⟨ht.1.le, ht.2.le⟩, add_comm _ (r • nv), add_comm (r • nv),
      bary_add_smul, bary_add_smul, haA, ← ha, ← hγ, hT₀]
    ring
  have eq := hFan.eqOn_of_preconnected_of_eventuallyEq (hGan _) isPreconnected_Ioo h0 hFG
  have e1 := eq (show T₀ + ξ / 2 ∈ Ioo (T₀ - ξ) (T₀ + ξ + τ) from
    ⟨by linarith, by linarith⟩)
  have e2 := eq (show T₀ - ξ / 2 ∈ Ioo (T₀ - ξ) (T₀ + ξ + τ) from
    ⟨by linarith, by linarith⟩)
  rw [hF, hG] at e1 e2
  change bary v m (y (T₀ + ξ / 2)) ^ 2 = (r * γ - a * (T₀ + ξ / 2 - T₀)) ^ 2 at e1
  change bary v m (y (T₀ - ξ / 2)) ^ 2 = (r * γ - a * (T₀ - ξ / 2 - T₀)) ^ 2 at e2
  rw [← hsym₀, e1] at e2
  have h : (r * a * ξ) * γ = 0 := by linear_combination (-1 / 2 : ℝ) * e2
  rw [← hγ]
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero hr.ne' ha0) hξ.ne')

/-- **The transverse vector of the band** at a tied end. The end member runs along the segment
from `A` to `B = A + (L / 2) d`, is at `A` at the time `tA`, and lies on the edge of the faces `k`,
`l` at `B`. There is one unit vector along which the members near the end are translates of the
end member at every inner time of the segment, and it is parallel to the faces `k` and `l`. -/
theorem tied_band_normal (hv : AffineIndependent ℝ v) {hL : 0 < L} {N : ℕ}
    {rows : Fin N → PhysicalRow v hv L hL} {K : Set Path} {carried : Finset (Fin N)}
    {x : ℝ → Path} {width : ℝ} {endRow : Bool → Fin N} {middle : Option (Fin N)}
    (data : AltitudeStraightData rows K carried x width endRow middle) (b : Bool)
    {i j k l : Face} {A B d : Point} {tA : ℝ} (E : TiedCorners v i j k l A B) (hd : ‖d‖ = 1)
    (hB : B = A + (L / 2) • d)
    (hrun : ∀ u ∈ Icc (-(L / 2)) (L / 2), x (endParam width b) (tA + u) = A + |u| • d) :
    ∃ nv : Point, ‖nv‖ = 1 ∧ ⟪nv, d⟫ = 0 ∧
      (∀ u ∈ Ioo 0 (L / 2), ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧
        ∀ s ∈ Icc 0 width, |s - endParam width b| ≤ δ → ∀ t ∈ Icc (tA - u - τ) (tA - u + τ),
          x s t = x (endParam width b) t + |s - endParam width b| • nv ∧
            x s t ∈ tetrahedronInterior v) ∧
      ⟪grad v k, nv⟫ = 0 ∧ ⟪grad v l, nv⟫ = 0 := by
  have hw : 0 < width := data.band.width_pos
  set sb := endParam width b with hsb
  have hsbI : sb ∈ Icc 0 width := by
    rw [hsb]
    cases b
    exacts [⟨le_rfl, hw.le⟩, ⟨hw.le, le_rfl⟩]
  have hinner (u : ℝ) (hu : u ∈ Ioo 0 (L / 2)) := tied_inner hv hL E hB hu
  have hback (u : ℝ) (hu : u ∈ Icc 0 (L / 2)) : x sb (tA - u) = A + u • d := by
    rw [sub_eq_add_neg, hrun (-u) ⟨by linarith [hu.2], by linarith [hu.1, hu.2]⟩, abs_neg,
      abs_of_nonneg hu.1]
  obtain ⟨nv, everywhere⟩ :=
    exists_const_across data.directed 0 hw hsb hL hd hinner hback
  have hnv := everywhere (L / 4) ⟨by linarith, by linarith⟩
  have fam (u : ℝ) (hu : u ∈ Ioo 0 (L / 2)) := (everywhere u hu).2.2
  refine ⟨nv, hnv.1, hnv.2.1, fam, ?_⟩
  have hsym₀ := members_symmetric hv data hsbI hrun
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = tA - L / 2 := ⟨_, rfl⟩
  rw [← hT₀] at hsym₀
  -- a ball about the second foot off the faces at the first foot
  have hcont (m : Face) : Continuous fun p : Point => bary v m p := by
    have h : (fun p : Point => bary v m p) = fun p => bary v m B + ⟪grad v m, p - B⟫ := by
      funext p
      rw [← bary_sub]
      ring
    rw [h]
    fun_prop
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : Point, dist p B < ρ →
      0 < bary v i p ∧ 0 < bary v j p := by
    have h := ((hcont i).continuousAt.eventually_const_lt E.B_i).and
      ((hcont j).continuousAt.eventually_const_lt E.B_j)
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ρ, hρ, fun p hp => h hp⟩
  obtain ⟨ξ, hξ, hξL, hξρ⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ L / 8 ∧ ξ ≤ ρ / 8 :=
    ⟨min (L / 8) (ρ / 8), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨τ₁, δ, hτ₁, hδ, f⟩ := fam (L / 2 - ξ) ⟨by linarith, by linarith⟩
  obtain ⟨τ, hτ, hττ, hτξ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₁ ∧ τ ≤ ξ / 2 :=
    ⟨min τ₁ (ξ / 2), lt_min hτ₁ (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hsO, hsabs, hrδ, hrρ⟩ : ∃ s ∈ Ioo 0 width, 0 < |s - sb| ∧ |s - sb| ≤ δ ∧
      |s - sb| ≤ ρ / 8 := by
    obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ ρ / 8 ∧ r ≤ width / 2 :=
      ⟨min δ (min (ρ / 8) (width / 2)), lt_min hδ (lt_min (by linarith) (half_pos hw)),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    rw [hsb]
    cases b
    · refine ⟨r, ⟨hr, by linarith⟩, ?_⟩
      change 0 < |r - 0| ∧ |r - 0| ≤ δ ∧ |r - 0| ≤ ρ / 8
      rw [sub_zero, abs_of_pos hr]
      exact ⟨hr, hr1, hr2⟩
    · refine ⟨width - r, ⟨by linarith, by linarith⟩, ?_⟩
      change 0 < |width - r - width| ∧ |width - r - width| ≤ δ ∧ |width - r - width| ≤ ρ / 8
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
      exact ⟨hr, hr1, hr2⟩
  have hs : s ∈ Icc 0 width := ⟨hsO.1.le, hsO.2.le⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = |s - sb| := ⟨_, rfl⟩
  rw [← hr] at hsabs hrδ hrρ
  have hwindow (t : ℝ) (ht : t ∈ Icc (T₀ + ξ - τ) (T₀ + ξ + τ)) :
      x s t = A + (tA - t) • d + r • nv := by
    have e : tA - (L / 2 - ξ) = T₀ + ξ := by rw [hT₀]; ring
    rw [(f s hs (hr ▸ hrδ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1, ← hr]
    have h := hback (tA - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_sub_cancel] at h
    rw [h]
  have key := across_parallel (tA := tA) (d := d) hv hL (data.directed.rays_mem 0 s hs)
    (data.directed.member 0 s hsO).law (fun t => (data.regular s hsO t).2.1) E hd hnv.1 hB hT₀
    hξ hτ hτξ hsabs hξρ hrρ hρ hball (hsym₀ s hs) hwindow
  exact ⟨key k (Or.inl rfl), key l (Or.inr rfl)⟩

end HearingTetrahedra.Wave.RowEvaluation
