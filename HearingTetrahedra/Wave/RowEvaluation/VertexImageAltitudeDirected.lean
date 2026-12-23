import HearingTetrahedra.Wave.OrbitCover.AltitudeCensusMember
import HearingTetrahedra.Wave.OrbitCover.BandCompactness
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.OrbitCover.OpticalBandDisk
import HearingTetrahedra.Wave.OrbitCover.OpticalBandParity
import HearingTetrahedra.Wave.RowEvaluation.BandFamily
import HearingTetrahedra.Wave.RowEvaluation.VertexImageAltitudeMembers

/-!
# The altitude band as a directed band

The rays of the altitude band retrace themselves, so the band is one directed family. Its
parameter is the transverse arclength. The time and the parameter are Cartesian coordinates at
interior points, members that agree up to a time shift coincide, and the composite of the
motions over a period is a reflection.
-/

noncomputable section

open Filter Set Function TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open ProductEndpoint HearingTetrahedra.Rigidity HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

open ProductChart

variable {v : Fin 4 → Point} {L : ℝ} {A : MinimumAltitudeChart v}
  {G : ProductGeometry A.vertices}

/-- The parameters of the chart lie between the two tied ends. -/
private theorem params_bounds {r : ℝ} (hr : r ∈ params G) : r ∈ Icc (-1 : ℝ) 1 := by
  rcases hr with h | ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]
    norm_num
  · exact ⟨by linarith [h.1], h.2⟩
  · exact ⟨h.1, by linarith [h.2]⟩

/-- A positive parameter occurs only with the tie of the second planar face. -/
private theorem tie_of_pos {r : ℝ} (hr : r ∈ params G) (h : 0 < r) : sqK G = 2 * pairing G := by
  rcases hr with h0 | ⟨ht, -⟩ | ⟨-, h1⟩
  · exact absurd h0 h.ne'
  · exact ht
  · exact absurd h1.2 h.not_ge

/-- A negative parameter occurs only with the tie of the first planar face. -/
private theorem tie_of_neg {r : ℝ} (hr : r ∈ params G) (h : r < 0) : sqJ G = 2 * pairing G := by
  rcases hr with h0 | ⟨-, h1⟩ | ⟨ht, -⟩
  · exact absurd h0 h.ne
  · exact absurd h1.1 h.not_ge
  · exact ht

/-- The parameters of the chart form a compact set. -/
private theorem isCompact_params : IsCompact (params G) := by
  have h (p : Prop) (a b : ℝ) : IsCompact {s : ℝ | p ∧ s ∈ Icc a b} := by
    by_cases hp : p
    · simp only [hp, true_and]
      exact isCompact_Icc
    · simp only [hp, false_and]
      exact isCompact_empty
  exact isCompact_singleton.union ((h _ 0 1).union (h _ (-1) 0))

/-- The heights of a point of a member are the heights of the chart at the folded time. -/
private theorem bary_altitudePath (hv : AffineIndependent ℝ v) (r t : ℝ) (m : Fin 4) :
    bary v (A.perm m) (altitudePath A G r t) =
      bary A.vertices m (path G r (foldTime (A.scale * t))) := by
  rw [altitudePath_apply, ← chart_bary A hv, smul_smul, mul_inv_cancel₀ A.scale_pos.ne',
    one_smul, path_fold]

/-- A member is a closed ray. -/
private theorem altitudePath_mem_rays (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2) {r : ℝ}
    (hr : r ∈ params G) : altitudePath A G r ∈ rays v L := by
  have hc := A.scale_pos
  refine altitudeFamily_subset_rays hv hA ⟨0, r, hr, ContinuousMap.ext fun s => ?_⟩
  rw [shiftPath_apply, add_zero, scalePath_apply, altitudePath_apply, smul_smul,
    mul_inv_cancel₀ hc.ne', one_smul, mul_div_cancel₀ _ hc.ne']

/-- The members have period `L`. -/
private theorem altitudePath_periodic (hA : A.scale * L = 2) (r : ℝ) :
    Function.Periodic (altitudePath A G r) L := fun t => by
  rw [altitudePath_apply, altitudePath_apply, mul_add, hA, path_periodic]

/-- Members that agree up to a time shift have the same parameter, and the shift is a multiple of
the length. -/
private theorem altitudePath_inj (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2) {r r' θ : ℝ}
    (hr : r ∈ params G) (hr' : r' ∈ params G)
    (h : ∀ u, altitudePath A G r (u + θ) = altitudePath A G r' u) :
    r = r' ∧ ∃ k : ℤ, θ = k * L := by
  have hc := A.scale_pos
  have hfold0 : foldTime (A.scale * 0) = 0 := by
    rw [mul_zero]
    exact foldTime_eq ⟨le_rfl, zero_le_one⟩
  have h0 := h 0
  rw [zero_add] at h0
  have hb : bary A.vertices 0 (path G r (foldTime (A.scale * θ))) = 0 := by
    rw [← bary_altitudePath hv, h0, bary_altitudePath hv, hfold0]
    exact (zeros G hr' ⟨le_rfl, zero_le_one⟩).1.mpr rfl
  have hτ : foldTime (A.scale * θ) = 0 := (zeros G hr (foldTime_mem _)).1.mp hb
  obtain ⟨m, hm⟩ : ∃ m : ℤ, A.scale * θ = m * 2 := by
    obtain ⟨m, h1 | h1⟩ := exists_foldTime (A.scale * θ)
    · exact ⟨m, by rwa [hτ, add_zero] at h1⟩
    · exact ⟨m, by rwa [hτ, sub_zero] at h1⟩
  have hθ : θ = m * L := by
    refine mul_left_cancel₀ hc.ne' ?_
    rw [hm, ← hA]
    ring
  refine ⟨?_, m, hθ⟩
  have hper : altitudePath A G r θ = altitudePath A G r 0 := by
    have h1 := (altitudePath_periodic (G := G) hA r).int_mul m 0
    rwa [zero_add, ← hθ] at h1
  have hstart (q : ℝ) (hq : q ∈ params G) : altitudePath A G q 0 =
      A.scale⁻¹ • (A.vertices 0 + (altitudeBaseNormal A.vertices + q • drift G)) := by
    have hb := params_bounds hq
    rw [altitudePath_apply, path_apply, hfold0]
    congr 2
    unfold member flight
    split_ifs with hs
    · rw [min_eq_left (by linarith [hb.2] : (0 : ℝ) ≤ 1 - q),
        max_eq_left (by linarith [hb.2] : (0 : ℝ) - (1 - q) ≤ 0)]
      module
    · rw [min_eq_left (by linarith [hb.1] : (0 : ℝ) ≤ 1 - -q),
        max_eq_left (by linarith [hb.1] : (0 : ℝ) - (1 - -q) ≤ 0)]
      module
  rw [hper, hstart r hr, hstart r' hr'] at h0
  have h1 := add_left_cancel (add_left_cancel
    (smul_right_injective Point (inv_ne_zero hc.ne') h0))
  have hw : drift G ≠ 0 := fun hw => by
    have h2 := inner_drift_j G
    rw [hw, inner_zero_left] at h2
    have h3 := (coneForm G).X_pos
    linarith
  exact smul_left_injective ℝ hw h1

/-- Every closed ray close to a member between the tied ends is a time shift of a member with a
close parameter. -/
private theorem eventually_member (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    {r : ℝ} (hr : r ∈ params G) (h1 : r ∈ Ioo (-1 : ℝ) 1) {U : Set ℝ} (hU : IsOpen U)
    (hrU : r ∈ U) :
    ∀ᶠ y : Path in 𝓝 (altitudePath A G r), y ∈ rays v L →
      ∃ q ∈ params G, q ∈ U ∧ ∃ a : ℝ, timeShift (altitudePath A G q) a = y := by
  have hc := A.scale_pos
  set Y : ℝ → Path := altitudePath A G with hY
  have hYc : Continuous Y := (continuous_scalePath _).comp (continuous_path G)
  set K : Set Path := (fun p : ℝ × ℝ => timeShift (Y p.1) p.2) '' ((params G \ U) ×ˢ Icc 0 L)
    with hK
  have hKc : IsCompact K :=
    ((isCompact_params.diff hU).prod isCompact_Icc).image (continuous_altitudePhaseFamily hYc)
  have hrK : Y r ∉ K := by
    rintro ⟨⟨q, a⟩, ⟨hq, -⟩, h⟩
    have h2 := (altitudePath_inj hv hA hq.1 hr (θ := a) fun u =>
      congrArg (fun z : Path => z u) h).1
    exact hq.2 (h2.symm ▸ hrU)
  have hsc : scalePath A.scale (Y r) = path G r := by
    refine ContinuousMap.ext fun t => ?_
    rw [scalePath_apply, hY, altitudePath_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      mul_div_cancel₀ _ hc.ne']
  have h2 := (continuous_scalePath A.scale).tendsto (Y r)
  rw [hsc] at h2
  filter_upwards [h2.eventually (eventually_open G h1), hKc.isClosed.isOpen_compl.mem_nhds hrK]
    with y hy hyK hyr
  obtain ⟨d, q, hq, h⟩ := hy (chart_rayLaws A hv hL hA hyr)
  have hyq : timeShift (Y q) (-(d / A.scale)) = y := by
    refine ContinuousMap.ext fun s => ?_
    refine smul_right_injective Point hc.ne' ?_
    have h3 := congrArg (fun z : Path => z (A.scale * s - d)) h
    simp only [shiftPath_apply, scalePath_apply, sub_add_cancel,
      mul_div_cancel_left₀ _ hc.ne'] at h3
    change A.scale • altitudePath A G q (s + -(d / A.scale)) = A.scale • y s
    rw [h3, altitudePath_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    congr 1
    field_simp
    ring
  refine ⟨q, hq, ?_, _, hyq⟩
  by_contra hqU
  obtain ⟨a', ha', h3⟩ := timeShift_eq_compact_phase hL (altitudePath_periodic (G := G) hA q)
    (-(d / A.scale))
  exact hyK ⟨(q, a'), ⟨⟨hq, hqU⟩, ha'⟩, h3.trans hyq⟩

/-- **The motions over a period of a member between the tied ends compose to a reflection.** -/
private theorem altitudePath_det (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    {lo hi r : ℝ} (hsub : Icc lo hi ⊆ params G) (hr : r ∈ Ioo lo hi) (θ : ℝ) (n : ℕ)
    (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point)
    (hU : Unfolding v (timeShift (altitudePath A G r) θ) L n τ d M c) :
    LinearMap.det ((holonomy M n).linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) = -1 := by
  set Y : ℝ → Path := altitudePath A G with hY
  have hYc : Continuous Y := (continuous_scalePath _).comp (continuous_path G)
  have hbounds : -1 ≤ lo ∧ hi ≤ 1 := by
    have h := hr.1.trans hr.2
    exact ⟨(params_bounds (hsub (left_mem_Icc.mpr h.le))).1,
      (params_bounds (hsub (right_mem_Icc.mpr h.le))).2⟩
  have hin : Ioo lo hi ⊆ params G := Ioo_subset_Icc_self.trans hsub
  have hone : Ioo lo hi ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo hbounds.1 hbounds.2
  have hrays (q : ℝ) (hq : q ∈ Ioo lo hi) : Y q ∈ rays v L :=
    altitudePath_mem_rays hv hA (hin hq)
  have hinj (q q' a : ℝ) (hq : q ∈ Ioo lo hi) (hq' : q' ∈ Ioo lo hi)
      (h : timeShift (Y q) a = Y q') : q = q' :=
    (altitudePath_inj hv hA (hin hq) (hin hq') (θ := a) fun u =>
      congrArg (fun z : Path => z u) h).1
  -- the composite motion is not a translation
  have hnid : ¬ ∀ w, (holonomy M n).linearIsometryEquiv w = w := by
    intro hid
    obtain ⟨μ, hμ, h1, h2⟩ : ∃ μ > 0, lo ≤ r - μ ∧ r + μ ≤ hi :=
      ⟨min (r - lo) (hi - r), lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2),
        by linarith [min_le_left (r - lo) (hi - r)],
        by linarith [min_le_right (r - lo) (hi - r)]⟩
    set J : Set ℝ := Ioo (-1) 1 with hJ
    have hmap (s : ℝ) (hs : s ∈ J) : r + s * μ ∈ Ioo lo hi := by
      have e1 := mul_lt_mul_of_pos_right hs.1 hμ
      have e2 := mul_lt_mul_of_pos_right hs.2 hμ
      exact ⟨by linarith, by linarith⟩
    have hchart : BandChart (rays v L) J (Y r) (fun s => Y (r + s * μ)) :=
      { cont := (hYc.comp (by fun_prop : Continuous fun s : ℝ => r + s * μ)).continuousOn
        zero := by rw [zero_mul, add_zero]
        mem := fun s hs => hrays _ (hmap s hs)
        inj := fun s hs t ht h => by
          obtain ⟨a, ha⟩ := h
          have h3 := hinj _ _ a (hmap s hs) (hmap t ht) ha
          exact mul_right_cancel₀ hμ.ne' (add_left_cancel h3)
        fill := fun W hW s hs => by
          have hq := hmap s hs.2
          have hW' : IsOpen ((fun q : ℝ => (q - r) / μ) ⁻¹' (W ∩ J) ∩ Ioo lo hi) :=
            ((hW.inter isOpen_Ioo).preimage (by fun_prop)).inter isOpen_Ioo
          have hsW : r + s * μ ∈ (fun q : ℝ => (q - r) / μ) ⁻¹' (W ∩ J) ∩ Ioo lo hi := by
            refine ⟨?_, hq⟩
            change (r + s * μ - r) / μ ∈ W ∩ J
            rwa [add_sub_cancel_left, mul_div_cancel_right₀ _ hμ.ne']
          filter_upwards [eventually_member hv hL hA (hin hq) (hone hq) hW' hsW] with y hy hyr
          obtain ⟨q, -, hqW, a, ha⟩ := hy hyr
          refine ⟨(q - r) / μ, hqW.1, a, ?_⟩
          have e : r + (q - r) / μ * μ = q := by
            rw [div_mul_cancel₀ _ hμ.ne', add_sub_cancel]
          change timeShift (Y (r + (q - r) / μ * μ)) a = y
          rw [e]
          exact ha }
    refine false_of_identity_unfolding hv hU hid hchart (s := 0) (a := θ)
      (show (0 : ℝ) ∈ J from ⟨by norm_num, one_pos⟩) ?_
    rw [zero_mul, add_zero]
  have hshift (a : ℝ) : Continuous fun z : Path => timeShift z a :=
    ContinuousMap.continuous_precomp
      (⟨fun u => u + a, continuous_id.add_const a⟩ : C(ℝ, ℝ))
  -- every ray close to the member follows the image law
  have hopen : ∀ᶠ z : Path in 𝓝 (timeShift (Y r) θ), z ∈ rays v L → FollowsImageLaw v z := by
    have h1 := eventually_member hv hL hA (hin hr) (hone hr) (isOpen_Ioo (a := lo) (b := hi)) hr
    have h2 := (hshift (-θ)).tendsto (timeShift (Y r) θ)
    have e : timeShift (timeShift (Y r) θ) (-θ) = Y r := by
      refine ContinuousMap.ext fun u => ?_
      change Y r (u + -θ + θ) = Y r u
      rw [neg_add_cancel_right]
    rw [e] at h2
    filter_upwards [h2.eventually h1] with z hz hzr
    obtain ⟨q, hq, hqI, a, ha⟩ := hz (periodicRay_shiftPath hzr (-θ))
    have e2 : z = timeShift (timeShift (Y q) a) θ := by
      rw [ha]
      refine ContinuousMap.ext fun u => ?_
      change z u = z (u + θ + -θ)
      rw [add_neg_cancel_right]
    have hlaw : FollowsImageLaw v (Y q) :=
      followsImageLaw_altitudePath hv hA hq (hone hqI) fun h0 =>
        ⟨tie_of_neg (hin ⟨le_rfl.trans_lt (show lo < (lo + 0) / 2 by
            linarith [hqI.1]), by linarith [hqI.1, hqI.2]⟩ : (lo + 0) / 2 ∈ params G)
            (by linarith [hqI.1]),
          tie_of_pos (hin ⟨by linarith [hqI.1, hqI.2], by linarith [hqI.2]⟩ :
            (hi + 0) / 2 ∈ params G) (by linarith [hqI.2])⟩
    rw [e2]
    exact (hlaw.timeShift a).timeShift θ
  -- there is a fixed displacement normal to the direction
  have hfix : ¬ ∀ w, (holonomy M n).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 → w = 0 := by
    intro hfix
    have h1 := eventually_shift_of_no_normal hv hU hopen hfix
    have h2 : Tendsto (fun q => timeShift (Y q) θ) (𝓝 r) (𝓝 (timeShift (Y r) θ)) :=
      ((hshift θ).comp hYc).tendsto r
    have h3 : ∀ᶠ q in 𝓝[≠] r, q ∈ Ioo lo hi ∧ q ≠ r ∧
        ∃ a, timeShift (timeShift (Y q) θ) a = timeShift (Y r) θ := by
      filter_upwards [nhdsWithin_le_nhds (h2.eventually h1),
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr), self_mem_nhdsWithin] with q hq hqI hne
      exact ⟨hqI, hne, hq (periodicRay_shiftPath (hrays q hqI) θ)⟩
    obtain ⟨q, hqI, hne, a, ha⟩ := h3.exists
    refine hne (hinj q r a hqI hr (ContinuousMap.ext fun u => ?_))
    have h4 := congrArg (fun z : Path => z (u - θ)) ha
    change Y q (u - θ + a + θ) = Y r (u - θ + θ) at h4
    rw [sub_add_cancel] at h4
    rw [← h4]
    change Y q (u + a) = Y q (u - θ + a + θ)
    congr 1
    ring
  push Not at hfix
  obtain ⟨w, hAw, hwd, hw0⟩ := hfix
  have hd : d n = d 0 := by simpa using hU.dir_period 0
  have hAd : (holonomy M n).linearIsometryEquiv (d 0) = d 0 := by
    conv_lhs => rw [← hd]
    exact hU.holonomy_dir n
  refine (reflection_of_fixes_two _ (hU.norm 0) (e := ‖w‖⁻¹ • w) (norm_smul_inv_norm hw0) ?_ hAd
    ?_ hnid).1
  · rw [real_inner_smul_left, hwd, mul_zero]
  · rw [map_smul, hAw]

/-- Around a time the folded time is affine with slope one in absolute value. -/
private theorem exists_fold_window {x : ℝ} (h0 : 0 < foldTime x) (h1 : foldTime x < 1) :
    ∃ ε k δ : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < δ ∧
      ∀ u : ℝ, |u - x| ≤ δ → foldTime u = ε * u + k ∧ |foldTime u - foldTime x| ≤ |u - x| := by
  set τ := foldTime x with hτ
  have hδ : 0 < min τ (1 - τ) / 2 := half_pos (lt_min h0 (by linarith))
  have hδ0 : min τ (1 - τ) / 2 < τ := by linarith [min_le_left τ (1 - τ)]
  have hδ1 : min τ (1 - τ) / 2 < 1 - τ := by linarith [min_le_right τ (1 - τ)]
  have hper (m : ℤ) (w : ℝ) : foldTime (m * 2 + w) = foldTime w := by
    have h := foldTime_periodic.int_mul m w
    rwa [add_comm] at h
  obtain ⟨m, hm | hm⟩ := exists_foldTime x
  · refine ⟨1, -(m * 2), _, Or.inl rfl, hδ, fun u hu => ?_⟩
    rw [← hτ] at hm
    have hu' := abs_le.mp hu
    have h : foldTime u = u - m * 2 := by
      have e : u = m * 2 + (u - m * 2) := by ring
      conv_lhs => rw [e]
      rw [hper]
      exact foldTime_eq ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    refine ⟨by rw [h]; ring, le_of_eq ?_⟩
    rw [h]
    congr 1
    linarith
  · refine ⟨-1, m * 2, _, Or.inr rfl, hδ, fun u hu => ?_⟩
    rw [← hτ] at hm
    have hu' := abs_le.mp hu
    have h : foldTime u = m * 2 - u := by
      have e : u = m * 2 + -(m * 2 - u) := by ring
      conv_lhs => rw [e]
      rw [hper, foldTime_neg]
      exact foldTime_eq ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    refine ⟨by rw [h]; ring, le_of_eq ?_⟩
    rw [h, abs_sub_comm u x]
    congr 1
    linarith

/-- Right after every time a member is in the interior. -/
private theorem altitudePath_enters (hv : AffineIndependent ℝ v) {r : ℝ} (hr : r ∈ params G)
    (t : ℝ) : ∃ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k (altitudePath A G r (t + s)) := by
  have hc := A.scale_pos
  -- right after the time the folded time is affine
  obtain ⟨ε, k, δ, hε, hδ, hw⟩ : ∃ ε k δ : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < δ ∧
      ∀ u ∈ Ioo (A.scale * t) (A.scale * t + δ), foldTime u = ε * u + k ∧
        0 < foldTime u ∧ foldTime u < 1 := by
    set x := A.scale * t with hx
    have hper (m : ℤ) (w : ℝ) : foldTime (m * 2 + w) = foldTime w := by
      have h := foldTime_periodic.int_mul m w
      rwa [add_comm] at h
    have up (m : ℤ) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ < 1) (hm : x = m * 2 + τ) :
        ∀ u ∈ Ioo x (x + (1 - τ)), foldTime u = 1 * u + -(m * 2) ∧
          0 < foldTime u ∧ foldTime u < 1 := fun u hu => by
      have h : foldTime u = u - m * 2 := by
        have e : u = m * 2 + (u - m * 2) := by ring
        conv_lhs => rw [e]
        rw [hper]
        exact foldTime_eq ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [h]
      exact ⟨by ring, by linarith [hu.1], by linarith [hu.2]⟩
    have down (m : ℤ) (τ : ℝ) (h0 : 0 < τ) (h1 : τ ≤ 1) (hm : x = m * 2 - τ) :
        ∀ u ∈ Ioo x (x + τ), foldTime u = -1 * u + m * 2 ∧
          0 < foldTime u ∧ foldTime u < 1 := fun u hu => by
      have h : foldTime u = m * 2 - u := by
        have e : u = m * 2 + -(m * 2 - u) := by ring
        conv_lhs => rw [e]
        rw [hper, foldTime_neg]
        exact foldTime_eq ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [h]
      exact ⟨by ring, by linarith [hu.2], by linarith [hu.1]⟩
    have hτ := foldTime_mem x
    obtain ⟨m, hm | hm⟩ := exists_foldTime x
    · rcases hτ.2.lt_or_eq with h1 | h1
      · exact ⟨1, _, _, Or.inl rfl, by linarith, up m _ hτ.1 h1 hm⟩
      · refine ⟨-1, _, 1, Or.inr rfl, one_pos, down (m + 1) 1 one_pos le_rfl ?_⟩
        push_cast
        linarith
    · rcases hτ.1.lt_or_eq with h0 | h0
      · exact ⟨-1, _, _, Or.inr rfl, h0, down m _ h0 hτ.2 hm⟩
      · refine ⟨1, _, _, Or.inl rfl, by norm_num, up m 0 le_rfl one_pos ?_⟩
        linarith
  have hεne : ε ≠ 0 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hlim : Tendsto (fun s => A.scale * (t + s)) (𝓝[>] 0) (𝓝 (A.scale * t)) := by
    have h : Continuous fun s => A.scale * (t + s) := by fun_prop
    have h1 := h.tendsto 0
    rw [add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), A.scale * (t + s) ∈ Ioo (A.scale * t) (A.scale * t + δ) := by
    have h1 := hlim.eventually (gt_mem_nhds (show A.scale * t < A.scale * t + δ by linarith))
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
    have h2 : 0 < A.scale * s := mul_pos hc hs0
    exact ⟨by rw [mul_add]; linarith, hs⟩
  -- the folded time takes a value at most once
  have hne (a : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ε * (A.scale * (t + s)) + k ≠ a := by
    have h : Set.Subsingleton {s : ℝ | ε * (A.scale * (t + s)) + k = a} := by
      intro p hp q hq
      have h1 := mul_left_cancel₀ hεne (add_right_cancel (hp.trans hq.symm))
      exact add_left_cancel (mul_left_cancel₀ hc.ne' h1)
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∉ {s : ℝ | ε * (A.scale * (t + s)) + k = a} :=
      nhdsNE_le_cofinite 0 h.finite.compl_mem_cofinite
    exact h1.filter_mono (nhdsWithin_mono 0 fun s hs => ne_of_gt hs)
  refine Eventually.frequently ?_
  filter_upwards [hmem, hne (1 + min r 0), hne (1 - max r 0)] with s hs h1 h2
  intro m
  obtain ⟨m', rfl⟩ := A.perm.surjective m
  obtain ⟨hf, hf0, hf1⟩ := hw _ hs
  have hin := (reflects G hr (A.scale * (t + s))).1 m'
  rw [path_fold] at hin
  rw [bary_altitudePath hv]
  refine lt_of_le_of_ne hin fun h => ?_
  obtain ⟨z0, zi, zj, zk⟩ := zeros G hr (foldTime_mem (A.scale * (t + s)))
  rcases face_cases G m' with e | e | e | e <;> rw [e] at h
  · exact hf0.ne' (z0.mp h.symm)
  · exact hf1.ne (zi.mp h.symm)
  · exact h1 (hf ▸ zj.mp h.symm)
  · exact h2 (hf ▸ zk.mp h.symm)

/-- At interior points the time and the transverse arclength of the family are Cartesian
coordinates. -/
private theorem altitudePath_straight (hv : AffineIndependent ℝ v) {lo hi : ℝ}
    (hsub : Icc lo hi ⊆ params G) {r₀ t₀ : ℝ} (hr₀ : r₀ ∈ Icc lo hi)
    (hint : altitudePath A G r₀ t₀ ∈ tetrahedronInterior v) :
    ∃ (n d : Point) (T ρ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < T ∧ 0 < ρ ∧
      ∀ r ∈ Icc lo hi, |r - r₀| ≤ ρ → ∀ t ∈ Icc (t₀ - T) (t₀ + T),
        altitudePath A G r t = altitudePath A G r₀ t₀ + (t - t₀) • d +
          (‖drift G‖ / A.scale * (r - r₀)) • n := by
  have hc := A.scale_pos
  have hp₀ := hsub hr₀
  set x := A.scale * t₀ with hx
  set τ := foldTime x with hτ
  have hpos (m : Fin 4) : 0 < bary A.vertices m (path G r₀ τ) := by
    rw [hτ, hx, ← bary_altitudePath hv]
    exact (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mp hint _
  obtain ⟨z0, zi, zj, zk⟩ := zeros G hp₀ (foldTime_mem x)
  rw [← hτ] at z0 zi zj zk
  have hτ0 : 0 < τ := lt_of_le_of_ne (foldTime_mem x).1 fun h => (hpos 0).ne' (z0.mpr h.symm)
  have hτ1 : τ < 1 := lt_of_le_of_ne (foldTime_mem x).2 fun h => (hpos _).ne' (zi.mpr h)
  obtain ⟨ε, k, δ, hε, hδ, hwin⟩ := exists_fold_window (x := x) (hτ ▸ hτ0) (hτ ▸ hτ1)
  have hε1 : ‖ε‖ = 1 := by
    rcases hε with h | h <;> rw [h] <;> simp
  set w := drift G with hw
  set nb := altitudeBaseNormal A.vertices with hnb
  have hP : 0 < pairing G := (coneForm G).X_pos
  have hwj : ⟪w, altitudeNormals A.vertices G.j⟫ = pairing G := inner_drift_j G
  have hwk : ⟪w, altitudeNormals A.vertices G.k⟫ = -pairing G := inner_drift_k G
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h => by
    rw [h, inner_zero_left] at hwj
    linarith
  have hnn : ⟪nb, nb⟫ = 1 := inner_nn G
  have hnorm (a : Point) (ha : ⟪a, a⟫ = 1) : ‖a‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at ha
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).mp ha
  have hwn : ⟪w, nb⟫ = 0 := by
    rw [hw, hnb, G.base_decomposition, inner_add_right, inner_add_right, real_inner_smul_right,
      inner_drift_a, inner_drift_j, inner_drift_k]
    ring
  -- it is enough to know the member as an affine function of the parameter and the folded time
  have main (F u : Point) (ρ0 g : ℝ) (hF : ‖F‖ = 1) (hu : ‖u‖ = ‖w‖) (huF : ⟪u, F⟫ = 0)
      (hρ : 0 < ρ0) (hg : 0 < g)
      (hmem : ∀ r ∈ Icc lo hi, |r - r₀| ≤ ρ0 → ∀ σ ∈ Icc (0 : ℝ) 1, |σ - τ| ≤ g →
        member G r σ = member G r₀ τ + (r - r₀) • u - (σ - τ) • F) :
      ∃ (n d : Point) (T ρ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < T ∧ 0 < ρ ∧
        ∀ r ∈ Icc lo hi, |r - r₀| ≤ ρ → ∀ t ∈ Icc (t₀ - T) (t₀ + T),
          altitudePath A G r t = altitudePath A G r₀ t₀ + (t - t₀) • d +
            (‖w‖ / A.scale * (r - r₀)) • n := by
    refine ⟨‖w‖⁻¹ • u, -(ε • F), min δ g / A.scale, ρ0, ?_, ?_, ?_, div_pos (lt_min hδ hg) hc,
      hρ, fun r hr hrr t ht => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, hu, inv_mul_cancel₀ hw0.ne']
    · rw [norm_neg, norm_smul, hε1, hF, mul_one]
    · rw [inner_neg_right, real_inner_smul_left, real_inner_smul_right, huF, mul_zero, mul_zero,
        neg_zero]
    · have htx : |A.scale * t - x| ≤ min δ g := by
        have h1 : |t - t₀| ≤ min δ g / A.scale :=
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hx, ← mul_sub, abs_mul, abs_of_pos hc]
        calc A.scale * |t - t₀| ≤ A.scale * (min δ g / A.scale) :=
              mul_le_mul_of_nonneg_left h1 hc.le
          _ = min δ g := mul_div_cancel₀ _ hc.ne'
      obtain ⟨hf, hfl⟩ := hwin _ (htx.trans (min_le_left _ _))
      have hf0 : foldTime x = ε * x + k := (hwin x (by rw [sub_self, abs_zero]; exact hδ.le)).1
      have hdiff : foldTime (A.scale * t) - τ = ε * (A.scale * (t - t₀)) := by
        rw [hτ, hf, hf0, hx]
        ring
      have h1 := hmem r hr hrr _ (foldTime_mem (A.scale * t))
        (hfl.trans (htx.trans (min_le_right _ _)))
      have e1 : A.scale⁻¹ * (ε * (A.scale * (t - t₀))) = ε * (t - t₀) := by
        field_simp
      have e2 : ‖w‖ / A.scale * (r - r₀) * ‖w‖⁻¹ = A.scale⁻¹ * (r - r₀) := by
        have := hw0.ne'
        field_simp
      rw [altitudePath_apply, altitudePath_apply, path_apply, path_apply, ← hx, ← hτ, h1, hdiff,
        smul_neg, smul_smul, smul_smul, e2, mul_comm (t - t₀) ε, ← e1]
      module
  have hfirst (r σ : ℝ) (h : σ ≤ 1 - |r|) : member G r σ = nb + r • w - σ • nb := by
    unfold member flight
    split_ifs with hs
    · rw [abs_of_nonneg hs] at h
      rw [min_eq_left h, max_eq_left (by linarith : σ - (1 - r) ≤ 0), zero_smul, sub_zero]
    · rw [abs_of_neg (not_le.mp hs)] at h
      rw [min_eq_left h, max_eq_left (by linarith : σ - (1 - -r) ≤ 0), zero_smul, sub_zero,
        neg_smul_neg]
  have hτr : τ ≠ 1 - |r₀| := by
    rcases le_total 0 r₀ with h | h
    · rw [abs_of_nonneg h]
      intro e
      exact (hpos _).ne' (zk.mpr (by rw [max_eq_left h]; exact e))
    · rw [abs_of_nonpos h, sub_neg_eq_add]
      intro e
      exact (hpos _).ne' (zj.mpr (by rw [min_eq_left h]; exact e))
  rcases lt_or_gt_of_ne hτr with hlt | hgt
  · -- the first flight
    set g := (1 - |r₀| - τ) / 3 with hg
    have hg0 : 0 < g := by linarith
    refine main nb w g g (hnorm _ hnn) rfl hwn hg0 hg0 fun r _ hrr σ _ hσ => ?_
    have h1 := abs_sub_abs_le_abs_sub r r₀
    have h2 := abs_le.mp hσ
    rw [hfirst r σ (by linarith [h2.2]), hfirst r₀ τ (by linarith)]
    module
  · -- the second flight
    have hr0 : r₀ ≠ 0 := fun h => by
      rw [h, abs_zero] at hgt
      linarith
    set g := min ((τ - (1 - |r₀|)) / 3) (|r₀| / 2) with hg
    have hr0' : 0 < |r₀| := abs_pos.mpr hr0
    have hg0 : 0 < g := lt_min (by linarith) (by linarith)
    have hg1 : g ≤ (τ - (1 - |r₀|)) / 3 := min_le_left _ _
    have hg2 : g ≤ |r₀| / 2 := min_le_right _ _
    rcases lt_or_gt_of_ne hr0 with hneg | hpos'
    · set nj := altitudeNormals A.vertices G.j with hnj
      have htie : sqJ G = 2 * pairing G := tie_of_neg hp₀ hneg
      have hjj : ⟪nj, nj⟫ = sqJ G := inner_jj G
      have hbj : ⟪nb, nj⟫ = sqJ G - pairing G := inner_nj G
      have hF : ‖nb - nj‖ = 1 := hnorm _ (by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm nb nj, hnn, hjj,
          hbj, htie]
        ring)
      have hu : ‖w - nj‖ = ‖w‖ := by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
        rw [norm_sub_sq_real, hwj, ← real_inner_self_eq_norm_sq nj, hjj, htie]
        ring
      have huF : ⟪w - nj, nb - nj⟫ = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm nb nj, hwn, hwj,
          hjj, hbj]
        ring
      have hsecond (r σ : ℝ) (h : r < 0) (h' : 1 + r ≤ σ) :
          member G r σ = (nb - nj) + r • (w - nj) - σ • (nb - nj) := by
        unfold member flight
        rw [if_neg (not_le.mpr h), min_eq_right (by linarith : 1 - -r ≤ σ),
          max_eq_right (by linarith : (0 : ℝ) ≤ σ - (1 - -r))]
        module
      rw [abs_of_neg hneg] at hg1 hg2 hgt
      refine main (nb - nj) (w - nj) g g hF hu huF hg0 hg0 fun r _ hrr σ _ hσ => ?_
      have h1 := abs_le.mp hrr
      have h2 := abs_le.mp hσ
      rw [hsecond r σ (by linarith [h1.2]) (by linarith [h1.2, h2.1]),
        hsecond r₀ τ hneg (by linarith)]
      module
    · set nk := altitudeNormals A.vertices G.k with hnk
      have htie : sqK G = 2 * pairing G := tie_of_pos hp₀ hpos'
      have hkk : ⟪nk, nk⟫ = sqK G := inner_kk G
      have hbk : ⟪nb, nk⟫ = sqK G - pairing G := inner_nk G
      have hF : ‖nb - nk‖ = 1 := hnorm _ (by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm nb nk, hnn, hkk,
          hbk, htie]
        ring)
      have hu : ‖w + nk‖ = ‖w‖ := by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
        rw [norm_add_sq_real, hwk, ← real_inner_self_eq_norm_sq nk, hkk, htie]
        ring
      have huF : ⟪w + nk, nb - nk⟫ = 0 := by
        rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm nb nk, hwn, hwk,
          hkk, hbk]
        ring
      have hsecond (r σ : ℝ) (h : 0 ≤ r) (h' : 1 - r ≤ σ) :
          member G r σ = (nb - nk) + r • (w + nk) - σ • (nb - nk) := by
        unfold member flight
        rw [if_pos h, min_eq_right h',
          max_eq_right (by linarith : (0 : ℝ) ≤ σ - (1 - r))]
        module
      rw [abs_of_pos hpos'] at hg1 hg2 hgt
      refine main (nb - nk) (w + nk) g g hF hu huF hg0 hg0 fun r _ hrr σ _ hσ => ?_
      have h1 := abs_le.mp hrr
      have h2 := abs_le.mp hσ
      rw [hsecond r σ (by linarith [h1.1]) (by linarith [h1.1, h2.1]),
        hsecond r₀ τ hpos'.le (by linarith)]
      module

/-- **The altitude band is a directed band.** The parameter of the family is the transverse
arclength, counted from the member with parameter `lo`. -/
theorem directedBand_altitude (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    {lo hi : ℝ} (hlt : lo < hi) (hsub : Icc lo hi ⊆ params G) :
    DirectedBand (ι := Fin 1) v L (‖drift G‖ / A.scale * (hi - lo))
      (fun _ s => altitudePath A G (lo + s / (‖drift G‖ / A.scale))) := by
  have hc := A.scale_pos
  have hw : 0 < ‖drift G‖ := norm_pos_iff.mpr fun h => by
    have h1 := inner_drift_j G
    rw [h, inner_zero_left] at h1
    have h2 := (coneForm G).X_pos
    linarith
  set l := ‖drift G‖ / A.scale with hl
  have hl0 : 0 < l := div_pos hw hc
  have hbounds : -1 ≤ lo ∧ hi ≤ 1 :=
    ⟨(params_bounds (hsub (left_mem_Icc.mpr hlt.le))).1,
      (params_bounds (hsub (right_mem_Icc.mpr hlt.le))).2⟩
  have hmap (s : ℝ) (hs : s ∈ Icc 0 (l * (hi - lo))) : lo + s / l ∈ Icc lo hi := by
    have h1 : 0 ≤ s / l := div_nonneg hs.1 hl0.le
    have h2 : s / l ≤ hi - lo := (div_le_iff₀' hl0).mpr hs.2
    exact ⟨by linarith, by linarith⟩
  have hmapo (s : ℝ) (hs : s ∈ Ioo 0 (l * (hi - lo))) : lo + s / l ∈ Ioo lo hi := by
    have h1 : 0 < s / l := div_pos hs.1 hl0
    have h2 : s / l < hi - lo := (div_lt_iff₀' hl0).mpr hs.2
    exact ⟨by linarith, by linarith⟩
  have hcont : Continuous (altitudePath A G) := (continuous_scalePath _).comp (continuous_path G)
  refine
    { width_pos := mul_pos hl0 (sub_pos.mpr hlt)
      continuousOn := fun _ => (hcont.comp (by fun_prop :
        Continuous fun s : ℝ => lo + s / l)).continuousOn
      rays_mem := fun _ s hs => altitudePath_mem_rays hv hA (hsub (hmap s hs))
      member := fun _ s hs => ?_
      straight := fun _ s₀ hs₀ t₀ hint => ?_
      injective := fun i j s hs s' hs' θ h => ?_
      odd := fun _ s hs θ n τ d M c hU =>
        altitudePath_det hv hL hA hsub (hmapo s hs) θ n τ d M c hU }
  · have hq := hmapo s hs
    have hp := hsub (Ioo_subset_Icc_self hq)
    have h1 : lo + s / l ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo hbounds.1 hbounds.2 hq
    refine ⟨lipschitz_of_periodicRay (altitudePath_mem_rays hv hA hp),
      followsImageLaw_altitudePath hv hA hp h1 fun h0 => ?_,
      altitudePath_enters hv hp⟩
    rw [h0] at hq
    have hlo : lo < 0 := hq.1
    have hhi : 0 < hi := hq.2
    exact ⟨tie_of_neg (hsub ⟨le_rfl, hlt.le⟩) hlo, tie_of_pos (hsub ⟨hlt.le, le_rfl⟩) hhi⟩
  · obtain ⟨n, d, T, ρ, hn, hd, hnd, hT, hρ, h⟩ :=
      altitudePath_straight hv hsub (hmap s₀ hs₀) hint
    refine ⟨n, d, T, l * ρ, hn, hd, hnd, hT, mul_pos hl0 hρ, fun s hs hss t ht => ?_⟩
    have e : lo + s / l - (lo + s₀ / l) = (s - s₀) / l := by
      rw [sub_div]
      ring
    have h1 : |lo + s / l - (lo + s₀ / l)| ≤ ρ := by
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀' hl0]
      exact hss
    have h2 := h _ (hmap s hs) h1 t ht
    rwa [e, ← hl, mul_div_cancel₀ _ hl0.ne'] at h2
  · obtain ⟨h1, h2⟩ := altitudePath_inj hv hA (hsub (hmap s hs)) (hsub (hmap s' hs')) h
    refine ⟨Subsingleton.elim i j, ?_, h2⟩
    have h3 := add_left_cancel h1
    rwa [div_left_inj' hl0.ne'] at h3

/-- **The regularity of the members between the tied ends.** Every point of such a member lies on
no active edge, has a chart and a ball of images, and lies on at most two faces unless it is the
vertex of the altitude on the middle member. The member meets the interior in every time window.
The middle member is allowed only when both ties hold. -/
theorem altitudePath_regular (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2) {r : ℝ}
    (hr : r ∈ params G) (h1 : r ∈ Ioo (-1 : ℝ) 1)
    (h0 : r = 0 → sqJ G = 2 * pairing G ∧ sqK G = 2 * pairing G) :
    Transversal v (altitudePath A G r) ∧ ∀ t,
      ¬ ActiveContact v (altitudePath A G r t) ∧ HasChart v (altitudePath A G r t) ∧
      (∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (altitudePath A G r t) R J I e) ∧
      ((contactFaces v (altitudePath A G r t)).card ≤ 2 ∨
        r = 0 ∧ altitudePath A G r t = v (A.perm 0)) := by
  refine ⟨fun a b hab => ?_, fun t => ?_⟩
  · have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (b - a) := Ioo_mem_nhdsGT (sub_pos.mpr hab)
    obtain ⟨s, h3, h4⟩ := ((altitudePath_enters hv hr a).and_eventually h2).exists
    exact ⟨a + s, ⟨by linarith [h4.1], by linarith [h4.2]⟩, h3⟩
  have hball := exists_altitude_band_groupBall hv hr h1 h0 hA t
  have hx : A.scale • altitudePath A G r t = path G r (foldTime (A.scale * t)) := by
    rw [altitudePath_apply, smul_smul, mul_inv_cancel₀ A.scale_pos.ne', one_smul, path_fold]
  rcases contacts_of_member hv hr h1 (foldTime_mem _) hx with ⟨hr0, h⟩ | ⟨hcard, hact⟩
  swap
  · exact ⟨hact, hball.2, hball.1, Or.inl hcard⟩
  refine ⟨?_, hball.2, hball.1, Or.inr ⟨hr0, h⟩⟩
  -- at the vertex of the altitude every dihedral angle between the faces is an image angle
  obtain ⟨hj, hk⟩ := h0 hr0
  rw [h]
  rintro ⟨a, b, hact, ha, hb⟩
  have hmem (c : Fin 4) (hc : c ∈ faces v (v (A.perm 0))) :
      c = A.perm G.i.succ ∨ c = A.perm G.j.succ ∨ c = A.perm G.k.succ := by
    obtain ⟨m, rfl⟩ := A.perm.surjective c
    rcases face_cases G m with rfl | rfl | rfl | rfl
    · rw [mem_faces, bary_vertex v hv, if_pos rfl] at hc
      exact absurd hc one_ne_zero
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact hact.2 (imageAngle_altitude_vertex hv hj hk (hmem a ha) (hmem b hb) hact.1)

end HearingTetrahedra.Wave.RowEvaluation
