import HearingTetrahedra.Wave.ImageEvaluation.ImageFamily
import HearingTetrahedra.Wave.ImageEvaluation.ActiveContacts
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawTurns
import HearingTetrahedra.Wave.OrbitCover.OpticalBandFill
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctMirror

/-!
# The rays near a ray that runs back on itself

Let `y` be a periodic ray that follows the image law, meets no active edge and at most two faces
at a time, and is a time shift of its reversed path. Either all nearby rays are time shifts of
`y`, or `y` belongs to a continuous family of parallel displaced rays that are all time shifts of
their reversed paths.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- The points on no active edge and on at most two faces have charts, and so do all points of
the tetrahedron that meet only faces of such a point. -/
theorem hasChart_of_subset (hv : AffineIndependent ℝ v) {x₀ x : Point}
    (hact : ¬ ActiveContact v x₀) (hcard : (contactFaces v x₀).card ≤ 2)
    (hsub : contactFaces v x ⊆ contactFaces v x₀) : HasChart v x := by
  have hmem (z : Point) (k : Face) : k ∈ contactFaces v z ↔ k ∈ faces v z := by
    rw [mem_faces]
    simp [contactFaces]
  refine hasChart_of_not_active hv ?_ fun j hj => ?_
  · rintro ⟨i, j, hij, hi, hj⟩
    exact hact ⟨i, j, hij, (hmem x₀ i).mp (hsub ((hmem x i).mpr hi)),
      (hmem x₀ j).mp (hsub ((hmem x j).mpr hj))⟩
  · exfalso
    have h1 : Finset.univ.erase j ⊆ contactFaces v x := fun k hk => by
      rw [hj]
      simp only [contactFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [bary_vertex v hv, if_neg (Finset.ne_of_mem_erase hk)]
    have h2 := (Finset.card_le_card h1).trans (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h2
    omega

/-- A closed ray with the image law consists of folded straight pieces whose chart points lie on
the ray. -/
theorem exists_unfolding_through (hv : AffineIndependent ℝ v) (hL : 0 < L) {y : Path}
    (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (hchart : ∀ t, HasChart v (y t))
    (hin : ∀ k, 0 < bary v k (y 0)) :
    ∃ (n : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
      Unfolding v y L n τ d M c ∧ ∀ j, ∃ s, c j = y s := by
  obtain ⟨q, τ, x, hτ, -, -, hoff, hU⟩ := exists_places_unfolding hv hL hy hlaw hchart hin
  have hm := fun j : Fin (q + 1) =>
    exists_motion_of_followsImageLaw hy hlaw (hτ j).le (hoff j)
  choose N hN hdist using hm
  obtain ⟨T, d, M, c, h, -, -, -, hc⟩ := hU N fun j => ⟨hN j, hdist j⟩
  refine ⟨q + 1, T, d, M, c, h, fun j => ?_⟩
  have h1 : c (j % (q + 1)) = c j := Function.Periodic.map_mod_nat h.center_period j
  obtain ⟨s, -, hs, -⟩ := hc ⟨j % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  exact ⟨s, h1.symm.trans hs⟩

/-- Two paths unfolded along the same data agree at positive times with the displaced flow. -/
theorem eq_flow_of_unfolding (hv : AffineIndependent ℝ v) {y z : ℝ → Point} {ρ : ℝ} {n : ℕ}
    {τ : ℕ → ℝ} {d : ℕ → Point} {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}
    (h : Unfolding v y L n τ d M c) (hr : FlowRoom v y τ c ρ) (hz : Unfolding v z L n τ d M c)
    (hzc : Continuous z) {w : Point} (hw : ‖w‖ < ρ) (h0 : z 0 = y 0 + w) {s : ℝ} (hs : 0 ≤ s) :
    z s = moved v y τ d M c w s := by
  obtain ⟨ρ', hr'⟩ := exists_flowRoom hz hzc
  obtain ⟨j, h1, h2⟩ := FlowRoom.exists_piece h hs
  have h3 : ‖(0 : Point)‖ < ρ' := by
    rw [norm_zero]
    exact hr'.radius
  rw [← FlowRoom.flow_zero hz hv hr' hs, FlowRoom.flow_on hz hv hr' h3 j ⟨h1, h2.le⟩,
    FlowRoom.flow_on h hv hr hw j ⟨h1, h2.le⟩, h0, add_zero]

/-- A ray that runs back on itself has a symmetry `y (θ - s) = y s` with `θ > 0`. -/
theorem exists_pos_symmetry {y : Path} (hL : 0 < L) (hper : Function.Periodic y L)
    (h : reversePath y ∈ range (timeShift y)) : ∃ θ > 0, ∀ s, y (θ - s) = y s := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt (-a / L)
  refine ⟨a + k * L, ?_, fun s => ?_⟩
  · have h1 := (div_lt_iff₀ hL).mp hk
    linarith
  · have h1 := congrArg (fun z : Path => z (-s)) ha
    change y (-s + a) = y (- -s) at h1
    rw [neg_neg] at h1
    rw [show a + k * L - s = -s + a + k * L by ring, ← h1]
    exact (hper.nat_mul k) _

/-- **The rays near a ray that runs back on itself.** -/
theorem selfReverse_dichotomy (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {y : Path} (hy : PeriodicRay v L y)
    (hlaw : FollowsImageLaw v y) (hact : ∀ t, ¬ ActiveContact v (y t))
    (hcard : ∀ t, (contactFaces v (y t)).card ≤ 2) (hin : ∀ k, 0 < bary v k (y 0))
    (hrev : reversePath y ∈ range (timeShift y)) :
    (∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → z ∈ range (timeShift y)) ∨
      ∃ (e p : Point) (r r' : ℝ) (Z : ℝ → Path), e ≠ 0 ∧ ‖p‖ = 1 ∧ ⟪p, e⟫ = 0 ∧ 0 < r ∧ 0 < r' ∧
        ContinuousOn Z (Ioo (-r) r) ∧ Z 0 = y ∧
        ∀ b ∈ Ioo (-r) r, Z b ∈ rays v L ∧ reversePath (Z b) ∈ range (timeShift (Z b)) ∧
          ∀ s ∈ Ico 0 r', Z b s = y 0 + b • e + s • p := by
  have hper := PeriodicRay.periodic hy
  have hchart (t : ℝ) : HasChart v (y t) :=
    hasChart_of_subset hv (hact t) (hcard t) subset_rfl
  obtain ⟨n, τ, d, M, c, h, hcent⟩ := exists_unfolding_through hv hL hy hlaw hchart hin
  have hsub : ∀ j x, (∀ k, 0 ≤ bary v k x) → contactFaces v x ⊆ contactFaces v (c j) →
      HasChart v x := fun j x _ hx => by
    obtain ⟨s, hs⟩ := hcent j
    rw [hs] at hx
    exact hasChart_of_subset hv (hact s) (hcard s) hx
  obtain ⟨ρ, hr⟩ := exists_flowRoom h y.continuous
  have h0ρ : ‖(0 : Point)‖ < ρ := by
    rw [norm_zero]
    exact hr.radius
  have hper' {z z' : Path} (h1 : Function.Periodic z L) (h2 : Function.Periodic z' L)
      (h3 : ∀ s ≥ 0, z s = z' s) : z = z' := by
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (-s / L)
    have h4 : 0 ≤ s + k * L := by linarith [(div_lt_iff₀ hL).mp hk]
    rw [← (h1.nat_mul k) s, ← (h2.nat_mul k) s, h3 _ h4]
  by_cases hfix : ∃ e : Point, e ≠ 0 ∧ ⟪d 0, e⟫ = 0 ∧ (holonomy M n).linearIsometryEquiv e = e
  · refine Or.inr ?_
    obtain ⟨e, he, hde, hNe⟩ := hfix
    obtain ⟨θ, hθ, hsymm⟩ := exists_pos_symmetry hL hper hrev
    have htr : Transversal v y := transversal_of_exists_interior hv hL hy hchart hlaw hin
    obtain ⟨x, hx, hdx, hNx, r₁, hr1, hr1ρ, hback⟩ :=
      FlowRoom.exists_mirror_fixed h hv hr hsub hθ hsymm hcard htr he hde hNe
    obtain ⟨ρ₂, hρ2, Y, hY, hYlip⟩ := h.exists_displaced hv y.continuous
    obtain ⟨r', hr', hstart⟩ := FlowRoom.flow_start h hv hr
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set r := min r₁ ρ₂ / ‖x‖ with hrdef
    have hr0 : 0 < r := div_pos (lt_min hr1 hρ2) hxn
    have hb {b : ℝ} (hb : b ∈ Ioo (-r) r) : ‖b • x‖ < r₁ ∧ ‖b • x‖ < ρ₂ := by
      have h1 : |b| < r := abs_lt.mpr hb
      have h2 : ‖b • x‖ < min r₁ ρ₂ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (lt_div_iff₀ hxn).mp h1
      exact ⟨h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
    have hNb (b : ℝ) : (holonomy M n).linearIsometryEquiv (b • x) = b • x := by
      rw [map_smul, hNx]
    have hflow {b : ℝ} (h1 : b ∈ Ioo (-r) r) {s : ℝ} (hs : 0 ≤ s) :
        Y (b • x) s = moved v y τ d M c (b • x) s := by
      obtain ⟨-, -, h2, h3, -⟩ := hY (b • x) (hb h1).2 (hNb b)
      exact eq_flow_of_unfolding hv h hr h2 (Y (b • x)).continuous
        ((hb h1).1.trans_le hr1ρ) h3 hs
    refine ⟨x, d 0, r, r', fun b => Y (b • x), hx, h.norm 0, hdx, hr0, hr', ?_, ?_,
      fun b h1 => ⟨(hY (b • x) (hb h1).2 (hNb b)).1, ?_, fun s hs => ?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine continuous_prod_of_continuous_lipschitzWith
        (fun a : Ioo (-r) r × ℝ => Y (a.1.1 • x) a.2) ‖x‖₊
        (fun a => (Y (a.1 • x)).continuous) fun s => LipschitzWith.of_dist_le_mul fun a b => ?_
      refine (hYlip _ _ (hb a.2).2 (hNb _) (hb b.2).2 (hNb _) s).trans_eq ?_
      rw [coe_nnnorm, Subtype.dist_eq, Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul,
        Real.norm_eq_abs, mul_comm]
    · have h1 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr0⟩
      refine hper' (PeriodicRay.periodic (hY _ (hb h1).2 (hNb 0)).1) hper fun s hs => ?_
      rw [hflow h1 hs, zero_smul, FlowRoom.flow_zero h hv hr hs]
    · have hZper := PeriodicRay.periodic (hY (b • x) (hb h1).2 (hNb b)).1
      have hsym : ∀ s, Y (b • x) (θ + L - s) = Y (b • x) s := fun s => by
        have hrefl : Function.Periodic (fun s => Y (b • x) (θ + L - s)) L := fun s => by
          change Y (b • x) (θ + L - (s + L)) = Y (b • x) (θ + L - s)
          rw [show θ + L - (s + L) = θ + L - s - L by ring, hZper.sub_eq]
        have hboth : Function.Periodic
            (fun s => (Y (b • x) (θ + L - s), Y (b • x) s)) L := fun s =>
          Prod.ext (hrefl s) (hZper s)
        obtain ⟨s'', hs'', he''⟩ := hboth.exists_mem_Ico₀ hL s
        have h5 := Prod.mk.inj he''
        rw [h5.1, h5.2, hflow h1 hs''.1, hflow h1 (by linarith [hs''.2]),
          hback b (hb h1).1 s'' ⟨hs''.1, by linarith [hs''.2]⟩]
      refine ⟨θ + L, ContinuousMap.ext fun u => ?_⟩
      change Y (b • x) (u + (θ + L)) = Y (b • x) (-u)
      rw [← hsym (-u)]
      congr 1
      ring
    · change Y (b • x) s = _
      rw [hflow h1 hs.1, hstart _ ((hb h1).1.trans_le hr1ρ) s hs]
  · refine Or.inl ?_
    push Not at hfix
    have hdn : d 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)
    obtain ⟨u, hu0, hu⟩ := exists_normal_of_card_le_two {d 0} (by simp)
    have hdu : ⟪d 0, u⟫ = 0 := hu _ (Finset.mem_singleton_self _)
    have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    set e : Point := ‖u‖⁻¹ • u with he
    have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun]
    have hde : ⟪d 0, e⟫ = 0 := by rw [he, real_inner_smul_right, hdu, mul_zero]
    obtain ⟨r, hr0, hnear⟩ := nearbyRaysUnfold hv h hen (by rw [real_inner_comm]; exact hde)
      (fun w hw hwd => ⟨0, by
        rw [zero_smul]
        by_contra hw0
        exact hfix w hw0 (by rw [real_inner_comm]; exact hwd) hw⟩)
      (eventually_followsImageLaw_of_no_vertex hv hs hL hle hlaw hcard)
    filter_upwards [hnear y h 0 (by rwa [abs_zero]) (by rw [zero_smul, add_zero]) 1 one_pos]
      with z hz hzr
    obtain ⟨θ, b, -, hzU, hz0⟩ := hz hzr
    have hNd : (holonomy M n).linearIsometryEquiv (b • e) = b • e := by
      have h1 := hzU.holonomy_return
      rw [hz0, motion_add, h.holonomy_return] at h1
      linear_combination (norm := module) h1
    have hb0 : b • e = 0 := by
      by_contra hne
      exact hfix _ hne (by rw [real_inner_smul_right, hde, mul_zero]) hNd
    have h2 : timeShift z θ = y := by
      refine hper' (fun s => ?_) hper fun s hs => ?_
      · change z (s + L + θ) = z (s + θ)
        rw [add_right_comm]
        exact PeriodicRay.periodic hzr _
      · rw [eq_flow_of_unfolding hv h hr hzU (timeShift z θ).continuous h0ρ
          (by rw [hz0, hb0]) hs, FlowRoom.flow_zero h hv hr hs]
    refine ⟨-θ, ?_⟩
    rw [← h2]
    refine ContinuousMap.ext fun s => ?_
    change z (s + -θ + θ) = z s
    rw [neg_add_cancel_right]

/-- A family of parallel displaced rays is not contained in one orbit. -/
theorem exists_not_mem_orbit {y : Path} (hL : 0 < L) (hy : PeriodicRay v L y)
    (hin : ∀ k, 0 < bary v k (y 0)) {e p : Point} {r r' : ℝ} {Z : ℝ → Path} (he : e ≠ 0)
    (hpe : ⟪p, e⟫ = 0) (hr : 0 < r) (hr' : 0 < r')
    (hZ : ∀ b ∈ Ioo (-r) r, ∀ s ∈ Ico 0 r', Z b s = y 0 + b • e + s • p) :
    ∃ b ∈ Ioo (-r) r, Z b ∉ range (timeShift y) := by
  by_contra! hall
  have hper := PeriodicRay.periodic hy
  have hbm (m : ℕ) : r / (m + 2) ∈ Ioo (-r) r := by
    have h1 : (0 : ℝ) < m + 2 := by positivity
    have h2 : (1 : ℝ) < m + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact ⟨by linarith [div_pos hr h1], div_lt_self hr h2⟩
  have hs (m : ℕ) : ∃ s ∈ Icc 0 L, ∀ u, y (u + s) = Z (r / (m + 2)) u := by
    obtain ⟨a, ha⟩ := hall _ (hbm m)
    have h1 := toIcoMod_mem_Ico hL 0 a
    rw [zero_add] at h1
    refine ⟨toIcoMod hL 0 a, Ico_subset_Icc_self h1, fun u => ?_⟩
    rw [← ha]
    change _ = y (u + a)
    conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hL 0 a, ← add_assoc]
    exact ((hper.zsmul _) _).symm
  choose s hsI hs using hs
  obtain ⟨s₀, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hsI
  have hbl : Tendsto (fun m : ℕ => r / ((φ m : ℝ) + 2)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hval (m : ℕ) : y (s m) = y 0 + (r / (m + 2)) • e := by
    have h1 := hs m 0
    rwa [zero_add, hZ _ (hbm m) 0 ⟨le_rfl, hr'⟩, zero_smul, add_zero] at h1
  have hy0 : y s₀ = y 0 := by
    have h1 : Tendsto (fun m => y (s (φ m))) atTop (𝓝 (y s₀)) := (y.continuous.tendsto s₀).comp hlim
    have h2 : Tendsto (fun m => y (s (φ m))) atTop (𝓝 (y 0 + (0 : ℝ) • e)) := by
      simp only [hval]
      exact tendsto_const_nhds.add (hbl.smul_const e)
    rw [zero_smul, add_zero] at h2
    exact tendsto_nhds_unique h1 h2
  obtain ⟨ρ, q, hρ, hq, hstr⟩ := exists_straight hy (t := s₀) (by rwa [hy0])
  have hev : ∀ᶠ m in atTop, |s (φ m) - s₀| < ρ / 2 := by
    have h1 := Metric.tendsto_nhds.mp hlim (ρ / 2) (by positivity)
    simpa only [Function.comp_apply, Real.dist_eq] using h1
  obtain ⟨m, hm⟩ := hev.exists
  set b := r / ((φ m : ℝ) + 2) with hb
  have hb0 : b ≠ 0 := by positivity
  have key {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < r') (hu2 : u < ρ / 2) :
      y 0 + b • e + u • p = y 0 + (s (φ m) - s₀ + u) • q := by
    have h1 := hs (φ m) u
    rw [hZ _ (hbm _) u ⟨hu0, hu1⟩] at h1
    rw [← h1, show u + s (φ m) = s₀ + (s (φ m) - s₀ + u) by ring, hstr, hy0]
    have h2 := abs_lt.mp hm
    exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨u, hu0, hu1, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u < r' ∧ u < ρ / 2 := by
    have h1 : 0 < min r' (ρ / 2) := lt_min hr' (by positivity)
    exact ⟨min r' (ρ / 2) / 2, by positivity, by linarith [min_le_left r' (ρ / 2)],
      by linarith [min_le_right r' (ρ / 2)]⟩
  have k0 := key le_rfl hr' (by positivity)
  have k1 := key hu0.le hu1 hu2
  rw [zero_smul, add_zero, add_zero] at k0
  have hpq : p = q := by
    have h1 : u • p = u • q := by
      rw [k0, add_smul, ← add_assoc] at k1
      exact add_left_cancel k1
    exact smul_right_injective Point hu0.ne' h1
  have h1 : b • e = (s (φ m) - s₀) • p := by
    rw [hpq]
    exact add_left_cancel k0
  have h2 : b * ⟪e, e⟫ = 0 := by
    rw [← real_inner_smul_left, h1, real_inner_smul_left, hpe, mul_zero]
  exact (mul_ne_zero hb0 (inner_self_ne_zero.mpr he)) h2

end HearingTetrahedra.Wave.OrbitCover
