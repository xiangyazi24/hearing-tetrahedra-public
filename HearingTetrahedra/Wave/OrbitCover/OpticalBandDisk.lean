import HearingTetrahedra.Wave.OrbitCover.OpticalBandArc
import HearingTetrahedra.Wave.OrbitCover.OpticalBandReduction
import HearingTetrahedra.Wave.ImageEvaluation.ImageBandReach
import Mathlib.Analysis.Normed.Module.Connected

/-! # A disk of rays does not fit into a one parameter family

If the composite motion of an unfolded ray is a translation, then the ray has a disk of normal
displacements. Distinct displacements in the disk give rays which are time shifts of each other
only countably often, so the disk is not covered by the rays of a transverse chart. This is used
for the two sided optical charts of the band cover. -/

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- The times at which a path crosses the normal plane through `p` going straight along the unit
vector `e` are countable. -/
theorem countable_straight_crossings (y : ℝ → Point) (p : Point) {e : Point} (he : ‖e‖ = 1) :
    {a : ℝ | ⟪y a - p, e⟫ = 0 ∧ ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) δ, y (a + s) = y a + s • e}.Countable := by
  set A := {a : ℝ | ⟪y a - p, e⟫ = 0 ∧ ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) δ, y (a + s) = y a + s • e}
  have hex : ∀ a : A, ∃ q : ℚ, (a:ℝ) < q ∧
      ∀ b : ℝ, (a:ℝ) < b → b < q → ⟪y b - p, e⟫ ≠ 0 := by
    rintro ⟨a, ha0, δ, hδ, hs⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
    refine ⟨q, hq1, fun b hab hbq => ?_⟩
    have h1 := hs (b - a) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at h1
    rw [h1, add_sub_right_comm, inner_add_left, ha0, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact (sub_pos.mpr hab).ne'
  choose q hq hne using hex
  have hinj : Function.Injective q := by
    intro a b hab
    rcases lt_trichotomy (a:ℝ) b with h | h | h
    · exact absurd b.2.1 (hne a b h (hab ▸ hq b))
    · exact Subtype.ext h
    · exact absurd a.2.1 (hne b a h (hab ▸ hq a))
  have : Countable A := hinj.countable
  exact Set.countable_coe_iff.mp this

/-- A continuous function on the complex plane with countable fibres does not exist. -/
theorem not_countable_fibres {g : ℂ → ℝ} (hg : Continuous g)
    (h : ∀ x, {x' | g x' = g x}.Countable) : False := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have huniv : ¬ (univ : Set ℂ).Countable := fun hc => by
    have h1 := (hc.isConnected_compl_of_one_lt_rank hrank).nonempty
    rw [compl_univ] at h1
    exact h1.ne_empty rfl
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ g 0 := by
    by_contra! hcon
    exact huniv ((h 0).mono fun x _ => hcon x)
  have key (x₁ x₂ : ℂ) (hlt : g x₁ < g x₂) : False := by
    set β := (g x₁ + g x₂) / 2 with hβ
    have hc : {z | g z = β}.Countable := by
      by_cases he : ∃ z, g z = β
      · obtain ⟨z, hz⟩ := he
        exact hz ▸ h z
      · exact countable_empty.mono fun z hz => absurd ⟨z, hz⟩ he
    have hcon := (hc.isConnected_compl_of_one_lt_rank hrank).isPreconnected
    have h1 : x₁ ∈ {z | g z = β}ᶜ := fun h1 : g x₁ = β => by rw [hβ] at h1; linarith
    have h2 : x₂ ∈ {z | g z = β}ᶜ := fun h2 : g x₂ = β => by rw [hβ] at h2; linarith
    have h3 : β ∈ Icc (g x₁) (g x₂) := ⟨by rw [hβ]; linarith, by rw [hβ]; linarith⟩
    obtain ⟨z, hz, hzb⟩ := hcon.intermediate_value h1 h2 hg.continuousOn h3
    exact hz hzb
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · exact key x 0 hx'
  · exact key 0 x hx'

/-- Two unit vectors spanning a plane normal to the unit vector `d`, as a map of the complex
plane. -/
theorem exists_normal_plane {d : Point} (hd : ‖d‖ = 1) :
    ∃ P : ℂ →ₗᵢ[ℝ] Point, ∀ z, ⟪P z, d⟫ = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 3) ℝ Point, B 0 = d := by
    have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 => d) := by
      refine ⟨fun _ => hd, fun i j hij => ?_⟩
      exact absurd (Subsingleton.elim i j) hij
    obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨B, hB 0 rfl⟩
  have hBB (i j : Fin 3) : ⟪B i, B j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp B.orthonormal i j
  let P : ℂ →ₗ[ℝ] Point := Complex.reLm.smulRight (B 1) + Complex.imLm.smulRight (B 2)
  have hP (z : ℂ) : P z = z.re • B 1 + z.im • B 2 := rfl
  have hnorm (z : ℂ) : ‖P z‖ = ‖z‖ := by
    have h1 : ‖P z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply, hP]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hBB]
      simp
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  refine ⟨⟨P, hnorm⟩, fun z => ?_⟩
  change ⟪P z, d⟫ = 0
  rw [hP, ← hB]
  simp only [inner_add_left, real_inner_smul_left, hBB]
  simp

/-- A chart at `s` covers the rays near every time shift of its member. -/
theorem BandChart.eventually_shift {J : Set ℝ} {y₁ : Path} {cf : ℝ → Path}
    (hc : BandChart (rays v L) J y₁ cf) {s : ℝ} (hs : s ∈ J) (a : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hsU : s ∈ U) :
    ∀ᶠ z : Path in 𝓝 (timeShift (cf s) a), z ∈ rays v L →
      ∃ t ∈ U ∩ J, z ∈ range (timeShift (cf t)) := by
  have hcont : Continuous fun z : Path => timeShift z (-a) :=
    ContinuousMap.continuous_precomp
      (⟨fun u => u + -a, continuous_id.add_const (-a)⟩ : C(ℝ, ℝ))
  have h0 : timeShift (timeShift (cf s) a) (-a) = cf s := by
    ext1 u
    change cf s (u + -a + a) = cf s u
    rw [neg_add_cancel_right]
  have h1 := hcont.tendsto (timeShift (cf s) a)
  rw [h0] at h1
  filter_upwards [h1.eventually (hc.fill U hU s ⟨hsU, hs⟩)] with z hz hzr
  obtain ⟨t, ht, θ, hθ⟩ := hz (periodicRay_shiftPath hzr (-a))
  refine ⟨t, ht, θ + a, ?_⟩
  ext1 u
  change cf t (u + (θ + a)) = z u
  have h2 : cf t (u + a + θ) = z (u + a + -a) := congrArg (fun q : Path => q (u + a)) hθ
  rw [add_neg_cancel_right] at h2
  rw [← h2]
  congr 1
  ring

/-- **A disk of rays is not covered by a chart.** An unfolded ray whose composite motion is a
translation lies in no time shift of a member of a transverse chart. -/
theorem false_of_identity_unfolding (hv : AffineIndependent ℝ v) {y : Path} {n : ℕ}
    {τ : ℕ → ℝ} {d : ℕ → Point} {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}
    (h : Unfolding v y L n τ d M c)
    (hid : ∀ w, (holonomy M n).linearIsometryEquiv w = w) {J : Set ℝ} {y₁ : Path}
    {cf : ℝ → Path} (hc : BandChart (rays v L) J y₁ cf) {s a : ℝ} (hs : s ∈ J)
    (hy : timeShift (cf s) a = y) : False := by
  obtain ⟨ρ, hρ, Y, hY, hlip⟩ := h.exists_displaced hv y.continuous
  obtain ⟨P, hP⟩ := exists_normal_plane (h.norm 0)
  -- the parameter of the chart on the rays it covers
  set S : Set Path := {z | ∃ t ∈ J, z ∈ range (timeShift (cf t))} with hS
  have hex : ∀ z : Path, ∃ t : ℝ, z ∈ S → t ∈ J ∧ z ∈ range (timeShift (cf t)) := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨t, ht⟩ := hz
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using hex
  have huniq (z : Path) (hz : z ∈ S) (t : ℝ) (ht : t ∈ J) (hzt : z ∈ range (timeShift (cf t))) :
      f z = t := by
    obtain ⟨θ, hθ⟩ := hzt
    obtain ⟨θ', hθ'⟩ := (hf z hz).2
    refine hc.inj _ (hf z hz).1 t ht ⟨θ' - θ, ?_⟩
    ext1 u
    change cf (f z) (u + (θ' - θ)) = cf t u
    have h1 : cf (f z) (u - θ + θ') = z (u - θ) := congrArg (fun q : Path => q (u - θ)) hθ'
    have h2 : cf t (u - θ + θ) = z (u - θ) := congrArg (fun q : Path => q (u - θ)) hθ
    rw [sub_add_cancel] at h2
    rw [h2, ← h1]
    congr 1
    ring
  have hfc : ContinuousOn f (S ∩ rays v L) := by
    intro z hz
    obtain ⟨ht, θ, hθ⟩ := hf z hz.1
    refine tendsto_order.mpr ?_
    have key (U : Set ℝ) (hU : IsOpen U) (hfU : f z ∈ U) :
        ∀ᶠ z' in 𝓝[S ∩ rays v L] z, f z' ∈ U := by
      have h1 := hc.eventually_shift ht θ hU hfU
      rw [hθ] at h1
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z' h1' hz'
      obtain ⟨t, htU, hzt⟩ := h1' hz'.2
      rw [huniq z' hz'.1 t htU.2 hzt]
      exact htU.1
    exact ⟨fun b hb => key (Ioi b) isOpen_Ioi hb, fun b hb => key (Iio b) isOpen_Iio hb⟩
  have hSnhds : ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → z ∈ S := by
    have h1 := hc.eventually_shift hs a isOpen_univ (mem_univ s)
    rw [hy] at h1
    filter_upwards [h1] with z hz hzr
    obtain ⟨t, ht, hzt⟩ := hz hzr
    exact ⟨t, ht.2, hzt⟩
  -- the displaced rays of small displacements are covered
  have hnorm (x : ℂ) : ‖P x‖ = ‖x‖ := P.norm_map x
  have hcontY : Continuous fun x : Metric.ball (0:ℂ) ρ => Y (P x.1) := by
    have hlt (x : Metric.ball (0:ℂ) ρ) : ‖P x.1‖ < ρ := by
      rw [hnorm]
      exact mem_ball_zero_iff.mp x.2
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_prod_of_continuous_lipschitzWith
      (fun p : Metric.ball (0:ℂ) ρ × ℝ => Y (P p.1.1) p.2) 1
      (fun x => (Y (P x.1)).continuous) fun t => LipschitzWith.of_dist_le_mul fun p q => ?_
    refine (hlip _ _ (hlt p) (hid _) (hlt q) (hid _) t).trans_eq ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, P.dist_map]
  have h0ball : (0:ℂ) ∈ Metric.ball (0:ℂ) ρ := Metric.mem_ball_self hρ
  have hY0 : Y (P 0) = y := by
    ext1 t
    have h1 := (hY (P 0) (by rw [hnorm, norm_zero]; exact hρ) (hid _)).2.2.2.2 t
    rwa [map_zero, norm_zero, dist_le_zero, ← map_zero P] at h1
  obtain ⟨r, hr, hrρ, hcov⟩ : ∃ r > 0, r ≤ ρ ∧ ∀ x : ℂ, ‖x‖ < r → Y (P x) ∈ S := by
    have h1 := hcontY.tendsto ⟨0, h0ball⟩
    rw [hY0] at h1
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h1.eventually hSnhds)
    refine ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun x hx => ?_⟩
    have hxρ : x ∈ Metric.ball (0:ℂ) ρ := mem_ball_zero_iff.mpr (hx.trans_le (min_le_right _ _))
    refine hball (y := ⟨x, hxρ⟩) ?_ (hY (P x) ?_ (hid _)).1
    · rw [Subtype.dist_eq, dist_zero_right]
      exact hx.trans_le (min_le_left _ _)
    · rw [hnorm]
      exact hx.trans_le (min_le_right _ _)
  -- the parameter as a function on the plane
  set β : ℂ → ℂ := fun x => (Homeomorph.unitBall x).1 with hβ
  have hβc : Continuous β := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hβi : Function.Injective β := fun x x' hxx =>
    Homeomorph.unitBall.injective (Subtype.ext hxx)
  set w : ℂ → ℂ := fun x => r • β x with hw
  have hwn (x : ℂ) : ‖w x‖ < r := by
    have h1 : ‖β x‖ < 1 := mem_ball_zero_iff.mp (Homeomorph.unitBall x).2
    rw [hw]
    change ‖r • β x‖ < r
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr h1
  have hwρ (x : ℂ) : ‖P (w x)‖ < ρ := by
    rw [hnorm]
    exact (hwn x).trans_le hrρ
  have hYw (x : ℂ) := hY (P (w x)) (hwρ x) (hid _)
  have hmem (x : ℂ) : Y (P (w x)) ∈ S ∩ rays v L := ⟨hcov _ (hwn x), (hYw x).1⟩
  have hgc : Continuous fun x => f (Y (P (w x))) := by
    refine hfc.comp_continuous ?_ hmem
    have hwc : Continuous w := hβc.const_smul r
    exact hcontY.comp (hwc.subtype_mk fun x =>
      mem_ball_zero_iff.mpr ((hwn x).trans_le hrρ))
  refine not_countable_fibres hgc fun x => ?_
  -- equal parameters give time shifts, and there are countably many of these
  set A := {t : ℝ | ⟪Y (P (w x)) t - y 0, d 0⟫ = 0 ∧
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) δ, Y (P (w x)) (t + s) = Y (P (w x)) t + s • d 0} with hA
  have hAc : A.Countable := countable_straight_crossings _ _ (h.norm 0)
  have hinj : Function.Injective fun x' => y 0 + P (w x') := by
    intro x₁ x₂ h12
    have h1 := P.injective (add_left_cancel h12)
    exact hβi (smul_right_injective ℂ hr.ne' h1)
  refine ((hAc.image fun t => Y (P (w x)) t).preimage hinj).mono fun x' hx' => ?_
  have hx'' : f (Y (P (w x'))) = f (Y (P (w x))) := hx'
  obtain ⟨ht, θ, hθ⟩ := hf _ (hmem x).1
  obtain ⟨-, θ', hθ'⟩ := hf _ (hmem x').1
  rw [hx''] at hθ'
  have hshift (u : ℝ) : Y (P (w x')) u = Y (P (w x)) (u + (θ' - θ)) := by
    have h1 : cf (f (Y (P (w x)))) (u + θ') = Y (P (w x')) u :=
      congrArg (fun q : Path => q u) hθ'
    have h2 : cf (f (Y (P (w x)))) (u + (θ' - θ) + θ) = Y (P (w x)) (u + (θ' - θ)) :=
      congrArg (fun q : Path => q (u + (θ' - θ))) hθ
    rw [show u + (θ' - θ) + θ = u + θ' by ring] at h2
    rw [← h1, h2]
  have h0 : Y (P (w x)) (θ' - θ) = y 0 + P (w x') := by
    rw [← (hYw x').2.2.2.1, hshift, zero_add]
  refine ⟨θ' - θ, ⟨?_, ?_⟩, h0⟩
  · rw [h0, add_sub_cancel_left]
    exact hP _
  · obtain ⟨δ, hδ, hstr⟩ := (hYw x').2.2.1.start_straight hv
    refine ⟨δ, hδ, fun u hu => ?_⟩
    rw [h0, ← (hYw x').2.2.2.1, add_comm, ← hshift]
    exact hstr u hu

end HearingTetrahedra.Wave.OrbitCover
