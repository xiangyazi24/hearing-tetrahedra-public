import HearingTetrahedra.CompressedRays

/-!
# Paths with affine turns are compressed rays

Let a `1`-Lipschitz path lie in the closed tetrahedron and suppose that near every time `t₀` the
functions `‖y t - y t₀‖² - t²` and `⟪e, y t⟫`, for `e` tangent to the faces through `y t₀`, are
affine in `t`. Then the path is the spatial projection of a normalized compressed ray. No
derivative of the path is assumed: the Lipschitz bound forces `‖y t - y t₀‖ = |t - t₀|`, so that
a tangential velocity of length one gives a straight segment and a shorter one a reflection,
which leaves the faces through `y t₀` at once.
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.ForbiddenTrace

/-- Near every time `t₀`, the squared distance to `y t₀` minus `t²`, and every coordinate of
the path along a direction tangent to all faces through `y t₀`, are affine in time. -/
def LocallyAffineTurns (v : CompressedRays.Tet) (y : ℝ → Point) : Prop :=
  ∀ t₀ : ℝ, ∃ δ > 0,
    (∃ α β : ℝ, ∀ t, |t - t₀| < δ → ‖y t - y t₀‖ ^ 2 - t ^ 2 = α + β * t) ∧
    ∀ e ∈ CompressedRays.tangent v (y t₀), ∃ α β : ℝ, ∀ t, |t - t₀| < δ → ⟪e, y t⟫ = α + β * t

variable {v : CompressedRays.Tet} {y : ℝ → Point}

/-- The local form of a path at `t₀` with tangential velocity `w`: it leaves `y t₀` at unit
speed and its tangential part moves uniformly. -/
def LeavesWith (v : CompressedRays.Tet) (y : ℝ → Point) (t₀ : ℝ) (w : Point) : Prop :=
  w ∈ CompressedRays.tangent v (y t₀) ∧ ∀ᶠ t in 𝓝 t₀, ‖y t - y t₀‖ = |t - t₀| ∧
    ∀ e ∈ CompressedRays.tangent v (y t₀), ⟪e, y t - y t₀⟫ = (t - t₀) * ⟪e, w⟫

/-- The affine turns and the Lipschitz bound give the local form. -/
theorem exists_leavesWith (hL : LipschitzWith 1 y) (h : LocallyAffineTurns v y) (t₀ : ℝ) :
    ∃ w, LeavesWith v y t₀ w := by
  obtain ⟨δ, hδ, ⟨α, β, hrad⟩, htan⟩ := h t₀
  have h0 : |t₀ - t₀| < δ := by simpa using hδ
  have hb (t : ℝ) : ‖y t - y t₀‖ ^ 2 ≤ (t - t₀) ^ 2 := by
    have h1 := hL.dist_le_mul t t₀
    rw [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq] at h1
    rw [← sq_abs (t - t₀)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq (t : ℝ) (ht : |t - t₀| < δ) :
      ‖y t - y t₀‖ ^ 2 = (t - t₀) ^ 2 + (β + 2 * t₀) * (t - t₀) := by
    have h1 := hrad t ht
    have h2 := hrad t₀ h0
    rw [sub_self, norm_zero] at h2
    linear_combination h1 - h2
  have hplus : |(t₀ + δ / 2) - t₀| < δ := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hminus : |(t₀ - δ / 2) - t₀| < δ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hc : β + 2 * t₀ = 0 := by
    have h1 := hb (t₀ + δ / 2)
    have h2 := hb (t₀ - δ / 2)
    rw [hsq _ hplus, add_sub_cancel_left] at h1
    rw [hsq _ hminus, sub_sub_cancel_left] at h2
    nlinarith
  let K := CompressedRays.tangent v (y t₀)
  let w : Point := K.starProjection ((δ / 2)⁻¹ • (y (t₀ + δ / 2) - y t₀))
  refine ⟨w, K.starProjection_apply_mem _, ?_⟩
  have hnear : ∀ᶠ t in 𝓝 t₀, |t - t₀| < δ := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  filter_upwards [hnear] with t ht
  refine ⟨?_, fun e he => ?_⟩
  · have h1 := hsq t ht
    rw [hc, zero_mul, add_zero, ← sq_abs (t - t₀)] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).mp h1
  obtain ⟨a, b, hab⟩ := htan e he
  have h1 (s : ℝ) (hs : |s - t₀| < δ) : ⟪e, y s - y t₀⟫ = b * (s - t₀) := by
    rw [inner_sub_right, hab s hs, hab t₀ h0]
    ring
  have h2 : ⟪e, w⟫ = b := by
    have h3 : ⟪e, w⟫ = ⟪e, (δ / 2)⁻¹ • (y (t₀ + δ / 2) - y t₀)⟫ := by
      rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr he]
    rw [h3, real_inner_smul_right, h1 _ hplus, add_sub_cancel_left]
    field_simp
  rw [h1 t ht, h2, mul_comm]

/-- A small nonzero step staying in an eventual set. -/
private theorem exists_step {p : ℝ → Prop} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝 t₀, p t) :
    ∃ r > 0, ∀ t, |t - t₀| < r → p t := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r, hr, fun t ht => hb (by rwa [Real.dist_eq])⟩

/-- The tangential velocity has length at most one. -/
theorem LeavesWith.norm_le {t₀ : ℝ} {w : Point} (h : LeavesWith v y t₀ w) : ‖w‖ ≤ 1 := by
  obtain ⟨r, hr, hb⟩ := exists_step h.2
  have hs : |(t₀ + r / 2) - t₀| < r := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨h1, h2⟩ := hb _ hs
  have h3 := h2 w h.1
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h3
  rw [add_sub_cancel_left, abs_of_pos (half_pos hr)] at h1
  have h4 := real_inner_le_norm w (y (t₀ + r / 2) - y t₀)
  rw [h3, h1] at h4
  have h5 : ‖w‖ * ‖w‖ ≤ ‖w‖ * 1 := by
    have := le_of_mul_le_mul_left (show r / 2 * ‖w‖ ^ 2 ≤ r / 2 * ‖w‖ by linarith) (half_pos hr)
    nlinarith
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]
    exact zero_le_one
  exact le_of_mul_le_mul_left h5 h0

/-- A slower tangential velocity has a unit normal of the faces beside it. -/
theorem LeavesWith.exists_normal {t₀ : ℝ} {w : Point} (h : LeavesWith v y t₀ w)
    (hw : ‖w‖ < 1) : ∃ n : Point, ‖n‖ = 1 ∧ ∀ e ∈ CompressedRays.tangent v (y t₀), ⟪e, n⟫ = 0 := by
  let K := CompressedRays.tangent v (y t₀)
  have hK : Kᗮ ≠ ⊥ := by
    intro hbot
    have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
    obtain ⟨r, hr, hb⟩ := exists_step h.2
    have hs : |(t₀ + r / 2) - t₀| < r := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨h1, h2⟩ := hb _ hs
    have h3 := h2 (y (t₀ + r / 2) - y t₀) (show _ ∈ K by rw [htop]; trivial)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h3
    rw [add_sub_cancel_left, abs_of_pos (half_pos hr)] at h1
    have h4 := real_inner_le_norm (y (t₀ + r / 2) - y t₀) w
    have h5 : (r / 2) ^ 2 ≤ r / 2 * (r / 2 * ‖w‖) := by
      rw [h1] at h3 h4
      rw [h3]
      exact mul_le_mul_of_nonneg_left h4 (half_pos hr).le
    have h6 : (r / 2) ^ 2 * 1 ≤ (r / 2) ^ 2 * ‖w‖ := by
      rw [mul_one]
      exact h5.trans_eq (by ring)
    exact absurd (le_of_mul_le_mul_left h6 (pow_pos (half_pos hr) 2)) (not_le.mpr hw)
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).mp hK
  refine ⟨‖m‖⁻¹ • m, norm_smul_inv_norm hm0, fun e he => ?_⟩
  rw [real_inner_smul_right, (Submodule.mem_orthogonal K m).mp hm e he, mul_zero]

/-- A unit covector with tangential part `w` beside a unit normal. -/
private theorem unit_lift {t₀ : ℝ} {w n : Point} (h : LeavesWith v y t₀ w) (hw : ‖w‖ ≤ 1)
    (hn : ‖n‖ = 1) (hperp : ∀ e ∈ CompressedRays.tangent v (y t₀), ⟪e, n⟫ = 0) (σ : ℝ)
    (hσ : σ ^ 2 = 1) :
    ‖w + (σ * Real.sqrt (1 - ‖w‖ ^ 2)) • n‖ = 1 ∧
      ∀ e ∈ CompressedRays.tangent v (y t₀), ⟪e, w + (σ * Real.sqrt (1 - ‖w‖ ^ 2)) • n⟫ = ⟪e, w⟫ := by
  have h1 : (0 : ℝ) ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw)
  refine ⟨?_, fun e he => ?_⟩
  · have h2 : ‖w + (σ * Real.sqrt (1 - ‖w‖ ^ 2)) • n‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_right, hperp w h.1, mul_zero, mul_zero, add_zero,
        norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, hσ, one_mul,
        Real.sq_sqrt h1]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [h2, one_pow])
  · rw [inner_add_right, real_inner_smul_right, hperp e he, mul_zero, add_zero]

/-- Some unit covector has the tangential velocity as its tangential part. -/
theorem LeavesWith.exists_unit {t₀ : ℝ} {w : Point} (h : LeavesWith v y t₀ w) :
    ∃ ξ : Point, ‖ξ‖ = 1 ∧ ∀ e ∈ CompressedRays.tangent v (y t₀), ⟪e, ξ⟫ = ⟪e, w⟫ := by
  rcases h.norm_le.eq_or_lt with hw | hw
  · exact ⟨w, hw, fun _ _ => rfl⟩
  obtain ⟨n, hn, hperp⟩ := h.exists_normal hw
  obtain ⟨h1, h2⟩ := unit_lift h hw.le hn hperp 1 (one_pow 2)
  exact ⟨_, h1, h2⟩

/-- Two unit vectors with inner product one coincide. -/
private theorem eq_of_inner_one {a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ⟪a, b⟫ = 1) : a = b :=
  (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) ha hb).mp h

/-- Near a point the path meets no other faces. -/
private theorem eventually_tangent_le (hc : Continuous y) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, CompressedRays.tangent v (y t₀) ≤ CompressedRays.tangent v (y t) := by
  have h : ∀ᶠ t in 𝓝 t₀, ∀ i : Face, bary v i (y t) = 0 → bary v i (y t₀) = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : bary v i (y t₀) = 0
    · exact .of_forall fun _ _ => hi
    have h1 : Continuous fun t => bary v i (y t) := by
      unfold bary
      fun_prop
    filter_upwards [h1.continuousAt.eventually_ne hi] with t ht h0
    exact absurd h0 ht
  filter_upwards [h] with t ht e he i hi
  exact he i (mem_faces.mpr (ht i (mem_faces.mp hi)))

/-- Near `t₀` the tangential velocities have the same components along the directions
tangent to the faces through `y t₀`. -/
private theorem eventually_velocity (hc : Continuous y) {t₀ : ℝ} {w : Point}
    (h : LeavesWith v y t₀ w) {W : ℝ → Point} (hW : ∀ t, LeavesWith v y t (W t)) :
    ∀ᶠ t in 𝓝 t₀, ∀ e ∈ CompressedRays.tangent v (y t₀), ⟪e, W t⟫ = ⟪e, w⟫ := by
  obtain ⟨r, hr, hb⟩ := exists_step (h.2.and (eventually_tangent_le (v := v) hc t₀))
  filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht e he
  have htr : |t - t₀| < r := by rwa [Metric.mem_ball, Real.dist_eq] at ht
  have h1 : ∀ᶠ s in 𝓝 t, |s - t₀| < r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  obtain ⟨q, hq, hq'⟩ := exists_step (h1.and (hW t).2)
  have hs : |(t + q / 2) - t| < q := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hq)]
    exact half_lt_self hq
  obtain ⟨h2, -, h3⟩ := hq' _ hs
  have h4 := h3 e ((hb t htr).2 he)
  have h5 := (hb _ h2).1.2 e he
  have h6 := (hb t htr).1.2 e he
  have h7 : y (t + q / 2) - y t = (y (t + q / 2) - y t₀) - (y t - y t₀) :=
    (sub_sub_sub_cancel_right _ _ _).symm
  rw [h7, inner_sub_right, h5, h6, add_sub_cancel_left] at h4
  exact mul_left_cancel₀ (half_pos hq).ne' (h4.symm.trans (by ring))

/-- A `1`-Lipschitz periodic path in the closed tetrahedron with locally affine turns is the
spatial projection of a normalized compressed ray with the same period. -/
theorem exists_ray_of_locallyAffineTurns {T : ℝ} (hL : LipschitzWith 1 y)
    (hin : ∀ t, Inside v (y t)) (hper : Function.Periodic y T) (h : LocallyAffineTurns v y) :
    ∃ Γ : ℝ → CompressedRays.Phase v, CompressedRays.Normalized v Γ ∧ CompressedRays.Covariant Γ T ∧
      ∀ u, CompressedRays.space (Γ u) = y u := by
  choose W hW using exists_leavesWith (v := v) hL h
  choose ξ hξ hξW using fun t => (hW t).exists_unit
  have hc := hL.continuous
  let lift (u : ℝ) : CompressedRays.Shell v := ⟨((y u, u), (ξ u, -1)), hin u, by norm_num, by
    change ‖ξ u‖ ^ 2 = (-1 : ℝ) ^ 2
    rw [hξ]
    ring⟩
  let Γ (u : ℝ) : CompressedRays.Phase v := CompressedRays.piChar (lift u)
  have hnear (u₀ : ℝ) : ∀ᶠ u in 𝓝 u₀, ∀ e ∈ CompressedRays.tangent v (y u₀), ⟪e, ξ u⟫ = ⟪e, W u₀⟫ := by
    filter_upwards [eventually_velocity hc (hW u₀) hW, eventually_tangent_le (v := v) hc u₀]
      with u h1 h2 e he
    rw [hξW u e (h2 he), h1 e he]
  have hcont : Continuous Γ := by
    refine continuous_iff_continuousAt.mpr fun u₀ V hV => ?_
    obtain ⟨V', hV'V, hV'o, hV'⟩ := mem_nhds_iff.mp hV
    by_contra hbad
    have hne : (𝓝 u₀ ⊓ 𝓟 {u | Γ u ∉ V'}).NeBot := by
      refine neBot_iff.mpr fun hbot => hbad ?_
      have h1 : ∀ᶠ u in 𝓝 u₀, Γ u ∈ V' := by
        have h2 := inf_principal_eq_bot.mp hbot
        filter_upwards [h2] with u hu
        exact not_not.mp hu
      exact mem_map.mpr (h1.mono fun u hu => hV'V hu)
    let U := Ultrafilter.of (𝓝 u₀ ⊓ 𝓟 {u | Γ u ∉ V'})
    have hU : (U : Filter ℝ) ≤ 𝓝 u₀ := (Ultrafilter.of_le _).trans inf_le_left
    have hUV : ∀ᶠ u in (U : Filter ℝ), Γ u ∉ V' :=
      (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
    obtain ⟨η, hη, hlim⟩ := (isCompact_sphere (0 : Point) 1).ultrafilter_le_nhds (U.map ξ)
      (le_principal_iff.mpr (mem_map.mpr (univ_mem' fun u => by
        rw [mem_preimage, mem_sphere_zero_iff_norm]
        exact hξ u)))
    have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
    have hlim' : Tendsto ξ U (𝓝 η) := hlim
    let z : CompressedRays.Shell v := ⟨((y u₀, u₀), (η, -1)), hin u₀, by norm_num, by
      change ‖η‖ ^ 2 = (-1 : ℝ) ^ 2
      rw [hη1]
      ring⟩
    have hz : CompressedRays.piChar z = Γ u₀ := by
      refine Quotient.sound ⟨rfl, rfl, rfl, fun e he => ?_⟩
      have h1 : Tendsto (fun u => ⟪e, ξ u⟫) U (𝓝 ⟪e, η⟫) :=
        tendsto_const_nhds.inner hlim'
      have h2 : Tendsto (fun u => ⟪e, ξ u⟫) U (𝓝 ⟪e, W u₀⟫) :=
        tendsto_const_nhds.congr' (((hnear u₀).filter_mono hU).mono fun u hu => (hu e he).symm)
      exact (tendsto_nhds_unique h1 h2).trans (hξW u₀ e he).symm
    have hl : Tendsto lift U (𝓝 z) := by
      refine tendsto_subtype_rng.mpr ?_
      exact ((hc.continuousAt.mono_left hU).prodMk_nhds (tendsto_id.mono_left hU)).prodMk_nhds
        (hlim'.prodMk_nhds tendsto_const_nhds)
    have hW' : ∀ᶠ u in (U : Filter ℝ), Γ u ∈ V' :=
      hl.eventually ((hV'o.preimage (CompressedRays.continuous_piChar v)).mem_nhds (by
        change CompressedRays.piChar z ∈ V'
        rw [hz]
        exact hV'))
    obtain ⟨u, h1, h2⟩ := (hW'.and hUV).exists
    exact h2 h1
  -- the lifts of a point of the ray
  have hfiber (u₀ : ℝ) (z : CompressedRays.Shell v) (hz : CompressedRays.piChar z = Γ u₀) :
      z.val.1.1 = y u₀ ∧ z.val.1.2 = u₀ ∧ z.val.2.2 = -1 ∧ ‖z.val.2.1‖ = 1 ∧
        ∀ e ∈ CompressedRays.tangent v (y u₀), ⟪e, z.val.2.1⟫ = ⟪e, W u₀⟫ := by
    have h1 : CompressedRays.Same v z.val (lift u₀).val := Quotient.exact hz
    obtain ⟨hx, ht, hτ, he⟩ := h1
    have hτ' : z.val.2.2 = -1 := hτ
    refine ⟨hx, ht, hτ', ?_, fun e hee => ?_⟩
    · have h2 := z.property.2.2
      rw [hτ'] at h2
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [h2]; ring)
    · exact (he e (by rw [hx]; exact hee)).trans (hξW u₀ e hee)
  have hunit (u₀ : ℝ) (hw : ‖W u₀‖ = 1) (η : Point) (hη : ‖η‖ = 1)
      (he : ∀ e ∈ CompressedRays.tangent v (y u₀), ⟪e, η⟫ = ⟪e, W u₀⟫) : η = W u₀ := by
    refine (eq_of_inner_one hw hη ?_).symm
    rw [he _ (hW u₀).1, real_inner_self_eq_norm_sq, hw, one_pow]
  have heq (z z' : CompressedRays.Shell v) (h1 : z.val.1.1 = z'.val.1.1) (h2 : z.val.1.2 = z'.val.1.2)
      (h3 : z.val.2.1 = z'.val.2.1) (h4 : z.val.2.2 = z'.val.2.2) : z = z' :=
    Subtype.ext (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))
  -- a glancing point has a tangential velocity of length one, and the ray is straight
  have hglance (s : ℝ) (hg : CompressedRays.Glancing (Γ (-2 * s))) (z : CompressedRays.Shell v)
      (hz : z ∈ CompressedRays.fiber (Γ (-2 * s))) :
      ∀ᶠ u in 𝓝 s, (lift (-2 * u)).val = CompressedRays.straight z.val (u - s) := by
    set u₀ := -2 * s with hu₀
    have hw : ‖W u₀‖ = 1 := by
      refine (hW u₀).norm_le.eq_or_lt.resolve_right fun hlt => ?_
      obtain ⟨n, hn, hperp⟩ := (hW u₀).exists_normal hlt
      have hpos : 0 < Real.sqrt (1 - ‖W u₀‖ ^ 2) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero))
      have hmk (σ : ℝ) (hσ : σ ^ 2 = 1) : ∃ z' : CompressedRays.Shell v,
          z' ∈ CompressedRays.fiber (Γ u₀) ∧ z'.val.2.1 = W u₀ + (σ * Real.sqrt (1 - ‖W u₀‖ ^ 2)) • n := by
        obtain ⟨h1, h2⟩ := unit_lift (hW u₀) hlt.le hn hperp σ hσ
        refine ⟨⟨((y u₀, u₀), (W u₀ + (σ * Real.sqrt (1 - ‖W u₀‖ ^ 2)) • n, -1)), hin u₀,
          by norm_num, by
            change ‖_‖ ^ 2 = (-1 : ℝ) ^ 2
            rw [h1]
            ring⟩, ?_, rfl⟩
        refine Quotient.sound ⟨rfl, rfl, rfl, fun e he => ?_⟩
        exact (h2 e he).trans (hξW u₀ e he).symm
      obtain ⟨z₁, hz₁, e₁⟩ := hmk 1 (one_pow 2)
      obtain ⟨z₂, hz₂, e₂⟩ := hmk (-1) (by ring)
      have h12 : z₁ = z₂ := hg.unique hz₁ hz₂
      rw [h12, e₂] at e₁
      have h3 := add_left_cancel e₁
      have h4 := congrArg (fun p : Point => ⟪n, p⟫) h3
      simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h4
      linarith
    obtain ⟨hzx, hzt, hzτ, hzξ, hze⟩ := hfiber u₀ z hz
    have hzW : z.val.2.1 = W u₀ := hunit u₀ hw _ hzξ hze
    have hev : ∀ᶠ t in 𝓝 u₀, (lift t).val = ((y u₀ + (t - u₀) • W u₀, t), (W u₀, -1)) := by
      filter_upwards [(hW u₀).2, hnear u₀] with t ht hn'
      have h1 : y t = y u₀ + (t - u₀) • W u₀ := by
        have h2 : ‖(y t - y u₀) - (t - u₀) • W u₀‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ht.2 _ (hW u₀).1,
            real_inner_self_eq_norm_sq, hw, ht.1, norm_smul, hw, Real.norm_eq_abs, mul_one,
            sq_abs]
          ring
        have h3 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
        rw [sub_eq_zero] at h3
        rw [← h3, add_sub_cancel]
      have h4 : ξ t = W u₀ := by
        refine (eq_of_inner_one hw (hξ t) ?_).symm
        rw [hn' _ (hW u₀).1, real_inner_self_eq_norm_sq, hw, one_pow]
      change ((y t, t), (ξ t, (-1 : ℝ))) = _
      rw [h1, h4]
    have hcomp : Tendsto (fun u : ℝ => -2 * u) (𝓝 s) (𝓝 u₀) :=
      (continuous_const.mul continuous_id).tendsto s
    filter_upwards [hcomp.eventually hev] with u hu
    have h5 : -2 * u - u₀ = (u - s) * -2 := by
      rw [hu₀]
      ring
    rw [hu, CompressedRays.straight, CompressedRays.hp, hzW, hzτ]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change y u₀ + (-2 * u - u₀) • W u₀ = z.val.1.1 + (u - s) • ((-2 : ℝ) • W u₀)
      rw [hzx, smul_smul, h5]
    · change -2 * u = z.val.1.2 + (u - s) * (2 * (-1 : ℝ))
      rw [hzt, hu₀]
      ring
    · change W u₀ = z.val.2.1 + (u - s) • (0 : Point)
      rw [smul_zero, add_zero, hzW]
    · change (-1 : ℝ) = z.val.2.2 + (u - s) * 0
      rw [mul_zero, add_zero, hzτ]
  have hγ : Continuous fun s => Γ (-2 * s) := hcont.comp (continuous_const.mul continuous_id)
  refine ⟨Γ, ⟨fun u => ⟨rfl, rfl⟩, ordConnected_univ, hγ.continuousOn, ?_, ?_, ?_⟩,
    fun u => ?_, fun _ => rfl⟩
  · intro s _ hg z hz F
    rw [hasDerivWithinAt_univ]
    have h1 : DifferentiableAt ℝ F.fn z.val := by
      refine (F.smooth z.val z.property.1 fun h0 => ?_).differentiableAt (by simp)
      exact z.property.2.1 (congrArg Prod.snd h0)
    have h2 : HasDerivAt (fun u => CompressedRays.straight z.val (u - s)) (CompressedRays.hp z.val) s := by
      have h3 := (((hasDerivAt_id s).sub_const s).smul_const (CompressedRays.hp z.val)).const_add z.val
      simpa [CompressedRays.straight] using h3
    have h4 : CompressedRays.straight z.val (s - s) = z.val := by simp [CompressedRays.straight]
    have h5 := HasFDerivAt.comp_hasDerivAt s (h4.symm ▸ h1.hasFDerivAt) h2
    rw [h4] at h5
    refine h5.congr_of_eventuallyEq ((hglance s hg z hz).mono fun u hu => ?_)
    change F.fn (lift (-2 * u)).val = F.fn (CompressedRays.straight z.val (u - s))
    rw [hu]
  · intro s _ hh
    rw [nhdsWithin_univ]
    set u₀ := -2 * s with hu₀
    have hw : ‖W u₀‖ < 1 := by
      refine (hW u₀).norm_le.lt_of_ne fun hw => ?_
      obtain ⟨z, hz, z', hz', hne⟩ := hh
      obtain ⟨hx, ht, hτ, hξ1, he⟩ := hfiber u₀ z hz
      obtain ⟨hx', ht', hτ', hξ1', he'⟩ := hfiber u₀ z' hz'
      exact hne (heq z z' (hx.trans hx'.symm) (ht.trans ht'.symm)
        ((hunit u₀ hw _ hξ1 he).trans (hunit u₀ hw _ hξ1' he').symm) (hτ.trans hτ'.symm))
    have hev : ∀ᶠ t in 𝓝 u₀, t = u₀ ∨ faces v (y t) ≠ faces v (y u₀) := by
      filter_upwards [(hW u₀).2] with t ht
      refine or_iff_not_imp_left.mpr fun hne hf => ?_
      have h1 : y t - y u₀ ∈ CompressedRays.tangent v (y u₀) := by
        intro i hi
        have h2 : bary v i (y t) = 0 := mem_faces.mp (hf ▸ hi)
        have h3 := bary_sub v i (y t) (y u₀)
        rw [h2, mem_faces.mp hi, sub_zero] at h3
        exact h3.symm
      have h4 := ht.2 _ h1
      rw [real_inner_self_eq_norm_sq] at h4
      have h5 : ‖y t - y u₀‖ ^ 2 ≤ |t - u₀| * (‖y t - y u₀‖ * ‖W u₀‖) := by
        rw [h4]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      rw [ht.1] at h5
      have h6 : 0 < |t - u₀| ^ 2 := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) 2
      have h7 : |t - u₀| ^ 2 * 1 ≤ |t - u₀| ^ 2 * ‖W u₀‖ := by
        rw [mul_one]
        exact h5.trans_eq (by ring)
      exact absurd (le_of_mul_le_mul_left h7 h6) (not_le.mpr hw)
    have hcomp : Tendsto (fun u : ℝ => -2 * u) (𝓝 s) (𝓝 u₀) :=
      (continuous_const.mul continuous_id).tendsto s
    filter_upwards [hcomp.eventually hev] with u hu
    rcases hu with hu | hu
    · left
      rw [hu₀] at hu
      linarith
    · exact Or.inr hu
  · intro s _ hg _ z hz
    rw [nhdsWithin_univ]
    exact (hglance s hg z hz).mono fun u hu => ⟨lift (-2 * u), hu, rfl⟩
  · refine Quotient.sound ⟨hper u, rfl, rfl, fun e he => ?_⟩
    change ⟪e, ξ (u + T)⟫ = ⟪e, ξ u⟫
    have he' : e ∈ CompressedRays.tangent v (y u) := by
      have h0 : y (u + T) = y u := hper u
      rw [← h0]
      exact he
    rw [hξW (u + T) e he, hξW u e he']
    have h1 := (hW (u + T)).2
    have h2 : Tendsto (fun t : ℝ => t + T) (𝓝 u) (𝓝 (u + T)) :=
      (continuous_id.add continuous_const).tendsto u
    obtain ⟨r, hr, hb⟩ := exists_step ((h2.eventually h1).and (hW u).2)
    have hs : |(u + r / 2) - u| < r := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨h3, h4⟩ := hb _ hs
    have h5 := h3.2 e he
    have h6 := h4.2 e he'
    rw [hper (u + r / 2), hper u, add_sub_add_right_eq_sub, add_sub_cancel_left] at h5
    rw [add_sub_cancel_left] at h6
    exact mul_left_cancel₀ (half_pos hr).ne' (h5.symm.trans h6)

end HearingTetrahedra.Wave.ForbiddenTrace
