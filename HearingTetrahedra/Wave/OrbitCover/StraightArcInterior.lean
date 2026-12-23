import HearingTetrahedra.Wave.OrbitCover.AltitudeCoverStatements
import HearingTetrahedra.Wave.OrbitCover.StraightArcBand
import HearingTetrahedra.Wave.OrbitCover.StraightBandLocal

/-!
# The straight chart at an interior member

At a member of an arc of rays which is unfolded and whose neighbours follow the image law, the
neighbouring members are time shifts of the rays displaced along the fixed transverse vector.
The time shift and the displacement are read off from the position at one time, and around every
time off the piece boundaries the displaced rays are parallel translates of each other.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {y : ℝ → Point} {L : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- The starts of the pieces of a path with the same data are displaced by the transported
displacement of the first start. -/
theorem unfolding_starts (h : Unfolding v y L n τ d M c) {z : ℝ → Point}
    (hz : Unfolding v z L n τ d M c) {w : Point} (h0 : z 0 = y 0 + w) (j : ℕ) :
    z (τ j) = y (τ j) + Unfolding.shiftAt M w j := by
  induction j with
  | zero =>
    rw [h.zero, h0]
    rfl
  | succ j ih =>
    apply (M j).injective
    rw [hz.join j, motion_add, Unfolding.shiftAt_turn, h.join j, ih]
    abel

/-- **The germ of the displaced rays.** Off the piece boundaries, at an interior point, the rays
with the same data and nearby displacements along `e` are parallel translates. -/
theorem exists_germ_translate (hv : AffineIndependent ℝ v) (h : Unfolding v y L n τ d M c)
    {e : Point} (he : ‖e‖ = 1) (horth : ⟪e, d 0⟫ = 0) {z₀ : ℝ → Point}
    (hz₀ : Unfolding v z₀ L n τ d M c) {b₀ : ℝ} (start₀ : z₀ 0 = y 0 + b₀ • e) {t₀ : ℝ}
    (off : ∀ (k : ℤ) (j : ℕ), t₀ ≠ τ j + k * L) (inside : z₀ t₀ ∈ tetrahedronInterior v) :
    ∃ (N D : Point) (ε δ : ℝ), ‖N‖ = 1 ∧ ‖D‖ = 1 ∧ ⟪N, D⟫ = 0 ∧ 0 < ε ∧ 0 < δ ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), z₀ t = z₀ t₀ + (t - t₀) • D) ∧
      ∀ (z : ℝ → Point) (b : ℝ), Unfolding v z L n τ d M c → z 0 = y 0 + b • e → |b - b₀| ≤ δ →
        ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), z t = z₀ t + (b - b₀) • N ∧ z t ∈ tetrahedronInterior v := by
  have hL := h.pos
  set r := toIcoMod hL 0 t₀ with hr
  set k := toIcoDiv hL 0 t₀ with hk
  have split : t₀ = r + k * L := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hL 0 t₀).symm
  have range := toIcoMod_mem_Ico hL 0 t₀
  rw [zero_add, ← hr] at range
  have hτn : τ n = L := by
    have h1 := h.time_period 0
    rwa [zero_add, h.zero, zero_add] at h1
  set j := Nat.findGreatest (fun j => τ j ≤ r) n with hj
  have low : τ j ≤ r := Nat.findGreatest_spec (P := fun j => τ j ≤ r) (Nat.zero_le n)
    (by rw [h.zero]; exact range.1)
  have jn : j < n := by
    refine (hj ▸ Nat.findGreatest_le n : j ≤ n).lt_of_ne fun eq => ?_
    rw [eq, hτn] at low
    exact absurd range.2 (not_lt.mpr low)
  have up : r < τ (j + 1) := by
    by_contra! hcon
    exact Nat.findGreatest_is_greatest (P := fun j => τ j ≤ r) (Nat.lt_succ_self j) jn hcon
  have low' : τ j < r := low.lt_of_ne fun eq => off k j (by rw [eq]; exact split)
  have periodic {z : ℝ → Point} (hz : Unfolding v z L n τ d M c) (s : ℝ) :
      z (s + k * L) = z s := hz.periodic.int_mul k s
  set a := z₀ (τ j) + (r - τ j) • d j with ha
  have piece₀ := (hz₀.piece j r ⟨low, up.le⟩).1
  rw [← ha] at piece₀
  have at_r : z₀ t₀ = z₀ r := by
    conv_lhs => rw [split]
    exact periodic hz₀ r
  obtain ⟨I, U, f, chart⟩ := h.chart j
  obtain ⟨⟨N, hN, hNa⟩, -⟩ := fold_spec hv chart a
  have Na : N a = z₀ t₀ := by rw [at_r, piece₀, hNa]
  have op : IsOpen (N ⁻¹' (tetrahedronInterior v : Set Point)) :=
    (tetrahedronInterior v).isOpen.preimage N.continuous
  have mem : a ∈ N ⁻¹' (tetrahedronInterior v : Set Point) := by
    change N a ∈ tetrahedronInterior v
    rw [Na]
    exact inside
  obtain ⟨η, hη, ball⟩ := Metric.isOpen_iff.mp op a mem
  set ε := min (min (r - τ j) (τ (j + 1) - r)) (η / 3) with hε
  have ε0 : 0 < ε :=
    lt_min (lt_min (sub_pos.mpr low') (sub_pos.mpr up)) (by positivity)
  set D := N.linearIsometryEquiv (d j) with hD
  set E := N.linearIsometryEquiv (Unfolding.shiftAt M e j) with hE
  have key (z : ℝ → Point) (b : ℝ) (hz : Unfolding v z L n τ d M c) (h0 : z 0 = y 0 + b • e)
      (hb : |b - b₀| ≤ η / 3) (t : ℝ) (ht : t ∈ Icc (t₀ - ε) (t₀ + ε)) :
      z t = z₀ t₀ + (t - t₀) • D + (b - b₀) • E ∧ z t ∈ tetrahedronInterior v := by
    set s := t - k * L with hs
    have ts : t = s + k * L := by rw [hs]; ring
    have sr : s - r = t - t₀ := by rw [hs, split]; ring
    have small : |s - r| ≤ ε := by
      rw [sr, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have small' := abs_le.mp small
    have sI : s ∈ Icc (τ j) (τ (j + 1)) := by
      have m1 : ε ≤ r - τ j := (min_le_left _ _).trans (min_le_left _ _)
      have m2 : ε ≤ τ (j + 1) - r := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [small'.1], by linarith [small'.2]⟩
    have arg : z (τ j) + (s - τ j) • d j
        = a + ((b - b₀) • Unfolding.shiftAt M e j + (s - r) • d j) := by
      have lin (β : ℝ) : Unfolding.shiftAt M (β • e) j = β • Unfolding.shiftAt M e j :=
        map_smul _ _ _
      rw [ha, unfolding_starts h hz h0, unfolding_starts h hz₀ start₀, lin, lin]
      module
    have close : a + ((b - b₀) • Unfolding.shiftAt M e j + (s - r) • d j)
        ∈ Metric.ball a η := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Unfolding.norm_shiftAt, he, h.norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have : ε ≤ η / 3 := min_le_right _ _
      linarith
    have int := ball close
    change N _ ∈ tetrahedronInterior v at int
    have pos := (mem_tetrahedronInterior_iff_bary hv _).mp int
    have value : z s = N (a + ((b - b₀) • Unfolding.shiftAt M e j + (s - r) • d j)) := by
      rw [(hz.piece j s sI).1, arg]
      exact fold_eq hv chart (h.center j) hN fun i _ => (pos i).le
    have zt : z t = z s := by
      conv_lhs => rw [ts]
      exact periodic hz s
    rw [zt]
    refine ⟨?_, value ▸ int⟩
    rw [value, motion_add, Na, map_add, map_smul, map_smul, sr, ← hD, ← hE]
    abel
  have self : |b₀ - b₀| ≤ η / 3 := by
    rw [sub_self, abs_zero]
    positivity
  refine ⟨E, D, ε, η / 3, ?_, ?_, ?_, ε0, by positivity, fun t ht => ?_,
    fun z b hz h0 hb t ht => ?_⟩
  · rw [hE, LinearIsometryEquiv.norm_map, Unfolding.norm_shiftAt, he]
  · rw [hD, LinearIsometryEquiv.norm_map, h.norm]
  · have dir : (holonomy M j).linearIsometryEquiv (d j) = d 0 := h.holonomy_dir j
    have back : (holonomy M j).linearIsometryEquiv (Unfolding.shiftAt M e j) = e :=
      (holonomy M j).linearIsometryEquiv.apply_symm_apply e
    rw [hE, hD, LinearIsometryEquiv.inner_map_map,
      ← (holonomy M j).linearIsometryEquiv.inner_map_map, back, dir, horth]
  · rw [(key z₀ b₀ hz₀ start₀ self t ht).1, sub_self, zero_smul, add_zero]
  · obtain ⟨v1, v2⟩ := key z b hz h0 hb t ht
    refine ⟨?_, v2⟩
    rw [v1, (key z₀ b₀ hz₀ start₀ self t ht).1, sub_self, zero_smul, add_zero]

/-- **The straight chart at an interior member.** -/
theorem exists_straightChart_of_unfolding (hv : AffineIndependent ℝ v) {x : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 1)) {p s₀ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h : Unfolding v (timeShift (x p) s₀) L n τ d M c) {e : Point} (he : ‖e‖ = 1)
    (hfix : (holonomy M n).linearIsometryEquiv e = e) (horth : ⟪e, d 0⟫ = 0)
    (hspan : ∀ w, (holonomy M n).linearIsometryEquiv w = w → ⟪w, d 0⟫ = 0 →
      ∃ b : ℝ, w = b • e)
    (hopen : ∀ᶠ z : Path in 𝓝 (timeShift (x p) s₀), z ∈ rays v L → FollowsImageLaw v z)
    (hprim : ∀ θ : ℝ, (∀ u, x p (u + θ) = x p u) → ∃ k : ℤ, θ = k * L)
    (hray : ∀ᶠ q in 𝓝[Icc 0 1] p, x q ∈ rays v L)
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      range (timeShift (x a)) = range (timeShift (x b)) → a = b) :
    ∃ r > 0, ∃ θ σ : ℝ → ℝ, StraightChart v x p r θ σ := by
  have hL := h.pos
  set y := timeShift (x p) s₀ with hy
  obtain ⟨ρ, hρ, Y, hY, -⟩ := h.exists_displaced hv y.continuous
  obtain ⟨r₁, hr₁, near⟩ := nearbyRaysUnfold hv h he horth hspan hopen
  obtain ⟨rw₀, hrw, δw, hδw, window⟩ := exists_straight_window hv h
  have hnorm (b : ℝ) : ‖b • e‖ = |b| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hfixb (b : ℝ) : (holonomy M n).linearIsometryEquiv (b • e) = b • e := by
    rw [map_smul, hfix]
  set δ₁ := min δw (L / 2) with hδ₁
  have δ0 : 0 < δ₁ := lt_min hδw (half_pos hL)
  -- the time shifts away from the period lattice are excluded by compactness
  set K := Icc (-(L / 2)) (L / 2) ∩ {θ : ℝ | δ₁ ≤ |θ|} with hK
  have Kc : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have far : ∀ᶠ zb : Path × ℝ in 𝓝 (y, 0), ∀ θ ∈ K, ∃ u, |zb.2| < dist (zb.1 (u + θ)) (y u) := by
    refine Kc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have ne : ∃ u, y (u + θ) ≠ y u := by
      by_contra! hcon
      have per : ∀ u, x p (u + θ) = x p u := fun u => by
        have h1 := hcon (u - s₀)
        change x p (u - s₀ + θ + s₀) = x p (u - s₀ + s₀) at h1
        rwa [sub_add_cancel, show u - s₀ + θ + s₀ = u + θ by ring] at h1
      obtain ⟨m, hm⟩ := hprim θ per
      have h1 : |θ| ≤ L / 2 := abs_le.mpr hθ.1
      have h2 : δ₁ ≤ |θ| := hθ.2
      have m0 : m = 0 := by
        by_contra hm0
        have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h4 := mul_le_mul_of_nonneg_right h3 hL.le
        rw [hm, abs_mul, abs_of_pos hL] at h1
        linarith
      rw [hm, m0, Int.cast_zero, zero_mul, abs_zero] at h2
      linarith
    obtain ⟨u, hu⟩ := ne
    have cont : Continuous fun w : (Path × ℝ) × ℝ => dist (w.1.1 (u + w.2)) (y u) - |w.1.2| := by
      have h1 : Continuous fun w : (Path × ℝ) × ℝ => w.1.1 (u + w.2) :=
        continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_const.add continuous_snd))
      exact (h1.dist continuous_const).sub (continuous_snd.comp continuous_fst).abs
    have pos : (0 : ℝ) < dist (y (u + θ)) (y u) - |(0 : ℝ)| := by
      rw [abs_zero, sub_zero]
      exact dist_pos.mpr hu
    filter_upwards [(cont.tendsto ((y, 0), θ)).eventually (lt_mem_nhds pos)] with w hw
    exact ⟨u, sub_pos.mp hw⟩
  rw [nhds_prod_eq] at far
  obtain ⟨Pz, hPz, Pb, hPb, far'⟩ := eventually_prod_iff.mp far
  obtain ⟨εb, hεb, hsub⟩ := Metric.eventually_nhds_iff.mp hPb
  set ε := min (min εb ρ) rw₀ with hε
  have ε0 : 0 < ε := lt_min (lt_min hεb hρ) hrw
  have zero : y 0 = y 0 + (0 : ℝ) • e := by rw [zero_smul, add_zero]
  have nearby := near y h 0 (by rwa [abs_zero]) zero ε ε0
  -- the phase and the displacement read off from the position at one time
  set A : ℝ → ℝ := fun q => -⟪x q s₀ - y 0, d 0⟫ with hA
  set B : ℝ → ℝ := fun q => ⟪x q s₀ - y 0, e⟫ with hB
  have shiftc : Continuous fun z : Path => timeShift z s₀ :=
    continuous_timeShift_pair.comp (continuous_id.prodMk continuous_const)
  have tend : Tendsto (fun q => timeShift (x q) s₀) (𝓝[Icc 0 1] p) (𝓝 y) :=
    shiftc.continuousAt.comp_continuousWithinAt (hx p hp)
  have claim : ∀ᶠ q in 𝓝[Icc 0 1] p,
      |B q| < ρ ∧ ∀ u, x q (u + (s₀ + A q)) = Y (B q • e) u := by
    filter_upwards [tend.eventually nearby, tend.eventually hPz, hray] with q hq hfar hqr
    obtain ⟨θ, b, hb, unf, start⟩ := hq (periodicRay_shiftPath hqr s₀)
    rw [sub_zero] at hb
    have bρ : |b| < ρ := hb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hbr : ε ≤ rw₀ := min_le_right _ _
    set z := timeShift (x q) s₀ with hz
    have eqY : ⇑(timeShift z θ) = Y (b • e) := by
      obtain ⟨-, -, hunf, h0, -⟩ := hY (b • e) (by rwa [hnorm]) (hfixb b)
      exact unfolding_unique hv unf hunf (start.trans h0.symm)
    have zper : Function.Periodic z L :=
      (PeriodicRay.periodic (periodicRay_shiftPath hqr s₀) : Function.Periodic z L)
    set φ := toIcoMod hL (-(L / 2)) θ with hφ
    set m := toIcoDiv hL (-(L / 2)) θ with hm
    have split : θ = φ + m * L := by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul hL _ θ).symm
    have mem := toIcoMod_mem_Ico hL (-(L / 2)) θ
    rw [← hφ] at mem
    have val (u : ℝ) : z (u + φ) = Y (b • e) u := by
      have h1 := congrFun eqY u
      change z (u + θ) = Y (b • e) u at h1
      rw [split, ← add_assoc, zper.int_mul m] at h1
      exact h1
    obtain ⟨-, -, hunf, h0, hdist⟩ := hY (b • e) (by rwa [hnorm]) (hfixb b)
    have φsmall : |φ| < δ₁ := by
      by_contra! hcon
      have mK : φ ∈ K := ⟨⟨mem.1, by linarith [mem.2]⟩, hcon⟩
      have hbε : Pb b := hsub (by
        rw [Real.dist_eq, sub_zero]
        exact hb.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      obtain ⟨u, hu⟩ := far' hfar hbε φ mK
      change |b| < dist (z (u + φ)) (y u) at hu
      rw [val u] at hu
      exact absurd (hdist u) (not_le.mpr (by rwa [hnorm]))
    have back : z 0 = y 0 + (-φ) • d 0 + b • e := by
      have h1 := val (-φ)
      rw [neg_add_cancel] at h1
      have le : |φ| ≤ δw := φsmall.le.trans (min_le_left _ _)
      have mI : -φ ∈ Icc (-δw) δw := abs_le.mp (by rwa [abs_neg])
      have w1 := (window y h (by rw [dist_self]; exact hrw) (-φ) mI).1
      have w2 : Y (b • e) (-φ) = y (-φ) + b • e := by
        have near0 : dist (Y (b • e) 0) (y 0) < rw₀ := by
          rw [h0, dist_eq_norm, add_sub_cancel_left, hnorm]
          exact hb.trans_le hbr
        rw [(window _ hunf near0 (-φ) mI).1, w1, h0]
        abel
      rw [h1, w2, w1]
    have z0 : z 0 = x q s₀ := by
      change x q (0 + s₀) = x q s₀
      rw [zero_add]
    have diff : x q s₀ - y 0 = (-φ) • d 0 + b • e := by
      rw [← z0, back]
      abel
    have Aq : A q = φ := by
      simp only [hA]
      rw [diff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, h.norm, horth]
      ring
    have Bq : B q = b := by
      simp only [hB]
      rw [diff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he, real_inner_comm, horth]
      ring
    rw [Aq, Bq]
    refine ⟨bρ, fun u => ?_⟩
    rw [← val u]
    change x q (u + (s₀ + φ)) = x q (u + φ + s₀)
    congr 1
    ring
  obtain ⟨r', hr', good⟩ := Metric.mem_nhdsWithin_iff.mp claim
  set r := r' / 2 with hr
  have r0 : 0 < r := half_pos hr'
  have inpiece (q : ℝ) (hq : q ∈ arcPiece p r) :
      |B q| < ρ ∧ ∀ u, x q (u + (s₀ + A q)) = Y (B q • e) u := by
    refine good ⟨?_, hq.2⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |q - p| ≤ r := abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    linarith
  have evals : ContinuousOn (fun q => x q s₀) (Icc 0 1) :=
    (continuous_eval_const s₀).comp_continuousOn hx
  have Ac : ContinuousOn A (arcPiece p r) :=
    (((evals.sub continuousOn_const).inner continuousOn_const).neg).mono inter_subset_right
  have Bc : ContinuousOn B (arcPiece p r) :=
    ((evals.sub continuousOn_const).inner continuousOn_const).mono inter_subset_right
  have Binj : InjOn B (arcPiece p r) := by
    intro a ha b hb hab
    refine hinj a ha.2 b hb.2 ?_
    have shiftY (q : ℝ) (hq : q ∈ arcPiece p r) :
        ∃ t : ℝ, timeShift (x q) t = timeShift (Y (B q • e)) 0 := by
      refine ⟨s₀ + A q, ?_⟩
      ext1 u
      change x q (u + (s₀ + A q)) = Y (B q • e) (u + 0)
      rw [add_zero, (inpiece q hq).2]
    obtain ⟨ta, hta⟩ := shiftY a ha
    obtain ⟨tb, htb⟩ := shiftY b hb
    rw [← range_timeShift_eq_of_shift (x a) ta, ← range_timeShift_eq_of_shift (x b) tb, hta, htb,
      hab]
  obtain ⟨sgn, hsgn, mono⟩ : ∃ sgn : ℝ, |sgn| = 1 ∧ StrictMonoOn (fun q => sgn * B q)
      (arcPiece p r) := by
    have eqI : arcPiece p r = Icc (max (p - r) 0) (min (p + r) 1) := Icc_inter_Icc
    have le : max (p - r) 0 ≤ min (p + r) 1 :=
      max_le (le_min (by linarith) (by linarith [hp.2]))
        (le_min (by linarith [hp.1]) zero_le_one)
    rw [eqI] at Bc Binj ⊢
    rcases Bc.strictMonoOn_of_injOn_Icc' le Binj with m | m
    · exact ⟨1, abs_one, fun a ha b hb hab => by simpa using m ha hb hab⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], fun a ha b hb hab => by simpa using m ha hb hab⟩
  have sq : sgn * sgn = 1 := by
    rw [← abs_mul_abs_self, hsgn, mul_one]
  refine ⟨r, r0, fun q => s₀ + A q, fun q => sgn * B q,
    ⟨continuousOn_const.add Ac, continuousOn_const.mul Bc, mono,
      fun q => Set.range fun kj : ℤ × ℕ => τ kj.2 + kj.1 * L + (s₀ + A q),
      fun q => countable_range _, fun q hq t₀ int off => ?_⟩⟩
  obtain ⟨qρ, qY⟩ := inpiece q hq
  obtain ⟨-, -, unf₀, start₀, -⟩ := hY (B q • e) (by rwa [hnorm]) (hfixb _)
  have off' (k : ℤ) (j : ℕ) : t₀ ≠ τ j + k * L := fun eq =>
    off ⟨(k, j), by rw [eq]⟩
  obtain ⟨N, D, ε', δ, hN, hD, hND, hε', hδ, line, move⟩ :=
    exists_germ_translate hv h he horth unf₀ start₀ off' (by rwa [← qY])
  obtain ⟨δ', hδ', Bclose⟩ := Metric.continuousWithinAt_iff.mp (Bc q hq) δ hδ
  refine ⟨sgn • N, D, ε', δ' / 2, ?_, hD, ?_, hε', half_pos hδ', ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul, hN]
  · rw [real_inner_smul_left, hND, mul_zero]
  · intro t ht
    rw [qY, qY]
    exact line t ht
  · intro q' hq' hqq t ht
    obtain ⟨qρ', qY'⟩ := inpiece q' hq'
    obtain ⟨-, -, unf, start, -⟩ := hY (B q' • e) (by rwa [hnorm]) (hfixb _)
    have close : |B q' - B q| ≤ δ := by
      have h1 := Bclose hq' (show dist q' q < δ' by rw [Real.dist_eq]; linarith)
      exact h1.le
    obtain ⟨m1, m2⟩ := move _ _ unf start close t ht
    have coef : (sgn * B q' - sgn * B q) • sgn • N = (B q' - B q) • N := by
      rw [smul_smul, ← mul_sub, mul_right_comm, sq, one_mul]
    rw [qY', qY, coef]
    exact ⟨m1, m2⟩

end HearingTetrahedra.Wave.OrbitCover
