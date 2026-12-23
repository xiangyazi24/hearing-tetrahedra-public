import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieSection
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctArc
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedSymmetry
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkGeometry

/-!
# The transverse vector of the band at the apex

At the apex of an altitude band with one tie the transverse vector of the band is the azimuthal
direction of the wedge. Near the vertex the height of a member over the cap face is the absolute
value of an affine function of the time, since the cap face is orthogonal to the other faces
through the vertex. The member retraces itself about the time of the vertex, so its transverse
displacement has no part normal to the cap face.
-/

noncomputable section

open Filter Set WithLp
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- A function which is the absolute value of an affine function on a first interval, and which at
every time is affine before and continues with reflection at zero, is this absolute value. -/
private theorem eq_abs_affine {z : ℝ → ℝ} (hz : Continuous z) {p m t₀ t₁ ε : ℝ} (hε : 0 < ε)
    (h01 : t₀ ≤ t₁) (start : ∀ t ∈ Icc (t₀ - ε) t₀, z t = |p + m * t|)
    (germ : ∀ T ∈ Icc t₀ t₁, ∃ w δ : ℝ, 0 < δ ∧ (∀ t ∈ Icc (T - δ) T, z t = z T + (t - T) * w) ∧
      ∀ t ∈ Icc T (T + δ), z t = |z T + (t - T) * w|) :
    z t₁ = |p + m * t₁| := by
  let s : Set ℝ := {t | ∀ u ∈ Icc (t₀ - ε) t, z u = |p + m * u|}
  have hc : Continuous fun t : ℝ => |p + m * t| := by fun_prop
  have hs : IsClosed s := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    simp only [s, mem_compl_iff, Set.mem_ofPred_eq, not_forall] at ht
    obtain ⟨u, hu, hne⟩ := ht
    have hu0 : t₀ < u := not_le.mp fun h => hne (start u ⟨hu.1, h⟩)
    have hopen : IsOpen {r | z r ≠ |p + m * r|} := isOpen_ne_fun hz hc
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hopen u hne
    obtain ⟨d', hd', hd'd, hd'u⟩ : ∃ d' : ℝ, 0 < d' ∧ d' < d ∧ d' ≤ u - t₀ :=
      ⟨min (d / 2) (u - t₀), lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    have hu' : u - d' ∈ {r | z r ≠ |p + m * r|} := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd']
      exact hd'd
    refine mem_of_superset (Ioi_mem_nhds (show u - d' < t by linarith [hu.2])) fun r hr h => ?_
    exact hu' (h (u - d') ⟨by linarith, le_of_lt hr⟩)
  have h0 : t₀ ∈ s := start
  have key : Icc t₀ t₁ ⊆ s := by
    refine (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0 fun T hT => ?_
    obtain ⟨hTs, hT0, hT1⟩ := hT
    obtain ⟨w, δ, hδ, left, right⟩ := germ T ⟨hT0, hT1.le⟩
    have hzT : z T = |p + m * T| := hTs T ⟨by linarith, le_rfl⟩
    obtain ⟨η, hη, hηδ, hηε, hηm⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ ε ∧
        (p + m * T ≠ 0 → |m| * η < |p + m * T|) := by
      by_cases h : p + m * T = 0
      · exact ⟨min δ ε, lt_min hδ hε, min_le_left _ _, min_le_right _ _, fun h' => absurd h h'⟩
      have hm : (0 : ℝ) < |m| + 1 := by positivity
      have hq : 0 < |p + m * T| / (|m| + 1) := div_pos (abs_pos.mpr h) hm
      refine ⟨min (min δ ε) (|p + m * T| / (|m| + 1)), lt_min (lt_min hδ hε) hq,
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        fun _ => ?_⟩
      have h1 := (le_div_iff₀ hm).1
        (min_le_right (min δ ε) (|p + m * T| / (|m| + 1)))
      have h2 : 0 < min (min δ ε) (|p + m * T| / (|m| + 1)) := lt_min (lt_min hδ hε) hq
      nlinarith
    have hback : z T + -η * w = |p + m * T - m * η| := by
      have h1 := left (T - η) ⟨by linarith, by linarith⟩
      rw [hTs (T - η) ⟨by linarith, by linarith⟩, sub_sub_cancel_left] at h1
      rw [← h1]
      congr 1
      ring
    have fwd : ∀ t ∈ Icc T (T + η), z t = |p + m * t| := by
      intro t ht
      rw [right t ⟨ht.1, ht.2.trans (by linarith)⟩]
      have hsplit : p + m * t = (p + m * T) + m * (t - T) := by ring
      have hr : 0 ≤ t - T := by linarith [ht.1]
      have hrη : t - T ≤ η := by linarith [ht.2]
      have hmη : |m * η| = |m| * η := by rw [abs_mul, abs_of_pos hη]
      have hmr : |m * (t - T)| ≤ |m| * η := by
        rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left hrη (abs_nonneg _)
      rcases lt_trichotomy (p + m * T) 0 with h | h | h
      · have h1 := hηm h.ne
        rw [abs_of_neg h] at h1 hzT
        have h2 := le_abs_self (m * η)
        have h3 := neg_abs_le (m * η)
        rw [abs_of_neg (by linarith : p + m * T - m * η < 0), hzT] at hback
        have hw : w = -m := by
          have h4 : η * w = η * (-m) := by linear_combination -hback
          exact mul_left_cancel₀ hη.ne' h4
        rw [hsplit, hzT, hw,
          show -(p + m * T) + (t - T) * -m = -((p + m * T) + m * (t - T)) by ring, abs_neg]
      · rw [h, abs_zero] at hzT
        rw [h, zero_sub, abs_neg, hmη, hzT, zero_add] at hback
        have hw : w = -|m| := by
          have h4 : η * w = η * (-|m|) := by linear_combination -hback
          exact mul_left_cancel₀ hη.ne' h4
        rw [hsplit, h, hzT, hw, zero_add, zero_add, abs_mul, abs_mul, abs_neg, abs_abs, mul_comm]
      · have h1 := hηm h.ne'
        rw [abs_of_pos h] at h1 hzT
        have h2 := le_abs_self (m * η)
        rw [abs_of_pos (by linarith : 0 < p + m * T - m * η), hzT] at hback
        have hw : w = m := by
          have h4 : η * w = η * m := by linear_combination -hback
          exact mul_left_cancel₀ hη.ne' h4
        rw [hsplit, hzT, hw, mul_comm (t - T)]
    refine mem_of_superset (Ioo_mem_nhdsGT (show T < T + η by linarith)) fun t ht u hu => ?_
    rcases le_total u T with h | h
    · exact hTs u ⟨hu.1, h⟩
    · exact fwd u ⟨h, hu.2.trans ht.2.le⟩
  exact key ⟨h01, le_rfl⟩ t₁ ⟨by linarith, le_rfl⟩

/-- A function which the generators preserve is preserved by the group. -/
private theorem invariant_closure {S : Set (Point ≃ᵃⁱ[ℝ] Point)} (f : Point → ℝ)
    (h : ∀ g ∈ S, ∀ w, f (g w) = f w) {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ Subgroup.closure S) :
    ∀ w, f (M w) = f w := by
  induction hM using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro w; rw [AffineIsometryEquiv.coe_one, id_eq]
  | mul g g' _ _ ih ih' =>
    intro w
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, ih, ih']
  | inv g _ ih =>
    intro w
    have h1 := ih (g⁻¹ w)
    have h2 : g (g⁻¹ w) = w := by
      rw [AffineIsometryEquiv.coe_inv]
      exact g.apply_symm_apply w
    rw [h2] at h1
    exact h1.symm

/-- **The transverse vector of the band at the apex** is the azimuthal direction of the wedge, up
to sign. The end member is assumed to lie on the altitude at points arbitrarily close before the
time `tA`, as given by `exists_apexTieSection`. -/
theorem apexTie_across (hv : AffineIndependent ℝ v) {hL : 0 < L} {N : ℕ}
    {rows : Fin N → PhysicalRow v hv L hL} {K : Set Path} {carried : Finset (Fin N)}
    {x : ℝ → Path} {width : ℝ} {endRow : Bool → Fin N} {middle : Option (Fin N)}
    (data : AltitudeStraightData rows K carried x width endRow middle) (i : Fin N)
    {b c : Face} {e : Point ≃ᵃⁱ[ℝ] Point} {n : Point} {a : ℝ}
    (hgeo : ApexGeometry v hv L hL (rows i) b c e n a) (hL2 : L = 2 * FourFacePaths.altitude v b)
    {nv : Point} {tA ξ₀ : ℝ} (hwin : IncomingWindow v x width false 0 nv tA ξ₀)
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁)
    (hpt : ∀ ξ ∈ Ioc 0 ξ₁, ∃ h ∈ Ioc 0 ξ, x 0 (tA - h) = v b + h • n) :
    nv = e.linearIsometryEquiv.symm (azimuthParts
        (areaFrozenAngle v L hL (rows i).ρ (rows i).row.key) 0 1 0) ∨
      nv = -e.linearIsometryEquiv.symm (azimuthParts
        (areaFrozenAngle v L hL (rows i).ρ (rows i).row.key) 0 1 0) := by
  have hw : 0 < width := data.band.width_pos
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  have hx0 : x 0 ∈ rays v L := data.directed.rays_mem 0 0 h0w
  -- the end member arrives at the vertex along the altitude
  obtain ⟨e₁, -, horth, hline⟩ := hwin.line
  have line (t : ℝ) (ht : t ∈ Icc (tA - ξ₀) tA) : x 0 t = x 0 tA + (t - tA) • e₁ := hline t ht
  obtain ⟨h₁, hh₁, p₁⟩ := hpt (min ξ₁ ξ₀) ⟨lt_min hξ₁ hwin.pos, min_le_left _ _⟩
  have hh₁0 : h₁ ≤ ξ₀ := hh₁.2.trans (min_le_right _ _)
  obtain ⟨h₂, hh₂, p₂⟩ := hpt (h₁ / 2)
    ⟨half_pos hh₁.1, by linarith [hh₁.1, hh₁.2, min_le_left ξ₁ ξ₀]⟩
  have q₁ := line (tA - h₁) ⟨by linarith, by linarith [hh₁.1]⟩
  have q₂ := line (tA - h₂) ⟨by linarith [hh₂.2, hh₁.1], by linarith [hh₂.1]⟩
  rw [p₁, sub_sub_cancel_left] at q₁
  rw [p₂, sub_sub_cancel_left] at q₂
  have he₁ : e₁ = -n := by
    have h3 : (h₁ - h₂) • e₁ = (h₁ - h₂) • (-n) := by
      have h4 : (h₁ - h₂) • e₁ =
          (x 0 tA + -h₂ • e₁) - (x 0 tA + -h₁ • e₁) := by module
      rw [h4, ← q₁, ← q₂]
      module
    exact smul_right_injective Point (by linarith [hh₂.2, hh₁.1] : h₁ - h₂ ≠ 0) h3
  have htA : x 0 tA = v b := by
    rw [he₁] at q₁
    have h3 : x 0 tA + -h₁ • -n = x 0 tA + h₁ • n := by module
    rw [h3] at q₁
    exact (add_right_cancel q₁).symm
  have hback (t : ℝ) (ht : t ∈ Icc (tA - ξ₀) tA) : x 0 t = v b + (tA - t) • n := by
    rw [line t ht, htA, he₁]
    module
  have hon : ⟪nv, n⟫ = 0 := by
    have h := horth
    rwa [he₁, inner_neg_right, neg_eq_zero] at h
  -- the members retrace themselves about the time of the vertex
  obtain ⟨Y, hY⟩ : ∃ Y : Path, Y = timeShift (x 0) tA := ⟨_, rfl⟩
  have hYray : Y ∈ rays v L := by
    have h : shiftPath (x 0) tA ∈ rays v L := (periodicRayTimeSymmetry v L (x 0) hx0).1 _
    have h' : shiftPath (x 0) tA = Y := by
      rw [hY]
      refine ContinuousMap.ext fun u => ?_
      rw [shiftPath_apply, timeShift_apply]
    rwa [h'] at h
  have Y0 : Y 0 = v b := by rw [hY, timeShift_apply, zero_add, htA]
  have hYper : Function.Periodic Y L := PeriodicRay.periodic hYray
  obtain ⟨-, -, up, down⟩ := apex_arcs hv hL hL2 hYray Y0 hgeo.normal
  have hYeven (t : ℝ) : Y (-t) = Y t := by
    have half (r : ℝ) (hr : r ∈ Icc 0 (L / 2)) : Y (-r) = Y r := by
      have h := down (L - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [sub_sub_cancel] at h
      rw [up r hr, ← h, show L - r = -r + L by ring, hYper]
    have hmem := toIcoMod_mem_Ico hL 0 t
    rw [zero_add] at hmem
    obtain ⟨r, hr⟩ : ∃ r, r = toIcoMod hL 0 t := ⟨_, rfl⟩
    rw [← hr] at hmem
    have e1 : Y t = Y r := by rw [hr, toIcoMod, hYper.sub_zsmul_eq]
    have e2 : Y (-t) = Y (-r) := by
      have h : -r = -t + toIcoDiv hL 0 t • L := by
        rw [hr, toIcoMod]
        ring
      rw [h, hYper.zsmul]
    rw [e1, e2]
    rcases le_total r (L / 2) with h | h
    · exact half r ⟨hmem.1, h⟩
    · have h3 := half (L - r) ⟨by linarith [hmem.2], by linarith⟩
      have h4 : Y (-r) = Y (L - r) := by rw [show L - r = -r + L by ring, hYper]
      have h5 : Y (-(L - r)) = Y r := by
        rw [show -(L - r) = r - L by ring, hYper.sub_eq]
      rw [h4, ← h3, h5]
  have hx0Y (t : ℝ) : x 0 t = Y (t - tA) := by rw [hY, timeShift_apply, sub_add_cancel]
  have htwice : ∃ k : ℤ, 2 * tA = (k : ℝ) * L := by
    refine data.primitive 0 h0w (2 * tA) (ContinuousMap.ext fun u => ?_)
    rw [timeShift_apply, ← data.retraces 0 h0w u, hx0Y, hx0Y (-u),
      show u + 2 * tA - tA = -(-u - tA) by ring, hYeven]
  obtain ⟨k, hk⟩ := htwice
  have hsym (s : ℝ) (hs : s ∈ Icc 0 width) (u : ℝ) : x s (tA + u) = x s (tA - u) := by
    have h0 : timeShift (x s) 0 = x s :=
      ContinuousMap.ext fun r => by rw [timeShift_apply, add_zero]
    have hper : Function.Periodic (x s) L := by
      have h := PeriodicRay.periodic (data.directed.rays_mem 0 s hs)
      exact h
    rw [show tA + u = -(tA - u) + (k : ℝ) * L by rw [← hk]; ring]
    rw [hper.int_mul k, data.retraces s hs]
  -- a member near the vertex
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : Point, dist p (v b) < ρ → 0 < bary v b p := by
    have hc : Continuous fun p : Point => bary v b p := by
      have h : (fun p : Point => bary v b p) =
          fun p => bary v b (v b) + ⟪grad v b, p - v b⟫ := by
        funext p
        rw [← bary_sub]
        ring
      rw [h]
      fun_prop
    have h1 : 0 < bary v b (v b) := by rw [bary_vertex v hv, if_pos rfl]; exact one_pos
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_const_lt h1)
    exact ⟨ρ, hρ, fun p hp => h hp⟩
  obtain ⟨ξ, hξ, hξ0, hξρ⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ ξ ≤ ρ / 8 :=
    ⟨min ξ₀ (ρ / 8), lt_min hwin.pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨τ', δ, hτ', hδ, hfam⟩ := hwin.window ξ ⟨hξ, hξ0⟩
  obtain ⟨τ, hτ, hττ, hτξ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ' ∧ τ ≤ ξ :=
    ⟨min τ' ξ, lt_min hτ' hξ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs0, hsδ, hsw, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ s < width ∧ s ≤ ρ / 8 := by
    refine ⟨min (min δ (width / 2)) (ρ / 8),
      lt_min (lt_min hδ (half_pos hw)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hw), min_le_right _ _⟩
  have hsI : s ∈ Icc 0 width := ⟨hs0.le, hsw.le⟩
  have hsO : s ∈ Ioo 0 width := ⟨hs0, hsw⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ξ - τ / 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by linarith
  have huξ : u ≤ ξ := by linarith
  have hwindow (t : ℝ) (ht : t ∈ Icc (tA - ξ) (tA - u)) : x s t = v b + (tA - t) • n + s • nv := by
    have h := (hfam s hsI (by
        change |s - 0| ≤ δ
        rw [sub_zero, abs_of_pos hs0]
        exact hsδ) t ⟨ht.1, by linarith [ht.2]⟩).1
    change x s t = x 0 t + |s - 0| • nv at h
    rw [sub_zero, abs_of_pos hs0] at h
    rw [h, hback t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hsray : x s ∈ rays v L := data.directed.rays_mem 0 s hsI
  have hlaw : FollowsImageLaw v (x s) := (data.directed.member 0 s hsO).law
  have hn1 := hgeo.unit
  have hnear (T : ℝ) (hT : T ∈ Icc (tA - u) (tA + u)) : b ∉ contactFaces v (x s T) := by
    intro h
    have h0 : bary v b (x s T) = 0 := (Finset.mem_filter.1 h).2
    refine (hball _ ?_).ne' h0
    have h1 : dist (x s T) (x s (tA - u)) ≤ 2 * u := by
      refine ((lipschitz_of_periodicRay hsray).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      constructor <;> linarith [hT.1, hT.2]
    have h2 : dist (x s (tA - u)) (v b) ≤ u + s := by
      rw [hwindow (tA - u) ⟨by linarith, le_rfl⟩, sub_sub_cancel, dist_eq_norm, add_assoc,
        add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hn1, hwin.unit, mul_one, mul_one, Real.norm_of_nonneg hu0.le,
        Real.norm_of_nonneg hs0.le]
    linarith [dist_triangle (x s T) (x s (tA - u)) (v b)]
  -- the cap face is orthogonal to the other faces through the vertex
  have hcb : c ≠ b ∧ c ≠ (rows i).ρ 0 ∧ c ≠ (rows i).ρ 1 := by
    have hne (p q : Fin 4) (h : p ≠ q) : (rows i).ρ p ≠ (rows i).ρ q :=
      (rows i).ρ.injective.ne h
    rcases hgeo.faces with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩
  have hb01 : (rows i).ρ 0 ≠ b ∧ (rows i).ρ 1 ≠ b := by
    have hne (p q : Fin 4) (h : p ≠ q) : (rows i).ρ p ≠ (rows i).ρ q :=
      (rows i).ρ.injective.ne h
    rcases hgeo.faces with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact ⟨hne _ _ (by decide), hne _ _ (by decide)⟩
  have hgradc (w : Point) : ⟪grad v c, w⟫ = ‖grad v c‖ * e.linearIsometryEquiv w 2 := by
    have h1 := bary_sub v c (v b + w) (v b)
    rw [add_sub_cancel_left] at h1
    have h2 : bary v c (v b) = 0 := by rw [bary_vertex v hv, if_neg hcb.1]
    have h3 := hgeo.cap (v b + w)
    rw [hgeo.placement.apply, add_sub_cancel_left] at h3
    rw [← h1, h2, sub_zero, h3]
  have horthc (m : Face) (h0 : m = (rows i).ρ 0 ∨ m = (rows i).ρ 1) :
      ⟪grad v c, grad v m⟫ = 0 := by
    have hE (w : Point) := hgradc w
    have key : e.linearIsometryEquiv (grad v c) =
        ‖grad v c‖ • (!₂[0, 0, 1] : Point) := by
      refine ext_inner_right ℝ fun w => ?_
      have h1 := hgradc (e.linearIsometryEquiv.symm w)
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← e.linearIsometryEquiv.apply_symm_apply w, e.linearIsometryEquiv.inner_map_map, h1,
        LinearIsometryEquiv.apply_symm_apply, real_inner_smul_left, PiLp.inner_apply,
        Fin.sum_univ_three]
      simp
    rcases h0 with rfl | rfl
    · rw [real_inner_comm, hgeo.placement.grad_i, key]
      simp
    · rw [real_inner_comm, hgeo.placement.grad_j, key]
      simp
  have hgroup (J : Finset Face) (hJ : b ∉ J) {M : Point ≃ᵃⁱ[ℝ] Point}
      (hM : M ∈ contactGroup v J) (w : Point) : |bary v c (M w)| = |bary v c w| := by
    refine invariant_closure (fun p => |bary v c p|) ?_ hM w
    rintro _ ⟨m, hm, rfl⟩ w
    have hmb : m ≠ b := fun h => hJ (h ▸ hm)
    have hcover : m = (rows i).ρ 0 ∨ m = (rows i).ρ 1 ∨ m = c := by
      obtain ⟨j, rfl⟩ := (rows i).ρ.surjective m
      rcases hgeo.faces with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp at hmb ⊢
    rcases hcover with h | h | h
    · rw [bary_faceReflect_face hv, horthc m (Or.inl h), mul_zero, sub_zero]
    · rw [bary_faceReflect_face hv, horthc m (Or.inr h), mul_zero, sub_zero]
    · rw [h, bary_faceReflect_self hv, abs_neg]
  -- the height over the cap face
  have hbary (p w : Point) (t : ℝ) : bary v c (p + t • w) = bary v c p + t * ⟪grad v c, w⟫ := by
    have h1 := bary_sub v c (p + t • w) p
    rw [add_sub_cancel_left, real_inner_smul_right] at h1
    linear_combination h1
  have hcont : Continuous fun t : ℝ => bary v c (x s t) := by
    have h : (fun t : ℝ => bary v c (x s t)) =
        fun t => bary v c (v b) + ⟪grad v c, x s t - v b⟫ := by
      funext t
      rw [← bary_sub]
      ring
    rw [h]
    exact continuous_const.add (continuous_const.inner ((x s).continuous.sub continuous_const))
  set γ := e.linearIsometryEquiv nv 2 with hγ
  have hEn : e.linearIsometryEquiv n 2 = a := by
    rw [hgeo.coords]
    simp [azimuthParts]
  have hheight (t : ℝ) (ht : t ∈ Icc (tA - ξ) (tA - u)) :
      bary v c (x s t) = ‖grad v c‖ * ((tA - t) * a + s * γ) := by
    have h1 := bary_sub v c (x s t) (v b)
    have h2 : bary v c (v b) = 0 := by rw [bary_vertex v hv, if_neg hcb.1]
    rw [h2, sub_zero] at h1
    have h3 : x s t - v b = (tA - t) • n + s • nv := by
      rw [hwindow t ht]
      module
    rw [h1, h3, inner_add_right, real_inner_smul_right, real_inner_smul_right, hgradc, hgradc,
      hEn, ← hγ]
    ring
  have hinside (t : ℝ) : 0 ≤ bary v c (x s t) := PeriodicRay.inside hsray t c
  have hmain : bary v c (x s (tA + u)) =
      |‖grad v c‖ * (tA * a + s * γ) + -(‖grad v c‖ * a) * (tA + u)| := by
    refine eq_abs_affine hcont (t₀ := tA - u) (ε := τ / 2) (half_pos hτ) (by linarith)
      (fun t ht => ?_) (fun T hT => ?_)
    · have ht' : t ∈ Icc (tA - ξ) (tA - u) := ⟨by linarith [ht.1], ht.2⟩
      have h := hheight t ht'
      have h' : ‖grad v c‖ * (tA * a + s * γ) + -(‖grad v c‖ * a) * t = bary v c (x s t) := by
        rw [h]
        ring
      rw [h', abs_of_nonneg (hinside t)]
    · have hch : HasChart v (x s T) := (data.regular s hsO T).2.1
      obtain ⟨d, η, hη, left, right⟩ := foldGerm_of_ray hv hsray hlaw hch
      refine ⟨⟪grad v c, d⟫, η, hη, fun t ht => ?_, fun t ht => ?_⟩
      · rw [left t ht, hbary]
      · obtain ⟨M, hM, hMz⟩ : ∃ M ∈ contactGroup v (contactFaces v (x s T)),
            M (x s T + (t - T) • d) = fold v (x s T) (x s T + (t - T) • d) := by
          unfold fold
          split_ifs with h
          · exact ⟨_, h.choose_spec.1, rfl⟩
          · exact ⟨1, one_mem _, rfl⟩
        rw [← hbary, ← hgroup _ (hnear T hT) hM, hMz, ← right t ht, abs_of_nonneg (hinside t)]
  -- the two sides of the vertex
  have hγ0 : γ = 0 := by
    have h1 := hheight (tA - u) ⟨by linarith, le_rfl⟩
    rw [sub_sub_cancel, ← hsym s hsI, hmain] at h1
    have hk0 : 0 < ‖grad v c‖ := hgeo.capPos
    have h2 : ‖grad v c‖ * (tA * a + s * γ) + -(‖grad v c‖ * a) * (tA + u) =
        ‖grad v c‖ * (s * γ - u * a) := by ring
    rw [h2, abs_mul, abs_of_pos hk0] at h1
    have h3 := mul_left_cancel₀ hk0.ne' h1
    have h4 : (s * γ - u * a) ^ 2 = (u * a + s * γ) ^ 2 := by
      rw [← h3, sq_abs]
    have h5 : (u * a * s) * γ = 0 := by linear_combination (-1 / 4 : ℝ) * h4
    exact (mul_eq_zero.1 h5).resolve_left (mul_pos (mul_pos hu0 hgeo.axial) hs0).ne'
  -- the vector in the coordinates of the wedge
  obtain ⟨δ', hδ'⟩ : ∃ z, z = areaFrozenAngle v L hL (rows i).ρ (rows i).row.key := ⟨_, rfl⟩
  rw [← hδ']
  obtain ⟨p, hp⟩ : ∃ p, p = e.linearIsometryEquiv nv := ⟨_, rfl⟩
  have hp2 : p 2 = 0 := by rw [hp, ← hγ, hγ0]
  have hQ := (rows i).row.key.Qpos
  have hrad : Real.cos δ' * p 0 + Real.sin δ' * p 1 = 0 := by
    have h1 : ⟪p, e.linearIsometryEquiv n⟫ = 0 := by
      rw [hp, e.linearIsometryEquiv.inner_map_map, hon]
    rw [hgeo.coords, ← hδ', PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp [azimuthParts, hp2] at h1
    refine (mul_eq_zero.1 (?_ : (rows i).row.key.Q *
      (Real.cos δ' * p 0 + Real.sin δ' * p 1) = 0)).resolve_left hQ.ne'
    linear_combination h1
  have hnorm : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have h1 : ‖p‖ ^ 2 = 1 := by
      rw [hp, e.linearIsometryEquiv.norm_map, hwin.unit, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hp2] at h1
    simpa using h1
  have htrig := Real.sin_sq_add_cos_sq δ'
  obtain ⟨α, hα⟩ : ∃ α, α = -p 0 * Real.sin δ' + p 1 * Real.cos δ' := ⟨_, rfl⟩
  have hα2 : α ^ 2 = 1 := by
    rw [hα]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * htrig + hnorm -
      (Real.cos δ' * p 0 + Real.sin δ' * p 1) * hrad
  have hpα : p = α • azimuthParts δ' 0 1 0 := by
    ext j
    fin_cases j
    · simp [azimuthParts, hα]
      linear_combination (-p 0) * htrig + Real.cos δ' * hrad
    · simp [azimuthParts, hα]
      linear_combination (-p 1) * htrig + Real.sin δ' * hrad
    · simp [azimuthParts, hp2]
  have hnv : nv = α • e.linearIsometryEquiv.symm (azimuthParts δ' 0 1 0) := by
    rw [← map_smul, ← hpα, hp, LinearIsometryEquiv.symm_apply_apply]
  rcases sq_eq_one_iff.1 hα2 with h | h
  · left
    rw [hnv, h, one_smul]
  · right
    rw [hnv, h, neg_one_smul]

end HearingTetrahedra.Wave.RowEvaluation
