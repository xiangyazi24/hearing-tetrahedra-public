import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.ImageEvaluation.VertexLength
import HearingTetrahedra.Wave.OrbitCover.AltitudeCoverFamily
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRow
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustVisit
import HearingTetrahedra.Wave.FirstArrival.MinimumAltitudeProduct

/-!
# The carrier of an altitude row

In the normalized product chart at the vertex of an altitude row the carrier is the whole family
of the chart: one orbit without a width tie, a closed band with one tie, a two-sided band with
two ties. The family consists of periodic rays, it is relatively open among the periodic rays of
the period, and the carrier meets it.
-/

noncomputable section

open Filter Set Function
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open ProductEndpoint HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ContactTypes (SupportLabel)
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

section scale

/-- Scaling depends continuously on the path. -/
theorem continuous_scalePath (c : ℝ) : Continuous (scalePath c) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.div_const c))).const_smul c

/-- Coordinates in the chart. -/
theorem chart_bary (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) (m : Face)
    (x : Point) : bary A.vertices m (A.scale • x) = bary v (A.perm m) x := by
  rw [MinimumAltitudeChart.vertices, bary_permute _ (affineIndependent_smul v hv A.scale_pos),
    bary_smul v hv A.scale_pos, smul_smul, inv_mul_cancel₀ A.scale_pos.ne', one_smul]

/-- Gradients in the chart. -/
theorem chart_grad (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) (m : Face) :
    grad A.vertices m = A.scale⁻¹ • grad v (A.perm m) := by
  rw [MinimumAltitudeChart.vertices, grad_permute _ (affineIndependent_smul v hv A.scale_pos),
    grad_smul v hv A.scale_pos]

/-- Periodic rays in the chart satisfy the two laws. -/
theorem chart_rayLaws (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hA : A.scale * L = 2) {y : Path} (hy : y ∈ rays v L) :
    RayLaws A.vertices 2 (scalePath A.scale y) := by
  rw [← hA]
  exact (rayLaws_of_periodicRay hv hL hy).chart A.perm A.scale_pos (chart_bary A hv)
    (chart_grad A hv)

/-- A path that obeys the reflection law in the chart obeys it in the tetrahedron. -/
theorem reflectsAt_of_chart (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v)
    {x z : ℝ → Point} {d : ℝ} (hx : ∀ t, A.scale • x t = z (A.scale * t + d)) {t : ℝ}
    (h : ReflectsAt A.vertices z (A.scale * t + d)) : ReflectsAt v x t := by
  have hc := A.scale_pos
  obtain ⟨a, b, δ, hδ, hl, hr, ha, hb, htan⟩ := h
  have move (s : ℝ) (e : Point) (h1 : z (A.scale * s + d) = z (A.scale * t + d) +
      (A.scale * s + d - (A.scale * t + d)) • e) : x s = x t + (s - t) • e := by
    rw [← hx, ← hx] at h1
    refine smul_right_injective Point hc.ne' ?_
    change A.scale • x s = A.scale • (x t + (s - t) • e)
    rw [h1]
    module
  refine ⟨a, b, δ / A.scale, div_pos hδ hc, fun s hs => move s a (hl _ ?_),
    fun s hs => move s b (hr _ ?_), ha, hb, fun w hw => htan w fun m hm => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hs.1 hc.le
    have h2 := mul_le_mul_of_nonneg_left hs.2 hc.le
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h1
    exact ⟨by linarith, by linarith⟩
  · have h1 := mul_le_mul_of_nonneg_left hs.1 hc.le
    have h2 := mul_le_mul_of_nonneg_left hs.2 hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h2
    exact ⟨by linarith, by linarith⟩
  · rw [mem_faces, ← hx, chart_bary A hv] at hm
    rw [chart_grad A hv, real_inner_smul_left, hw _ (mem_faces.mpr hm), mul_zero]

end scale

namespace ProductChart

/-- The ties of the chart select the parameter interval, after an exchange of the two planar
normals if only the first one is tied. -/
theorem exists_kind {w : Face → Point} (G : ProductGeometry w) :
    ∃ (G' : ProductGeometry w) (b : AltitudeBandKind),
      params G' = b.parameters ∧ family G' = family G ∧
        (b = .isolated ↔ sqJ G ≠ 2 * pairing G ∧ sqK G ≠ 2 * pairing G) ∧
        (b = .signedBand ↔ sqJ G = 2 * pairing G ∧ sqK G = 2 * pairing G) := by
  have hswap : family G.swapPlanar = family G := by
    apply Subset.antisymm
    · rintro y ⟨c, r, hr, h⟩
      exact ⟨c, -r, params_swap G hr, by rw [h, path_swap]⟩
    · rintro y ⟨c, r, hr, h⟩
      have h1 : -r ∈ params G.swapPlanar := params_swap G.swapPlanar hr
      exact ⟨c, -r, h1, by rw [h, path_swap, neg_neg]⟩
  have e1 : sqJ G.swapPlanar = sqK G := rfl
  have e2 : sqK G.swapPlanar = sqJ G := rfl
  by_cases hj : sqJ G = 2 * pairing G <;> by_cases hk : sqK G = 2 * pairing G
  · refine ⟨G, .signedBand, ?_, rfl, by simp [hj], by simp [hj, hk]⟩
    ext r
    simp only [params, mem_ofPred_eq, hj, hk, true_and, AltitudeBandKind.parameters, mem_Icc]
    constructor
    · rintro (h | h | h)
      · rw [h]; norm_num
      · exact ⟨by linarith [h.1], h.2⟩
      · exact ⟨h.1, by linarith [h.2]⟩
    · intro h
      rcases le_total 0 r with h1 | h1
      · exact Or.inr (Or.inl ⟨h1, h.2⟩)
      · exact Or.inr (Or.inr ⟨h.1, h1⟩)
  · refine ⟨G.swapPlanar, .halfBand, ?_, hswap, by simp [hj], by simp [hk]⟩
    ext r
    simp only [params, mem_ofPred_eq, e1, e2, pairing_swap, hj, hk, true_and, false_and, or_false,
      AltitudeBandKind.parameters, mem_Icc]
    exact ⟨fun h => h.elim (fun h => by rw [h]; norm_num) id, Or.inr⟩
  · refine ⟨G, .halfBand, ?_, rfl, by simp [hk], by simp [hj]⟩
    ext r
    simp only [params, mem_ofPred_eq, hj, hk, true_and, false_and, or_false,
      AltitudeBandKind.parameters, mem_Icc]
    exact ⟨fun h => h.elim (fun h => by rw [h]; norm_num) id, Or.inr⟩
  · refine ⟨G, .isolated, ?_, rfl, by simp [hj, hk], by simp [hj]⟩
    ext r
    simp only [params, mem_ofPred_eq, hj, hk, false_and, or_false, AltitudeBandKind.parameters,
      mem_Icc]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

end ProductChart

open ProductChart

section chart

variable (A : MinimumAltitudeChart v) (G : ProductGeometry A.vertices)

/-- The paths of the tetrahedron that belong to the family of the chart. -/
def altitudeFamily : Set Path := {y | scalePath A.scale y ∈ family G}

/-- The member with parameter `p`, in the units of the tetrahedron. -/
def altitudePath (p : ℝ) : Path := scalePath A.scale⁻¹ (path G p)

/-- The value of a member. -/
theorem altitudePath_apply (p t : ℝ) :
    altitudePath A G p t = A.scale⁻¹ • path G p (A.scale * t) := by
  rw [altitudePath, scalePath_apply, div_inv_eq_mul, mul_comm]

variable {A G}

/-- The family of the chart is the phase family of its members. -/
theorem altitudePhaseFamily_eq (hL : 0 < L) (hA : A.scale * L = 2) {b : AltitudeBandKind}
    (hb : params G = b.parameters) :
    altitudePhaseFamily b L (altitudePath A G) = altitudeFamily A G := by
  have hc := A.scale_pos
  apply Subset.antisymm
  · rintro _ ⟨⟨p, d⟩, ⟨hp, -⟩, rfl⟩
    refine ⟨-(A.scale * d), p, by rw [hb]; exact hp, ContinuousMap.ext fun t => ?_⟩
    rw [shiftPath_apply, scalePath_apply, timeShift_apply, altitudePath_apply, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul, mul_add, mul_div_cancel₀ _ hc.ne', neg_add_cancel_right]
  · rintro y ⟨d, p, hp, h⟩
    have hper : Periodic (altitudePath A G p) L := fun t => by
      rw [altitudePath_apply, altitudePath_apply, mul_add, hA, path_periodic]
    obtain ⟨d', hd', he⟩ := timeShift_eq_compact_phase hL hper (-(d / A.scale))
    refine ⟨(p, d'), ⟨by rw [← hb]; exact hp, hd'⟩, he.trans (ContinuousMap.ext fun t => ?_)⟩
    have h1 := congrArg (fun z : Path => z (A.scale * t - d)) h
    simp only [shiftPath_apply, scalePath_apply, sub_add_cancel, mul_div_cancel_left₀ _ hc.ne']
      at h1
    rw [timeShift_apply, altitudePath_apply, mul_add, mul_neg, mul_div_cancel₀ _ hc.ne',
      ← sub_eq_add_neg, ← h1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The paths of the family are periodic rays. -/
theorem altitudeFamily_subset_rays (hv : AffineIndependent ℝ v) (hA : A.scale * L = 2) :
    altitudeFamily A G ⊆ rays v L := by
  rintro y ⟨d, p, hp, h⟩
  have hc := A.scale_pos
  have hy (t : ℝ) : A.scale • y t = path G p (A.scale * t + -d) := by
    have h1 := congrArg (fun z : Path => z (A.scale * t + -d)) h
    simp only [shiftPath_apply, scalePath_apply, neg_add_cancel_right,
      mul_div_cancel_left₀ _ hc.ne'] at h1
    exact h1
  have hin (t : ℝ) : Inside v (y t) := fun m => by
    have h1 := (reflects G hp (A.scale * t + -d)).1 (A.perm.symm m)
    rwa [← hy, chart_bary A hv, Equiv.apply_symm_apply] at h1
  have hper : Periodic y L := fun t => by
    refine smul_right_injective Point hc.ne' ?_
    change A.scale • y (t + L) = A.scale • y t
    rw [hy, hy, mul_add, hA, add_right_comm, path_periodic]
  obtain ⟨z, hz, hray⟩ := exists_periodicRay_of_reflectsAt hin hper fun t =>
    reflectsAt_of_chart A hv hy (reflects G hp _).2
  rwa [show z = y from DFunLike.coe_injective hz] at hray

/-- The geometric data of the altitude carrier in the chart. -/
def altitudeOrbitData (hv : AffineIndependent ℝ v) (hL : 0 < L) (hA : A.scale * L = 2)
    (b : AltitudeBandKind) (hb : params G = b.parameters) : AltitudeOrbitData v L where
  kind := b
  path := altitudePath A G
  continuous_path := (continuous_scalePath _).comp (continuous_path G)
  periodicRays := by
    rw [altitudePhaseFamily_eq hL hA hb]
    exact altitudeFamily_subset_rays hv hA
  retraces p _ t := by rw [altitudePath_apply, altitudePath_apply, mul_neg, path_neg]
  locally_exhausts := by
    rw [altitudePhaseFamily_eq hL hA hb, isOpen_iff_mem_nhds]
    intro q hq
    have h1 := ((continuous_scalePath A.scale).comp continuous_subtype_val).continuousAt.eventually
      (eventually_mem_family G hq)
    filter_upwards [h1] with y h2
    exact h2 (chart_rayLaws A hv hL hA y.2)

/-- **A carrier that meets the family of the chart is this family.** -/
theorem carrier_eq_altitudeFamily (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hA : A.scale * L = 2) {K : Set Path} (hK : K ∈ carriers v L) {y : Path} (hy : y ∈ K)
    (hyG : y ∈ altitudeFamily A G) : K = altitudeFamily A G := by
  obtain ⟨G', b, hb, hG, -, -⟩ := exists_kind G
  have hfam : altitudeFamily A G' = altitudeFamily A G := by
    rw [altitudeFamily, altitudeFamily, hG]
  rw [← hfam] at hyG ⊢
  have hph := altitudePhaseFamily_eq (A := A) (G := G') hL hA hb
  obtain ⟨x, hx, rfl⟩ := hK
  have h1 := (altitudeOrbitData hv hL hA b hb).carrier_eq hL (y := y) (by
    change y ∈ altitudePhaseFamily b L (altitudePath A G')
    rw [hph]
    exact hyG)
  rw [← carrierOf_eq_of_mem hx (fun _ hw => periodicRay_reversePath hw) hy, h1]
  exact hph

end chart

/-- **The product chart at a vertex whose doubled altitude is the first active time.** -/
theorem exists_chart (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ)) {i : Face} (hi : L = 2 * altitude v i) :
    ∃ A : MinimumAltitudeChart v, A.perm 0 = i ∧ A.scale * L = 2 ∧
      Nonempty (ProductGeometry A.vertices) := by
  have hn : NonDiametral v := by
    obtain ⟨l, hl, hh, hd⟩ := hs
    match l, hl, hh, hd with
    | .interior k, _, hh, _ =>
      exact HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv k hh
    | .triangle true, _, hh, _ =>
      exact HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv hh
    | .pair false, _, hh, hd =>
      have h1 := firstActive_lt_altitude_of_partition hv hh (hd rfl) i
      rw [clock, ← hi] at h1
      exact absurd h1 (lt_irrefl _)
  have hb := firstActive_le_two_mul_min_of_nonDiametral hv hn
  rw [clock] at hb
  have hTm := WithTop.coe_le_coe.mp hb
  have hmi : minAltitude v ≤ altitude v i := Finset.inf'_le _ (Finset.mem_univ i)
  have hi' : altitude v i = minAltitude v := by
    linarith only [hi, hTm, hmi, min_le_left (minAltitude v) (width v)]
  have hw : minAltitude v ≤ width v := by
    linarith only [hi, hTm, hmi, min_le_right (minAltitude v) (width v)]
  have hpos : 0 < minAltitude v := by
    rw [← hi', altitude]
    exact inv_pos.mpr (norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv i))
  let A : MinimumAltitudeChart v :=
    ⟨Equiv.swap 0 i, (minAltitude v)⁻¹, inv_pos.mpr hpos, rfl,
      by simpa only [Equiv.swap_apply_left] using hi'⟩
  have hA : A.scale * L = 2 := by
    rw [hi, hi', mul_left_comm, A.mul_minAltitude, mul_one]
  have hnu := A.nonDiametral hv hn
  have hwu : 1 ≤ width A.vertices := by
    rw [A.width_eq hv, ← A.mul_minAltitude]
    exact mul_le_mul_of_nonneg_left hw A.scale_pos.le
  refine ⟨A, Equiv.swap_apply_left _ _, hA, ?_⟩
  have hs := firstActive_lt_two_or_twoRightDots (A.independent hv) (A.height hv) hwu (by
    simpa only [normalSlack, CumulativeOrders.AltitudeOrders.normalSlack, altitudeNormals,
      altitudeBaseNormal, Equiv.refl_apply] using hnu.pos_slack (Equiv.refl Face))
  rcases hs with h | h
  · rw [A.clock hv clock, hA] at h
    exact absurd h (lt_irrefl _)
  · exact exists_productGeometry_of_nonDiametral (A.independent hv) hnu (A.height hv) hwu h

/-- A point of a convex hull is not strictly below all the points in one direction. -/
theorem exists_inner_le {S : Set Point} {x : Point} (hx : x ∈ convexHull ℝ S) (g : Point) :
    ∃ z ∈ S, ⟪g, z⟫ ≤ ⟪g, x⟫ := by
  by_contra! h
  have hconv : Convex ℝ {z : Point | ⟪g, x⟫ < innerSL ℝ g z} :=
    convex_halfSpace_gt (innerSL ℝ g).toLinearMap.isLinear _
  have h1 : ⟪g, x⟫ < ⟪g, x⟫ := convexHull_min (fun z hz => h z hz) hconv hx
  exact lt_irrefl _ h1

/-- **The carrier of an altitude row is the whole family of the product chart.** The hypothesis
on the owner excludes two-mirror rows with orthogonal edges that carry the label of an apex row.
For a row with unit resultant the base of the chart is the second active face. -/
theorem altitude_carrier (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (clock : firstActive v = (L : WithTop ℝ)) (P : PhysicalRow v hv L hL) (ho : ProperOwner P)
    (hrow : AltitudeRow P.row) {K : Set Path} (hK : K ∈ carriers v L)
    (hcar : Carries v L K P.contact) :
    ∃ (A : MinimumAltitudeChart v) (G : ProductGeometry A.vertices), A.scale * L = 2 ∧
      K = altitudeFamily A G ∧ (P.row.key.Q = 1 → A.perm 0 = P.ρ 1) := by
  obtain ⟨q, hq, hf, -, y, hy, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  have hray : y ∈ rays v L := carrier_subset hK hy
  have visit (z : Point) (hz : z ∈ ({q.1, q.2.1, q.2.2} : Set Point)) :
      Inside v z ∧ ∃ t, y t = z := by
    obtain ⟨i₀, i₁, i₂, -, -⟩ := hf
    rcases hz with rfl | rfl | hz
    · exact ⟨i₀, t₀, e₀⟩
    · exact ⟨i₁, t₁, e₁⟩
    · rw [mem_singleton_iff.mp hz]
      exact ⟨i₂, t₂, e₂⟩
  have hhull : P.cycle.1 ∈ convexHull ℝ ({q.1, q.2.1, q.2.2} : Set Point) := by
    have h1 : P.cycle.1 ∈ P.contact :=
      subset_convexHull ℝ ({P.cycle.1, P.cycle.2.1, P.cycle.2.2} : Set Point) (Or.inl rfl)
    rw [← hq] at h1
    exact h1
  rcases hrow with ⟨hQ, hpole⟩ | ⟨hQ, howner, hz⟩
  · obtain ⟨hclock, htie⟩ := tied_of_row P hQ hpole
    obtain ⟨A, hA0, hA, ⟨G⟩⟩ := exists_chart hv hs clock hclock
    refine ⟨A, G, hA, ?_, fun _ => hA0⟩
    have hc := A.scale_pos
    have hinj (a b : Face) (hab : a ≠ b) : P.ρ a ≠ P.ρ b := P.ρ.injective.ne hab
    obtain ⟨z, hzS, hzle⟩ := exists_inner_le hhull (grad v (P.ρ 0) + grad v (P.ρ 1))
    obtain ⟨hzin, t, ht⟩ := visit z hzS
    have hz0 : bary v (P.ρ 0) z = 0 ∧ bary v (P.ρ 1) z = 0 := by
      have h1 := bary_sub (v := v) (P.ρ 0) z P.cycle.1
      have h2 := bary_sub (v := v) (P.ρ 1) z P.cycle.1
      rw [P.cycle_contact, mirrorFoot, bary_line hv, if_neg (hinj 0 2 (by decide)),
        if_neg (hinj 0 3 (by decide)), ← mirrorFoot, ← P.cycle_contact, inner_sub_right] at h1
      rw [P.cycle_contact, mirrorFoot, bary_line hv, if_neg (hinj 1 2 (by decide)),
        if_neg (hinj 1 3 (by decide)), ← mirrorFoot, ← P.cycle_contact, inner_sub_right] at h2
      rw [inner_add_left, inner_add_left] at hzle
      have h3 := hzin (P.ρ 0)
      have h4 := hzin (P.ρ 1)
      constructor <;> linarith
    have hlaws := chart_rayLaws A hv hL hA hray
    have hval (m : Face) : bary A.vertices m (scalePath A.scale y (A.scale * t)) =
        bary v (A.perm m) z := by
      rw [scalePath_apply, mul_div_cancel_left₀ _ hc.ne', chart_bary A hv, ht]
    have hbase : bary A.vertices 0 (scalePath A.scale y (A.scale * t)) = 0 := by
      rw [hval, hA0, hz0.2]
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, A.perm l.succ = P.ρ 0 := by
      have h1 : A.perm.symm (P.ρ 0) ≠ 0 := fun h => by
        rw [Equiv.symm_apply_eq, hA0] at h
        exact hinj 0 1 (by decide) h
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr h1
      exact ⟨l, by rw [hl, Equiv.apply_symm_apply]⟩
    have hside : bary A.vertices l.succ (scalePath A.scale y (A.scale * t)) = 0 := by
      rw [hval, hl, hz0.1]
    have htie' : ⟪altitudeNormals A.vertices l, altitudeNormals A.vertices l⟫ =
        2 * ⟪altitudeBaseNormal A.vertices, altitudeNormals A.vertices l⟫ := by
      rw [altitudeBaseNormal, altitudeNormals, chart_grad A hv, chart_grad A hv, hl, hA0,
        inner_neg_left]
      simp only [real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, htie, real_inner_comm (grad v (P.ρ 0)) (grad v (P.ρ 1))]
      ring
    have hF := coneForm G
    refine carrier_eq_altitudeFamily hv hL hA hK hy ?_
    have hcases : l = G.i ∨ l = G.j ∨ l = G.k := by
      have h1 := G.hij
      have h2 := G.hik
      have h3 := G.hjk
      omega
    rcases hcases with rfl | rfl | rfl
    · rw [G.axial_normal, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, G.norm_axis, inner_na] at htie'
      have := pow_pos G.scale_pos 2
      nlinarith
    · rw [inner_jj, inner_nj] at htie'
      have h1 := mem_of_edge G.swapPlanar (by
        change sqJ G = 2 * pairing G.swapPlanar
        rw [pairing_swap]
        linarith) hlaws hbase hside
      rw [path_swap] at h1
      exact ⟨_, -1, Or.inr (Or.inr ⟨by linarith, le_rfl, by norm_num⟩), h1⟩
    · rw [inner_kk, inner_nk] at htie'
      have h1 : sqK G = 2 * pairing G := by linarith
      exact ⟨_, 1, Or.inr (Or.inl ⟨h1, zero_le_one, le_rfl⟩), mem_of_edge G h1 hlaws hbase hside⟩
  · have hskew : P.row.key.skew = 1 := by
      have hs := P.row.shape
      cases hr : P.row.owner <;> simp only [hr] at hs
      case c3 => exact absurd hr howner
      case ordinaryPlanar => exact absurd hs.2.2 hz
      case capPlanar => exact absurd hs.2.2 hz
      case ordinaryHA => exact absurd hs.1 (ne_of_lt hQ)
      case apex => exact hs.2.1
      case tieI => exact absurd hs.1 (ne_of_lt hQ)
      case tieK => exact absurd hs.1 (ne_of_lt hQ)
    have hangle : areaFrozenAngle v L hL P.ρ P.row.key ≠ 0 := fun h0 => hz (zeroAngle_of_row P h0)
    obtain ⟨b, hb⟩ := apex_of_row P hskew hangle fun hopen => howner (ho hopen hQ)
    rw [hb] at hhull
    obtain ⟨z, hzS, hzle⟩ := exists_inner_le hhull (-grad v b)
    obtain ⟨hzin, t, ht⟩ := visit z hzS
    have hzb : z = v b := by
      have h1 := bary_sub (v := v) b z (v b)
      rw [bary_vertex v hv, if_pos rfl, inner_sub_right] at h1
      rw [inner_neg_left, inner_neg_left] at hzle
      have h2 := bary_sum v z
      refine eq_of_bary hv fun m => ?_
      rw [bary_vertex v hv]
      have h3 : ∑ n ∈ Finset.univ.erase b, bary v n z = 1 - bary v b z := by
        rw [← h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        ring
      have h4 : 0 ≤ ∑ n ∈ Finset.univ.erase b, bary v n z := Finset.sum_nonneg fun n _ => hzin n
      split_ifs with hm
      · rw [hm]
        linarith
      · have h5 : ∑ n ∈ Finset.univ.erase b, bary v n z = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun n _ => hzin n).mp h5 m
          (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    rw [hzb] at ht
    obtain ⟨-, hclock⟩ := productVertex_and_period_eq_of_le_firstActive hv hs hL clock.ge hray
      ⟨t, ht⟩
    obtain ⟨A, hA0, hA, ⟨G⟩⟩ := exists_chart hv hs clock hclock
    refine ⟨A, G, hA, carrier_eq_altitudeFamily hv hL hA hK hy ?_, fun h => absurd h hQ.ne⟩
    obtain ⟨c, h1⟩ := mem_of_vertex G (chart_rayLaws A hv hL hA hray) (t := A.scale * t) (by
      rw [scalePath_apply, mul_div_cancel_left₀ _ A.scale_pos.ne', ht, ← hA0]
      rfl)
    exact ⟨c, 0, Or.inl rfl, h1⟩

end HearingTetrahedra.Wave.OrbitCover
