import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieLink
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndTight
import HearingTetrahedra.Wave.RowEvaluation.IncomingBandEnd
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements
import HearingTetrahedra.Wave.OrbitCover.AltitudeStraight
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRow
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon

/-!
# The tight end section at the apex of the altitude band with one tie

The end member of an altitude band at the apex row passes through the product vertex. The section
of the band just before the vertex is flat and tight about this member, and its origin and
direction are the base point and the first frame vector of the chain at the apex. So the chain
reads these sections.
-/

noncomputable section

open Filter Set WithLp
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet HearingTetrahedra.Inverse
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The rays of the period outside one carrier form a compact set. -/
private theorem isCompact_rays_off (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hfirst : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path}
    (hK : K ∈ carriers v L) : IsCompact (rays v L \ K) := by
  obtain ⟨hfin, hdisj, hcomp⟩ := finiteCarriers v hv hs L hL hfirst
  have h : rays v L \ K = ⋃₀ (carriers v L \ {K}) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨K', hK', hyK'⟩ := exists_carrier hy
      exact ⟨K', ⟨hK', fun h => hyK (mem_singleton_iff.1 h ▸ hyK')⟩, hyK'⟩
    · rintro ⟨K', ⟨hK', hne⟩, hyK'⟩
      exact ⟨carrier_subset hK' hyK',
        fun hyK => (hdisj hK' hK (fun h => hne h)).le_bot ⟨hyK', hyK⟩⟩
  rw [h]
  exact (hfin.subset sdiff_subset).isCompact_sUnion fun K' hK' => hcomp K' hK'.1

/-- A frame with two given first vectors. -/
private theorem exists_frame_two {e n : Point} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (ho : ⟪n, e⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Point, b 0 = e ∧ b 1 = n := by
  let f : Fin 3 → Point := ![e, n, 0]
  let s : Set (Fin 3) := {0, 1}
  have ho' : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact ho
  have hf : Orthonormal ℝ (s.domRestrict f) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rcases i with ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact he
      · exact hn
    · rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact ho'
      · exact ho
      · exact (hij rfl).elim
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Point = Fintype.card (Fin 3) by simp)
  exact ⟨b, hb 0 (Or.inl rfl), hb 1 (Or.inr rfl)⟩

/-- A triangle of points of the tetrahedron whose hull contains a vertex has this vertex as a
corner. -/
private theorem corner_of_vertex (hv : AffineIndependent ℝ v) {q : Triple} {b : Fin 4}
    (h1 : bary v b q.1 ≤ 1) (h2 : bary v b q.2.1 ≤ 1) (h3 : bary v b q.2.2 ≤ 1)
    (i1 : Inside v q.1) (i2 : Inside v q.2.1) (i3 : Inside v q.2.2)
    (h : v b ∈ contactSet q) : q.1 = v b ∨ q.2.1 = v b ∨ q.2.2 = v b := by
  have corner (p : Point) (hp : Inside v p) (h : bary v b p = 1) : p = v b := by
    refine eq_of_bary hv fun m => ?_
    have hs := bary_sum v p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), h] at hs
    have h0 : ∑ m ∈ Finset.univ.erase b, bary v m p = 0 := by linarith
    rw [bary_vertex v hv]
    split_ifs with hm
    · rw [hm, h]
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hp m).1 h0 m
        (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩)
  by_contra hc
  simp only [not_or] at hc
  have lt (p : Point) (hp : Inside v p) (hle : bary v b p ≤ 1) (hne : p ≠ v b) :
      bary v b p < 1 := hle.lt_of_ne fun h => hne (corner p hp h)
  have hconv : Convex ℝ {p : Point | bary v b p < 1} := by
    intro p hp p' hp' s t hs ht hst
    have e : s • p + t • p' - p = t • (p' - p) := by
      rw [show s = 1 - t by linarith]
      module
    have key : bary v b (s • p + t • p') = s * bary v b p + t * bary v b p' := by
      have k1 := bary_sub v b (s • p + t • p') p
      have k2 := bary_sub v b p' p
      rw [e, real_inner_smul_right, ← k2] at k1
      rw [show s = 1 - t by linarith] at k1 ⊢
      linear_combination k1
    change bary v b (s • p + t • p') < 1
    rw [key]
    change bary v b p < 1 at hp
    change bary v b p' < 1 at hp'
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_add, show t = 1 by linarith, one_mul]
      exact hp'
    · have := mul_lt_mul_of_pos_left hp h0
      have := mul_le_mul_of_nonneg_left hp'.le ht
      linarith
  have hsub : contactSet q ⊆ {p : Point | bary v b p < 1} := by
    refine convexHull_min ?_ hconv
    rintro p (rfl | rfl | rfl)
    exacts [lt _ i1 h1 hc.1, lt _ i2 h2 hc.2.1, lt _ i3 h3 hc.2.2]
  have h' : bary v b (v b) < 1 := hsub h
  rw [bary_vertex v hv, if_pos rfl] at h'
  exact lt_irrefl _ h'

/-- **The tight end sections at the apex of a band with one tie are read by the chain at the
apex.** For every small distance `ξ` before the vertex there are a base point at a distance at
most `ξ` from the vertex on the end member, a chain with a pole at this point, and tight flat
sections of the band at this point with all small radii. -/
theorem exists_apexTieSection (front : WedgeFrontPole) (regular : ModelsRegular)
    (comparison : LocalComparison) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (hshape : WaveShape v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (hL : 0 < L)
    (hfirst : firstActive v = (L : WithTop ℝ)) {N : ℕ}
    {rows : Fin N → PhysicalRow v hv L hL} (proper : ∀ i, ProperOwner (rows i))
    {K : Set Path} (hK : K ∈ carriers v L) {carried : Finset (Fin N)} {x : ℝ → Path} {width : ℝ}
    {endRow : Bool → Fin N} {middle : Option (Fin N)}
    (data : AltitudeStraightData rows K carried x width endRow middle)
    (ho : (rows (endRow false)).row.owner = .apex)
    (hz : areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key ≠ 0)
    (hsin : Real.sin (Real.pi * (Real.pi / (rows (endRow false)).row.key.angle)) ≠ 0)
    (hopt : Real.cos (Real.pi / (rows (endRow false)).row.key.angle *
        (areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key -
          (-1) * areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key)) =
      Real.cos (Real.pi * (Real.pi / (rows (endRow false)).row.key.angle)))
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) (hcomp : IsCompact (rays v L)) :
    ∃ (b c : Face) (e : Point ≃ᵃⁱ[ℝ] Point) (n : Point) (a : ℝ) (s : ℝ → ℝ) (T : ℝ)
      (nv : Point) (tA ξ₀ : ℝ),
      ApexGeometry v hv L hL (rows (endRow false)) b c e n a ∧ SmoothCosineBelow s T ∧ T < 1 ∧
      a ^ 2 < T ∧ IncomingWindow v x width false 0 nv tA ξ₀ ∧
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ξ₁ ≤ ξ₀ ∧ ∀ ξ ∈ Ioc 0 ξ₁, ∃ h ∈ Ioc 0 ξ, ∀ ε : ℝ, 0 < ε →
        ∃ (r : ℕ) (D : EndLink r) (y : Path) (bc : Dir → ℝ) (m : Dir → ℂ),
          y = timeShift (x 0) (tA - h) ∧ D.base = v b + h • n ∧ D.base = y 0 ∧
          D.frame 0 = -n ∧ D.frame 1 = nv ∧ D.firstDelay = h + h ∧ D.sign = -1 ∧
          D.first = (WaveModel.edgeProduct (rows (endRow false)).row.key.angle).modes e ∧
          D.dir = edgeDir e s
            (areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key) ∧
          D.shift = apexTieShift e s
            (areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key) ∧
          D.numer = -m ∧ D.plane = -poleHalf (-1) bc ∧ D.turn = faceMirror v b ∧
          ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball ![a, 0, 0] ε ∧ bc =ᶠ[𝓝 ![a, 0, 0]] 1 ∧
          (∀ d, poleCoord (-1) d ≠ 0 → m d =
            twoDensity (Real.pi / (rows (endRow false)).row.key.angle)
              (areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key)
              (areaFrozenAngle v L hL (rows (endRow false)).ρ (rows (endRow false)).row.key)
              bc d * (poleCoord (-1) d : ℂ)) ∧
          D.Fits L ∧ D.ReadsSections v L y B ∧
          ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∀ r₁ size : ℝ, 0 < r₁ → 0 < size →
            ∃ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ ∧
              EndSectionAt y nv r₀ r₁ size X P inner outer η₀ ∧ P.frame 0 = D.frame 0 ∧
              ∀ y' ∈ X.passing, ∃ t ∈ Icc 0 width, y' ∈ range (timeShift (x t)) := by
  obtain ⟨ia, hia⟩ : ∃ i, i = endRow false := ⟨_, rfl⟩
  rw [← hia] at ho hz hsin hopt ⊢
  have hw : 0 < width := data.band.width_pos
  have hKrays := carrier_subset hK
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  have hzero (y : Path) : timeShift y 0 = y :=
    ContinuousMap.ext fun u => by rw [timeShift_apply, add_zero]
  have hmem (s : ℝ) (hs : s ∈ Icc 0 width) (c : ℝ) : timeShift (x s) c ∈ K := by
    rw [data.union]
    exact mem_iUnion₂.2 ⟨s, hs, c, rfl⟩
  have hx0 : PeriodicRay v L (x 0) := by
    have h := hKrays (hmem 0 h0w 0)
    rwa [hzero] at h
  have hper : Function.Periodic (x 0) L := PeriodicRay.periodic hx0
  -- the vertex of the row
  have hsh := (rows ia).row.shape
  simp only [ho] at hsh
  obtain ⟨b, hb⟩ := apex_of_row (rows ia) hsh.2.1 hz fun hopen => by
    have := proper ia hopen hsh.1
    rw [ho] at this
    exact absurd this (by decide)
  have hb01 : b ≠ (rows ia).ρ 0 ∧ b ≠ (rows ia).ρ 1 := by
    have hfoot := hb.symm.trans (rows ia).cycle_contact
    have off (m : Face) (h2 : m ≠ 2) (h3 : m ≠ 3) : b ≠ (rows ia).ρ m := by
      intro h
      have h1 := congrArg (bary v ((rows ia).ρ m)) hfoot
      rw [mirrorFoot, bary_line hv, h, bary_vertex v hv, if_pos rfl,
        if_neg ((rows ia).ρ.injective.ne h2), if_neg ((rows ia).ρ.injective.ne h3)] at h1
      simp at h1
    exact ⟨off 0 (by decide) (by decide), off 1 (by decide) (by decide)⟩
  have hb23 : b = (rows ia).ρ 2 ∨ b = (rows ia).ρ 3 := by
    obtain ⟨m, rfl⟩ := (rows ia).ρ.surjective b
    have h0' : m ≠ 0 := fun h => hb01.1 (by rw [h])
    have h1' : m ≠ 1 := fun h => hb01.2 (by rw [h])
    have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  -- the end member passes through the vertex
  obtain ⟨c₀, hc₀⟩ : ∃ c, x 0 c = v b := by
    have hcar : PeriodicTrace.Carries v L (range (timeShift (x 0))) (rows ia).contact := by
      rw [hia]
      exact data.carries false
    obtain ⟨q, hq, hfeas, -, y, ⟨c, rfl⟩, t₀, t₁, t₂, -, -, -, e0, e1, e2⟩ := hcar
    have hmemb : v b ∈ contactSet q := by
      rw [hq, ← hb]
      exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    have le1 (p : Point) (hp : Inside v p) : bary v b p ≤ 1 := by
      have hs := bary_sum v p
      rw [← hs]
      exact Finset.single_le_sum (fun m _ => hp m) (Finset.mem_univ b)
    rcases corner_of_vertex hv (le1 _ hfeas.1) (le1 _ hfeas.2.1) (le1 _ hfeas.2.2.1) hfeas.1
      hfeas.2.1 hfeas.2.2.1 hmemb with h | h | h
    exacts [⟨t₀ + c, e0.trans h⟩, ⟨t₁ + c, e1.trans h⟩, ⟨t₂ + c, e2.trans h⟩]
  obtain ⟨Z, hZ⟩ : ∃ Z : Path, Z = timeShift (x 0) c₀ := ⟨_, rfl⟩
  have hZray : Z ∈ rays v L := hZ ▸ hKrays (hmem 0 h0w c₀)
  have Z0 : Z 0 = v b := by rw [hZ, timeShift_apply, zero_add, hc₀]
  obtain ⟨hprod, hL2⟩ :=
    productVertex_and_period_eq_of_le_firstActive hv hshape hL hfirst.ge hZray ⟨0, Z0⟩
  obtain ⟨c, e, n, a, hgeo⟩ := exists_apexGeometry (rows ia) hb23 hprod hL2 hz hZray Z0
  -- the points of the altitude
  obtain ⟨hn1, -, up, down⟩ := apex_arcs hv hL hL2 hZray Z0 hgeo.normal
  have hZper : Function.Periodic Z L := PeriodicRay.periodic hZray
  have hQ0 := (rows ia).row.key.Qpos
  have hinterior (t : ℝ) (ht : 0 < t) (m : Face) (hm : m ≠ b) : 0 < bary v m (v b + t • n) := by
    have hb0 (j : Face) (hj : j ≠ b) : bary v j (v b) = 0 := by rw [bary_vertex v hv, if_neg hj]
    have hcoords : e (v b + t • n) = azimuthParts
        (areaFrozenAngle v L hL (rows ia).ρ (rows ia).row.key)
        (t * (rows ia).row.key.Q) 0 (t * a) := by
      rw [hgeo.placement.apply, add_sub_cancel_left, map_smul, hgeo.coords]
      ext i
      fin_cases i <;> simp [azimuthParts] <;> ring
    have hβ : (rows ia).row.key.angle = dihedral v ((rows ia).ρ 0) ((rows ia).ρ 1) :=
      row_key_angle_eq_dihedral (rows ia)
    have haz := hgeo.azimuth
    have hπ := (rows ia).row.key.angleLt
    have htQ : 0 < t * (rows ia).row.key.Q := mul_pos ht hQ0
    obtain ⟨p0, p1⟩ := hgeo.placement.coords (hb0 _ hb01.1.symm) (hb0 _ hb01.2.symm)
      (v b + t • n)
    have hcover : m = (rows ia).ρ 0 ∨ m = (rows ia).ρ 1 ∨ m = c := by
      obtain ⟨j, rfl⟩ := (rows ia).ρ.surjective m
      rcases hgeo.faces with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp at hm ⊢
    rcases hcover with rfl | rfl | rfl
    · rw [p0, hcoords]
      refine mul_pos hgeo.placement.pos_i ?_
      have h1 : 0 < Real.sin (areaFrozenAngle v L hL (rows ia).ρ (rows ia).row.key) :=
        Real.sin_pos_of_pos_of_lt_pi haz.1 (haz.2.trans hπ)
      simpa [azimuthParts] using mul_pos htQ h1
    · rw [p1, hcoords, ← hβ]
      refine mul_pos hgeo.placement.pos_j ?_
      have h1 : 0 < Real.sin ((rows ia).row.key.angle -
          areaFrozenAngle v L hL (rows ia).ρ (rows ia).row.key) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr haz.2) (by linarith [haz.1])
      have h2 := mul_pos htQ h1
      rw [Real.sin_sub] at h2
      simp only [azimuthParts]
      norm_num
      linear_combination h2
    · rw [hgeo.cap, hcoords]
      refine mul_pos hgeo.capPos ?_
      simpa [azimuthParts] using mul_pos ht hgeo.axial
  -- the end member arrives at the vertex
  obtain ⟨nv, tA, ξ₀, hwin⟩ := data.incoming false
  have htA : x 0 tA = v b := by
    obtain ⟨i, j, hij, hi, hj⟩ := hwin.edge
    have hi' : bary v i (x 0 tA) = 0 := hi
    have hj' : bary v j (x 0 tA) = 0 := hj
    have e1 : x 0 tA = Z (toIcoMod hL 0 (tA - c₀)) := by
      have h1 : Z (tA - c₀) = x 0 tA := by rw [hZ, timeShift_apply, sub_add_cancel]
      rw [← h1, toIcoMod, hZper.sub_zsmul_eq]
    have hmem' := toIcoMod_mem_Ico hL 0 (tA - c₀)
    rw [zero_add] at hmem'
    rcases hmem'.1.eq_or_lt with h0 | h0
    · rw [e1, ← h0, Z0]
    obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ x 0 tA = v b + t • n := by
      rcases le_total (toIcoMod hL 0 (tA - c₀)) (L / 2) with h | h
      · exact ⟨_, h0, e1.trans (up _ ⟨h0.le, h⟩)⟩
      · exact ⟨_, sub_pos.mpr hmem'.2, e1.trans (down _ ⟨h, hmem'.2.le⟩)⟩
    rw [ht'] at hi' hj'
    by_cases h : i = b
    · exact absurd hj' (hinterior t ht j (h ▸ hij.symm)).ne'
    · exact absurd hi' (hinterior t ht i h).ne'
  obtain ⟨Y, hY⟩ : ∃ Y : Path, Y = timeShift (x 0) tA := ⟨_, rfl⟩
  have hYray : Y ∈ rays v L := hY ▸ hKrays (hmem 0 h0w tA)
  have Y0 : Y 0 = v b := by rw [hY, timeShift_apply, zero_add, htA]
  have hYper : Function.Periodic Y L := PeriodicRay.periodic hYray
  obtain ⟨-, -, upY, downY⟩ := apex_arcs hv hL hL2 hYray Y0 hgeo.normal
  -- the ray before and after the vertex
  have hYneg (t : ℝ) (ht : t ∈ Icc 0 (L / 2)) : Y (-t) = v b + t • n := by
    have h := downY (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_sub_cancel] at h
    rw [← h, show L - t = -t + L by ring, hYper]
  have hx0Y (t : ℝ) : x 0 t = Y (t - tA) := by rw [hY, timeShift_apply, sub_add_cancel]
  -- the chain
  have haT2 : a ^ 2 < 1 := by
    have h1 := hgeo.square
    have h2 := pow_pos hQ0 2
    linarith
  obtain ⟨T, haT, hT⟩ := exists_between haT2
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow ((sq_nonneg a).trans_lt haT) hT
  obtain ⟨x₀, hx₀, hchain⟩ := exists_apexTieReading front regular comparison forbidden
    (rows ia) hgeo hL2 hYray Y0 hsin hopt hiso hcomp hs hT haT B
  obtain ⟨ξ₁, hξ₁, hξ₁₀, hξ₁x, hξ₁L⟩ : ∃ z : ℝ, 0 < z ∧ z ≤ ξ₀ ∧ z ≤ x₀ ∧ z ≤ L / 4 :=
    ⟨min (min ξ₀ x₀) (L / 4), lt_min (lt_min hwin.pos hx₀) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  refine ⟨b, c, e, n, a, s, T, nv, tA, ξ₀, hgeo, hs, hT, haT, hwin, ξ₁, hξ₁, hξ₁₀,
    fun ξ hξ => ?_⟩
  -- the straight window before the vertex
  obtain ⟨τ', d₀, e₀, E'⟩ := hwin.exists_bandEnd hw ⟨hξ.1, hξ.2.trans hξ₁₀⟩
  obtain ⟨τ, hτ, hτ', hτξ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ' ∧ τ ≤ ξ :=
    ⟨min τ' ξ, lt_min E'.window_pos hξ.1, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨h, hh⟩ : ∃ z : ℝ, z = ξ - τ / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith [hξ.1]
  have hhξ : h ≤ ξ := by linarith
  have hbase : tA - ξ + τ / 2 = tA - h := by rw [hh]; ring
  obtain ⟨X₀, hX₀c, hX₀⟩ : ∃ X₀ : ℝ → Path, Continuous X₀ ∧ ∀ t ∈ Icc 0 width, X₀ t = x t := by
    refine ⟨IccExtend hw.le ((Icc 0 width).domRestrict x), ?_, fun t ht => ?_⟩
    · exact (continuousOn_iff_continuous_domRestrict.1 data.continuous).Icc_extend'
    · rw [IccExtend_of_mem hw.le _ ht]
      rfl
  have hd (t : ℝ) (ht : t ∈ Icc 0 d₀) : t ∈ Icc 0 width := ⟨ht.1, ht.2.trans E'.strip_le⟩
  have htime (t : ℝ) (ht : t ∈ Icc (tA - ξ) (tA - ξ + τ)) : t ∈ Icc (tA - ξ) (tA - ξ + τ') :=
    ⟨ht.1, ht.2.trans (by linarith)⟩
  have hsame (t : ℝ) (ht : t ∈ Icc 0 width) : directedFamily x 0 t = X₀ t := by
    change x t = X₀ t
    rw [hX₀ t ht]
  have E : BandEnd v X₀ width d₀ (tA - ξ) τ e₀ nv :=
    { strip_pos := E'.strip_pos
      strip_le := E'.strip_le
      window_pos := hτ
      unit_along := E'.unit_along
      unit_across := E'.unit_across
      orthogonal := E'.orthogonal
      straight := fun t ht u hu => by
        have h1 := E'.straight t ht u (htime u hu)
        simp only [Bool.false_eq_true, if_false] at h1
        rwa [hsame t (hd t ht), hsame 0 h0w] at h1
      inside := fun t ht u hu => by
        have h1 := E'.inside t ht u (htime u hu)
        simp only [Bool.false_eq_true, if_false] at h1
        rwa [hsame t (hd t ht)] at h1 }
  have hX00 : X₀ 0 = x 0 := hX₀ 0 h0w
  have hx0base (u : ℝ) (hu : u ∈ Icc (h - L / 2) h) : x 0 (tA - h + u) = v b + (h - u) • n := by
    rw [hx0Y, show tA - h + u - tA = -(h - u) by ring]
    exact hYneg _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hhL4 : h ≤ L / 4 := hhξ.trans (hξ.2.trans hξ₁L)
  have hhL : h ≤ L / 2 := by linarith
  -- the direction of the rays
  have he₀ : e₀ = -n := by
    have h1 := E.straight 0 ⟨le_rfl, E.strip_pos.le⟩ (tA - ξ + τ) ⟨by linarith, le_rfl⟩
    rw [zero_smul, add_zero, add_sub_cancel_left, hX00] at h1
    have h2 := hx0base 0 ⟨by linarith, hh0.le⟩
    have h3 := hx0base (τ / 2) ⟨by linarith, by linarith⟩
    have h4 := hx0base (-(τ / 2)) ⟨by
      have : ξ ≤ L / 4 := hξ.2.trans hξ₁L
      linarith, by linarith⟩
    rw [show tA - h + τ / 2 = tA - ξ + τ by rw [hh]; ring] at h3
    rw [show tA - h + -(τ / 2) = tA - ξ by rw [hh]; ring] at h4
    rw [h3, h4] at h1
    have h5 : τ • e₀ = τ • (-n) := by
      have h6 : τ • e₀ = v b + (h - τ / 2) • n - (v b + (h - -(τ / 2)) • n) := by
        rw [h1, add_sub_cancel_left]
      rw [h6]
      module
    exact smul_right_injective Point hτ.ne' h5
  have hon : ⟪nv, -n⟫ = 0 := he₀ ▸ E.orthogonal
  obtain ⟨o, o0, o1⟩ := exists_frame_two (e := -n) (by rw [norm_neg, hn1]) E.unit_across hon
  refine ⟨h, ⟨hh0, hhξ⟩, fun ε hε => ?_⟩
  obtain ⟨r, model, place, image, delay, center, O, bc, m, b1, b2, b3, m1, hO0, -, ⟨d, hOd⟩,
    hOx, hD⟩ := hchain h hh0 (hhξ.trans (hξ.2.trans hξ₁x)) ε hε
  obtain ⟨hfits, hreads⟩ := hD o
  -- the orbit of the chain is the end member
  have hOpath : O.path = timeShift (x 0) (tA - h) := by
    have h1 : Y (h + d) = v b := by
      have h2 := hOx
      rwa [hOd, timeShift_apply] at h2
    have h3 : toIcoMod hL 0 (h + d) = 0 := by
      have hmem' := toIcoMod_mem_Ico hL 0 (h + d)
      rw [zero_add] at hmem'
      have h4 : Y (toIcoMod hL 0 (h + d)) = v b := by rw [toIcoMod, hYper.sub_zsmul_eq, h1]
      by_contra hne
      have h0 : 0 < toIcoMod hL 0 (h + d) := hmem'.1.lt_of_ne' hne
      obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ v b = v b + t • n := by
        rcases le_total (toIcoMod hL 0 (h + d)) (L / 2) with h5 | h5
        · exact ⟨_, h0, h4.symm.trans (upY _ ⟨h0.le, h5⟩)⟩
        · exact ⟨_, sub_pos.mpr hmem'.2, h4.symm.trans (downY _ ⟨h5, hmem'.2.le⟩)⟩
      rcases smul_eq_zero.1 (left_eq_add.1 ht') with h5 | h5
      · exact ht.ne' h5
      · rw [h5, norm_zero] at hn1
        exact zero_ne_one hn1
    have h4 : h + d = toIcoDiv hL 0 (h + d) • L := by
      have h5 := toIcoMod_add_toIcoDiv_zsmul hL 0 (h + d)
      rw [h3, zero_add] at h5
      exact h5.symm
    refine ContinuousMap.ext fun u => ?_
    rw [hOd, timeShift_apply, timeShift_apply, hx0Y,
      show u + d = u + (tA - h) - tA + toIcoDiv hL 0 (h + d) • L by rw [← h4]; ring]
    exact hYper.zsmul _ _
  -- the sections
  have hrays (t : ℝ) (ht : t ∈ Icc 0 width) (c : ℝ) : timeShift (X₀ t) c ∈ rays v L := by
    rw [hX₀ t ht]
    exact hKrays (hmem t ht c)
  have hrest := isCompact_rays_off hv hshape hL hfirst.symm.le hK
  have hcover : ∀ y ∈ rays v L, y ∈ rays v L \ K ∨
      ∃ t ∈ Icc 0 width, ∃ c, y = timeShift (X₀ t) c := by
    intro y hy
    by_cases hyK : y ∈ K
    swap
    · exact Or.inl ⟨hy, hyK⟩
    rw [data.union] at hyK
    obtain ⟨t, ht, c, rfl⟩ := mem_iUnion₂.1 hyK
    exact Or.inr ⟨t, ht, c, by rw [hX₀ t ht]⟩
  have hdisj : ∀ y ∈ rays v L \ K, ∀ t ∈ Icc 0 width, ∀ c, y ≠ timeShift (X₀ t) c := by
    intro y hy t ht c h'
    refine hy.2 ?_
    rw [h', hX₀ t ht]
    exact hmem t ht c
  obtain ⟨r₀, hr₀, hsec⟩ := exists_tight_endSection (z := X₀) hX₀c E hL (R := rays v L \ K) hrest
    sdiff_subset hcover hdisj hrays
    (fun t ht u hu h' => by
      rw [hX₀ t ht, hX₀ u hu] at h'
      exact data.injective t ht u hu h')
    (fun t ht c h' => by
      rw [hX₀ t ht] at h'
      exact data.primitive t ht c h')
  have hyO : timeShift (X₀ 0) (tA - ξ + τ / 2) = O.path := by rw [hX00, hbase, hOpath]
  refine ⟨r, _, O.path, bc, m, hOpath, rfl, hO0.symm, o0, o1, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, b1, b2, b3, m1, hfits, hreads, r₀, hr₀,
    fun r hr r₁ size hr₁ hsize => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, hℓh⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ 2 * ℓ ≤ h := by
    refine ⟨min (size / 2) (h / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    linarith [min_le_right (size / 2) (h / 2)]
  obtain ⟨X, P, inner, outer, η₀, hP, ho', _, hPo, hP0, hP1, hs0, hs1, hpass, hη₀, hflat⟩ :=
    hsec r₁ hr₁ ℓ hℓ
  obtain ⟨hf, htight⟩ := hflat η₀ ⟨hη₀, le_rfl⟩
  rw [hyO] at htight
  have hPbase : P.origin = v b + h • n := by
    rw [hPo, hX00, hbase]
    have h1 := hx0base 0 ⟨by linarith, hh0.le⟩
    rwa [add_zero, sub_zero] at h1
  refine ⟨X, P, inner, outer, η₀, hη₀,
    { flat := hf
      profile := hP
      small := ho'.trans hℓs
      origin := hPbase.trans hO0.symm
      across := hP1
      step := ⟨ℓ, hℓ, hℓs, fun u hu => hs0 u (by linarith), hs1, fun u hu => ?_⟩
      tight := ⟨htight.near, fun y' hy' hc =>
        htight.full y' hy' fun t ht => (hc t ht).trans hr.2⟩ },
    ?_, fun y' hy' => ?_⟩
  · rw [hOpath, timeShift_apply, hPbase, hP0, he₀, add_comm u,
      hx0base u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    module
  · rw [hP0, he₀]
    exact o0.symm
  · obtain ⟨t, ht, c, hc⟩ := hpass y' hy'
    exact ⟨t, ht, c, by rw [← hX₀ t ht]; exact hc⟩

end HearingTetrahedra.Wave.RowEvaluation
