import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieMatch
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndReading
import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieSection
import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieAcross
import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieAngles
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndTriangle
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem
import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.WedgeFrontPole.FrontPoleTheorem

/-!
# The chain at the apex end of an altitude band with one tie

The end member at the vertex arrives along the altitude. At every small distance before the
vertex the chain with the product model of the cap reads the tight sections, its value at the
base point is `endSum`, and the delay reads this value as the glide profile and the whole circle
of the apex row.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- Two orthogonal unit vectors are the first two vectors of a frame. -/
private theorem exists_frame_first {e n : Point} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (ho : ⟪n, e⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Point, b 0 = e := by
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
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (Or.inl rfl)⟩

/-- **The chain at the apex end of a band with one tie.** -/
theorem altitudeApexEndChain : AltitudeApexEndChain := by
  intro v hv hs B L hL hfirst n rows census proper K hK carried x width endRow data ho
  obtain ⟨hiso, hcomp⟩ := isolatedPeriod_and_isCompact_rays hv hs hL hfirst
  obtain ⟨R, hR⟩ : ∃ R, R = rows (endRow false) := ⟨_, rfl⟩
  obtain ⟨hz, hsin, hopt⟩ := apexBand_angles hv hs hL hfirst proper hK data (hR ▸ ho)
  have front : WedgeFrontPole := HearingTetrahedra.Wave.WedgeFrontPole.wedgeFrontPole
  have regular : ModelsRegular := modelsRegular_of_wedge LocalModel.wedgeModesRegular
  have comparison : LocalComparison := LocalModel.localComparison
  obtain ⟨b, c, e, n₀, a, s, T, nv, tA, ξ₀, hgeo, hsm, hT, haT, hwin, ξ₁, hξ₁, hξ₁₀, hsec⟩ :=
    exists_apexTieSection front regular comparison ForbiddenTrace.forbiddenTrace hv hs B hL hfirst proper hK data
      ho hz hsin hopt hiso hcomp
  rw [← hR] at ho hgeo hsin hopt ⊢
  have hw : 0 < width := data.band.width_pos
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  have hx0 : x 0 ∈ rays v L := data.directed.rays_mem 0 0 h0w
  -- the end member arrives at the vertex along the altitude
  have hpt : ∀ ξ ∈ Ioc 0 ξ₁, ∃ h ∈ Ioc 0 ξ, x 0 (tA - h) = v b + h • n₀ := by
    intro ξ hξ
    obtain ⟨h, hh, H⟩ := hsec ξ hξ
    obtain ⟨r, D, y, bc, m, hy, hbase, hbase0, -⟩ := H 1 one_pos
    refine ⟨h, hh, ?_⟩
    rw [hbase, hy, timeShift_apply, zero_add] at hbase0
    exact hbase0.symm
  obtain ⟨e₁, -, -, hline⟩ := hwin.line
  have line (t : ℝ) (ht : t ∈ Icc (tA - ξ₀) tA) : x 0 t = x 0 tA + (t - tA) • e₁ := hline t ht
  obtain ⟨h₁, hh₁, p₁⟩ := hpt ξ₁ ⟨hξ₁, le_rfl⟩
  have hh₁0 : h₁ ≤ ξ₀ := hh₁.2.trans hξ₁₀
  obtain ⟨h₂, hh₂, p₂⟩ := hpt (h₁ / 2) ⟨half_pos hh₁.1, by linarith [hh₁.1, hh₁.2]⟩
  have q₁ := line (tA - h₁) ⟨by linarith, by linarith [hh₁.1]⟩
  have q₂ := line (tA - h₂) ⟨by linarith [hh₂.2, hh₁.1], by linarith [hh₂.1]⟩
  rw [p₁, sub_sub_cancel_left] at q₁
  rw [p₂, sub_sub_cancel_left] at q₂
  have he₁ : e₁ = -n₀ := by
    have h3 : (h₁ - h₂) • e₁ = (h₁ - h₂) • (-n₀) := by
      have h4 : (h₁ - h₂) • e₁ = (x 0 tA + -h₂ • e₁) - (x 0 tA + -h₁ • e₁) := by module
      rw [h4, ← q₁, ← q₂]
      module
    exact smul_right_injective Point (by linarith [hh₂.2, hh₁.1] : h₁ - h₂ ≠ 0) h3
  have htA : x 0 tA = v b := by
    rw [he₁] at q₁
    have h3 : x 0 tA + -h₁ • -n₀ = x 0 tA + h₁ • n₀ := by module
    rw [h3] at q₁
    exact (add_right_cancel q₁).symm
  have hback (t : ℝ) (ht : t ∈ Icc (tA - ξ₀) tA) : x 0 t = v b + (tA - t) • n₀ := by
    rw [line t ht, htA, he₁]
    module
  obtain ⟨Y, hY⟩ : ∃ Y : Path, Y = timeShift (x 0) tA := ⟨_, rfl⟩
  have hYray : Y ∈ rays v L := by
    have h : shiftPath (x 0) tA ∈ rays v L := periodicRay_shiftPath hx0 _
    have h' : shiftPath (x 0) tA = Y := by
      rw [hY]
      refine ContinuousMap.ext fun u => ?_
      rw [shiftPath_apply, timeShift_apply]
    rwa [h'] at h
  have Y0 : Y 0 = v b := by rw [hY, timeShift_apply, zero_add, htA]
  have hYper : Function.Periodic Y L := PeriodicRay.periodic hYray
  obtain ⟨-, hL2⟩ :=
    productVertex_and_period_eq_of_le_firstActive hv hs hL hfirst.ge hYray ⟨0, Y0⟩
  have across := apexTie_across hv data (endRow false) (hR ▸ hgeo) hL2 hwin hξ₁ hpt
  rw [← hR] at across
  obtain ⟨hn1, -, up, down⟩ := apex_arcs hv hL hL2 hYray Y0 hgeo.normal
  obtain ⟨x₀, hx₀, hchain⟩ := exists_apexTieLink front regular R hgeo hL2 hYray Y0 hsin hopt hsm
    hT haT
  refine ⟨nv, tA, ξ₀, min (min ξ₀ x₀) (L / 4), hwin,
    lt_min (lt_min hwin.pos hx₀) (by positivity), fun h hh ea hea horth hstraight => ?_⟩
  have hh0 : 0 < h := hh.1
  have hhξ : h ≤ ξ₀ := hh.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhx : h ≤ x₀ := hh.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhL : h ≤ L / 4 := hh.2.trans (min_le_right _ _)
  have hend : endParam width false = 0 := rfl
  rw [hend] at hstraight ⊢
  obtain ⟨y, hy⟩ : ∃ y : Path, y = timeShift (x 0) (tA - h) := ⟨_, rfl⟩
  rw [← hy] at hstraight ⊢
  have hyY (u : ℝ) : y u = Y (u - h) := by
    rw [hy, hY, timeShift_apply, timeShift_apply]
    congr 1
    ring
  have hx0y (u : ℝ) : y u = x 0 (u + (tA - h)) := by rw [hy, timeShift_apply]
  have hy0 : y 0 = v b + h • n₀ := by
    rw [hx0y, zero_add, hback (tA - h) ⟨by linarith, by linarith⟩, sub_sub_cancel]
  have hyh : y h = v b := by rw [hyY, sub_self, Y0]
  -- the direction of the rays
  have hea' : ea = -n₀ := by
    have h1 := hstraight h ⟨by linarith [hwin.pos], le_rfl⟩
    rw [hyh, hy0] at h1
    have h2 : h • ea = h • (-n₀) := by
      have h3 : h • ea = -(h • n₀) := by linear_combination (norm := module) -h1
      rw [h3]
      module
    exact smul_right_injective Point hh0.ne' h2
  obtain ⟨o, o0⟩ := exists_frame_first hea hwin.unit horth
  -- the frame of the two mirrors
  have hQ0 := R.row.key.Qpos
  have hsq : a ^ 2 + R.row.key.Q ^ 2 = 1 := hgeo.square
  have hc : MirrorConstants a R.row.key.Q 0 R.row.key.Q := ⟨hQ0, hQ0, by ring, hsq⟩
  obtain ⟨oM, p₀, hframe, hp₀, hoM0⟩ := hgeo.exists_frame hL2 hYray Y0 h
  obtain ⟨δ, hδ⟩ : ∃ z, z = areaFrozenAngle v L hL R.ρ R.row.key := ⟨_, rfl⟩
  rw [← hδ] at hframe
  obtain ⟨ε₀, hε₀, value⟩ := apexTieBaseValue (mirrorBaseValue mirrorEndChart) hc hframe hL hsm
    hT haT
  -- the data of the row
  have hsh := R.row.shape
  simp only [ho] at hsh
  have hskew : R.row.key.skew = 1 := hsh.2.1
  have hchart := R.frozen_chart
  have hnu : R.row.key.nu = Real.pi / R.row.key.angle := rfl
  have hsin' : Real.sin (Real.pi * R.row.key.nu) ≠ 0 := hnu ▸ hsin
  have hcos : Real.cos (R.row.key.nu * (δ + δ)) = Real.cos (Real.pi * R.row.key.nu) := by
    rw [hnu, hδ]
    rwa [neg_one_mul, sub_neg_eq_add] at hopt
  have hchart' : |δ| < Real.pi / 2 := hδ ▸ hchart
  have hden : R.row.key.den (Real.tan δ) = 0 := by
    rw [Key.den, Real.arctan_tan (abs_lt.mp hchart').1 (abs_lt.mp hchart').2, sub_eq_zero,
      ← hcos]
    congr 1
    ring
  have hpole : R.row.fixed.isPole := by
    have hden' := hden
    rw [hδ] at hden'
    rw [R.frozen_computed, areaFrozen, frozenOfAngle, dif_pos hden']
    trivial
  have hw1 : R.row.owner.amplitude = 1 := by
    rw [ho]
    norm_num [Slot.amplitude]
  obtain ⟨δ₀, hδ₀, circle⟩ := exists_apexTie_value_reading hw1 hskew hpole hL (φ := δ) (a := a)
    hsq hchart' hden hsin'
  -- the cutoff and the chain
  obtain ⟨r, model, place, image, delay, center, O, bc, m, hbc, hbs, hb1, hm, hfits, -, hpath,
    hkind, hO0, hOdir, hOmarks, ⟨d, hOd⟩, hOx, hmodels, hplace⟩ :=
    hchain h hh0 hhx (min ε₀ 1) (lt_min hε₀ one_pos)
  have fits := hfits o
  have fits' := hfits (endFrame oM)
  have hvalid (j : Fin (r + 1)) : (model j).Valid := by
    rcases hkind j with h' | h' <;> rw [h'] <;> trivial
  have reads := fits.readsSections hv comparison regular ForbiddenTrace.forbiddenTrace
    (W₀ := .edgeProduct R.row.key.angle) ⟨R.row.key.anglePos, R.row.key.angleLt⟩ hvalid
    (e₀ := e) rfl hmodels hiso hcomp hO0 hOmarks hplace B
  rw [← hδ] at fits reads fits' hm
  obtain ⟨D, hD⟩ : ∃ D : EndLink r, D = EndLink.mk (r := r)
      ((WaveModel.edgeProduct R.row.key.angle).modes e) (h + h) model place image delay center
      (v b + h • n₀) o (-1) (edgeDir e s δ) (apexTieShift e s δ) (-m) (-poleHalf (-1) bc)
      (faceMirror v b) := ⟨_, rfl⟩
  rw [← hD] at fits reads
  -- the orbit of the chain is the end member
  have hOpath : O.path = y := by
    have h1 : Y (h + d) = v b := by
      have h2 := hOx
      rwa [hOd, timeShift_apply] at h2
    have h3 : toIcoMod hL 0 (h + d) = 0 := by
      have hmem' := toIcoMod_mem_Ico hL 0 (h + d)
      rw [zero_add] at hmem'
      have h4 : Y (toIcoMod hL 0 (h + d)) = v b := by rw [toIcoMod, hYper.sub_zsmul_eq, h1]
      by_contra hne
      have h0 : 0 < toIcoMod hL 0 (h + d) := hmem'.1.lt_of_ne' hne
      obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ v b = v b + t • n₀ := by
        rcases le_total (toIcoMod hL 0 (h + d)) (L / 2) with h5 | h5
        · exact ⟨_, h0, h4.symm.trans (up _ ⟨h0.le, h5⟩)⟩
        · exact ⟨_, sub_pos.mpr hmem'.2, h4.symm.trans (down _ ⟨h5, hmem'.2.le⟩)⟩
      rcases smul_eq_zero.1 (left_eq_add.1 ht') with h5 | h5
      · exact ht.ne' h5
      · rw [h5, norm_zero] at hn1
        exact zero_ne_one hn1
    have h4 : h + d = toIcoDiv hL 0 (h + d) • L := by
      have h5 := toIcoMod_add_toIcoDiv_zsmul hL 0 (h + d)
      rw [h3, zero_add] at h5
      exact h5.symm
    refine ContinuousMap.ext fun u => ?_
    rw [hOd, timeShift_apply, hyY,
      show u + d = u - h + toIcoDiv hL 0 (h + d) • L by rw [← h4]; ring]
    exact hYper.zsmul _ _
  rw [hOpath] at reads hO0
  rw [← hnu] at hm
  have hbs0 := hbs.trans (Metric.ball_subset_ball (min_le_left ε₀ 1))
  have hbs1 := hbs.trans (Metric.ball_subset_ball (min_le_right ε₀ 1))
  have hnumS : ContDiff ℝ ∞ m := by
    have h1 : ContDiff ℝ ∞ (-m) := fits'.numer_smooth
    simpa using h1.neg
  have hplaneS : ContDiff ℝ ∞ (poleHalf (-1) bc) := by
    have h1 : ContDiff ℝ ∞ (-poleHalf (-1) bc) := fits'.plane_smooth
    simpa using h1.neg
  have hsupm : tsupport m ⊆ Metric.ball ![a, 0, 0] (R.row.key.Q / R.row.key.Q) := by
    rw [div_self hQ0.ne']
    exact (tsupport_numer hnumS.continuous hm).trans hbs1
  have hsupb : tsupport bc ⊆ Metric.ball ![a, 0, 0] (R.row.key.Q / R.row.key.Q) := by
    rwa [div_self hQ0.ne']
  obtain ⟨A1, A2⟩ := hc.endFirst_facts hnumS le_rfl hsupm
  refine ⟨r, D, fun M => endSum L a R.row.key.Q 0 R.row.key.Q m (poleHalf (-1) bc) M,
    by rw [hD, hy0], by rw [hD]; exact o0, reads, fun M => ?_,
    ⟨δ₀, hδ₀, fun χ hχ M ρ ε hρ => circle χ hχ bc m hnumS hplaneS hbs1 hb1 hm M ρ ε hρ⟩,
    fun R₀ hR₀ => ?_⟩
  · have hBfacts := hc.endPlane_facts (bc := bc) hplaneS le_rfl hsupb
      ((M / (2 * Real.pi) : ℝ) : ℂ)
    exact endSum_growth L
      (A1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_unit A2))
      (hBfacts.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_unit hBfacts.2))
  have hbase : v b + h • n₀ = p₀ := hp₀.symm
  obtain ⟨D', hD'⟩ : ∃ D' : EndLink r, D' = EndLink.mk (r := r)
      ((WaveModel.edgeProduct R.row.key.angle).modes e) (h + h) model place image delay center
      (v b + h • n₀) (endFrame oM) (-1) (edgeDir e s δ) (apexTieShift e s δ) (-m)
      (-poleHalf (-1) bc) (faceMirror v b) := ⟨_, rfl⟩
  rw [← hD'] at fits'
  have hbase : D'.base = p₀ := by rw [hD', hp₀]
  have hDbase : D.base = D'.base := by rw [hD, hD']
  obtain ⟨b₀, b₁, rb, size, c1, c2, hrb, hsize, c3, base⟩ := value r D' bc m hbase (by rw [hD'])
    (by rw [hD']) (by rw [hD']) (by rw [hD']) (by rw [hD']) (by rw [hD']) (by rw [hD']) fits'
    (by rw [hD']; exact hpath) hbs0 hb1 R.row.key.nu
    (div_pos Real.pi_pos R.row.key.anglePos).ne' hsin' hcos hm R₀ hR₀
  rw [← hDbase] at c1 c2 c3
  refine ⟨b₀, b₁, rb, size, c1, c2, hrb, hsize, c3,
    fun X P inner outer η₀ r₀ r₁ hη₀ E hP0 => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, st0, st1, -⟩ := E.step
  have hf1 : endFrame oM 1 = oM 2 := by
    rw [endFrame, OrthonormalBasis.reindex_apply]
    rfl
  have hf0 : endFrame oM 0 = oM 0 := by
    rw [endFrame, OrthonormalBasis.reindex_apply]
    rfl
  have horigin : P.origin = D'.base := by rw [hD', E.origin, hy0]
  have hacross : P.frame 1 = D'.frame 1 ∨ P.frame 1 = -D'.frame 1 := by
    have h2 : D'.frame 1 = oM 2 := by rw [hD']; exact hf1
    rw [h2, apex_frame_two hQ0.ne' hframe, neg_neg, E.across]
    rw [← hδ] at across
    exact across.symm
  obtain ⟨η₁, hη₁, bv⟩ := base P inner outer E.flat.smooth_step E.flat.smooth_profile
    E.flat.compact_profile E.profile E.small horigin hacross ⟨ℓ, hℓ, hℓs, st0, st1⟩
  refine ⟨η₁, hη₁, fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := bv N
  refine ⟨C, hC, fun κ hκ hb hsup k hk => ?_⟩
  have h2 := h1 κ hκ hb hsup k hk
  have hD0 : endFrame oM 0 = o 0 := by rw [hf0, hoM0, o0, hea']
  have e1 : D'.frame 0 = D.frame 0 := by
    rw [hD, hD']
    exact hD0
  have e2 : D'.arrived = D.arrived := by
    rw [hD, hD']
    rfl
  rw [e1, e2, ← hDbase] at h2
  exact h2

end HearingTetrahedra.Wave.RowEvaluation
