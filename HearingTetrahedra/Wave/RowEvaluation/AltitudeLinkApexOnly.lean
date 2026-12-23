import HearingTetrahedra.Inverse.EqualMultiplicityRow
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkApexFits
import HearingTetrahedra.Wave.RowEvaluation.AltitudeRowAssembly
import HearingTetrahedra.Wave.RowEvaluation.RetracedCarrier

/-!
# The altitude carrier without a tie

If the vertex row is the only row on an altitude carrier, then the carrier has no tie. The frozen
angle of the row is not a pole, because a pole at the vertex row forces a tie. So the apex chain
exists and its one directed orbit covers the carrier.
-/

noncomputable section

open Set WithLp
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.AreaNormals HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Inverse
open HearingTetrahedra.FirstActive ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover ProductChart

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The algebra of a pole at the vertex row. -/
private theorem tie_of_sine {p q X Q : ℝ} (hp : 0 < p) (hq : 0 < q) (hQ : 0 < Q) (hX : 0 < X)
    (hXpq : X < p * q) (hsq : Q ^ 2 = p ^ 2 + q ^ 2 - 2 * X)
    (h : (p - q * (X / (p * q))) / Q = X / (p * q)) : p ^ 2 = 2 * X := by
  have h1 : (p ^ 2 - X) * q = X * Q := by
    field_simp at h
    linear_combination h
  have h2 : (p ^ 2 - 2 * X) * ((p * q) ^ 2 - X ^ 2) = 0 := by
    linear_combination ((p ^ 2 - X) * q + X * Q) * h1 + X ^ 2 * hsq
  have h3 : 0 < (p * q) ^ 2 - X ^ 2 := by
    have := pow_lt_pow_left₀ hXpq hX.le two_ne_zero
    linarith
  have := (mul_eq_zero.mp h2).resolve_right h3.ne'
  linarith

/-- **A pole at the vertex row forces a tie.** Here `g` is the gradient of the barycentric
coordinate in the units in which the length is two. -/
private theorem tie_of_pole (R : PhysicalRow v hv L hL) (ho : R.row.owner = .apex)
    (haz : areaFrozenAngle v L hL R.ρ R.row.key ∈ Ioo 0 R.row.key.angle)
    (hpole : R.row.key.den (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) = 0)
    (g : Face → Point) (hg : ∀ m, g m = (L / 2) • grad v m) :
    ‖g (R.ρ 0)‖ ^ 2 = 2 * -⟪g (R.ρ 0), g (R.ρ 1)⟫ ∧ 0 < -⟪g (R.ρ 0), g (R.ρ 1)⟫ := by
  have hshape := R.row.shape
  simp only [ho] at hshape
  obtain ⟨-, -, hlo, hhi⟩ := hshape
  have hL2 : (0 : ℝ) < L / 2 := by positivity
  have hpos (m : Face) : 0 < ‖g m‖ := by
    rw [hg, norm_smul, Real.norm_of_nonneg hL2.le]
    exact mul_pos hL2 (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m))
  have hw := affineIndependent_periodVertices hv L hL
  have hgw (m : Face) : grad (periodVertices v L hL) m = g m := by
    have h2 : (0 : ℝ) < 2 / L := div_pos two_pos hL
    have hd : periodVertices v L hL = CumulativeOrders.dilate (2 / L) v := rfl
    rw [hd, grad_dilate h2, inv_div, hg]
  have hsum : g (R.ρ 0) + g (R.ρ 1) = -(g (R.ρ 2) + g (R.ρ 3)) := by
    have h1 : ∑ m, g (R.ρ m) = 0 := by
      rw [Equiv.sum_comp R.ρ g]
      simp only [hg, ← Finset.smul_sum, grad_sum v, smul_zero]
    rw [Fin.sum_univ_four] at h1
    rw [eq_neg_iff_add_eq_zero, ← h1]
    abel
  have hQ : R.row.key.Q = ‖g (R.ρ 0) + g (R.ρ 1)‖ := by
    rw [row_key_Q, len_eq_norm, toLp_add, toLp_baryNormal _ hw, toLp_baryNormal _ hw, hsum,
      hgw, hgw, neg_add]
  have hcos : Real.cos R.row.key.angle =
      -⟪g (R.ρ 0), g (R.ρ 1)⟫ / (‖g (R.ρ 0)‖ * ‖g (R.ρ 1)‖) := by
    rw [row_key_angle_eq_dihedral, cos_dihedral_grad hv, hg, hg, real_inner_smul_left,
      real_inner_smul_right, norm_smul, norm_smul, Real.norm_of_nonneg hL2.le]
    field_simp
  have hcpos : 0 < Real.cos R.row.key.angle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩
  have hc1 : Real.cos R.row.key.angle < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hhi.le
      (by linarith [Real.pi_pos] : (0 : ℝ) < R.row.key.angle)
    simpa using this
  have hsin : Real.sin (areaFrozenAngle v L hL R.ρ R.row.key) =
      (‖g (R.ρ 0)‖ - ‖g (R.ρ 1)‖ * Real.cos R.row.key.angle) / R.row.key.Q := by
    have hchart := abs_lt.mp R.frozen_chart
    have harea (m : Face) : faceArea (periodVertices v L hL) m =
        3 * HearingTetrahedra.TetraGram.volume (periodVertices v L hL) * ‖g m‖ := by
      have hs := signedContent_ne_zero _ hw
      rw [← hgw, grad, norm_smul, norm_inv, Real.norm_eq_abs, faceArea,
        HearingTetrahedra.TetraGram.volume]
      field_simp
      ring
    have hV : 0 < HearingTetrahedra.TetraGram.volume (periodVertices v L hL) :=
      div_pos (abs_pos.mpr (signedContent_ne_zero _ hw)) (by norm_num)
    unfold areaFrozenAngle at hchart ⊢
    rw [Real.sin_arcsin (Real.neg_pi_div_two_lt_arcsin.mp hchart.1).le
      (Real.arcsin_lt_pi_div_two.mp hchart.2).le, harea, harea]
    have := R.row.key.Qpos
    field_simp
  have hangle : areaFrozenAngle v L hL R.ρ R.row.key = Real.pi / 2 - R.row.key.angle := by
    have hchart := abs_lt.mp R.frozen_chart
    have hhalf := R.frozen_le_half
    have hγ := R.row.key.anglePos
    rw [Key.den, Real.arctan_tan hchart.1 hchart.2, sub_eq_zero] at hpole
    obtain ⟨n, hn⟩ := Real.cos_eq_cos_iff.mp hpole
    rw [Key.nu] at hn
    have hδ := haz.1
    generalize areaFrozenAngle v L hL R.ρ R.row.key = δ at hδ hhalf hn ⊢
    have hπ := Real.pi_pos
    have hne := hγ.ne'
    have solve : ∀ z : ℝ, Real.pi * (Real.pi / R.row.key.angle) =
        z * R.row.key.angle * (Real.pi / R.row.key.angle) → Real.pi = z * R.row.key.angle :=
      fun z h => mul_right_cancel₀ (div_pos hπ hγ).ne' h
    rcases hn with hn | hn
    · have h1 : Real.pi = 2 * n * R.row.key.angle + 2 * δ := by
        have := solve (2 * n + 2 * δ / R.row.key.angle) (by
          rw [hn]
          field_simp)
        rw [this]
        field_simp
      have hlt : (n : ℝ) < 2 := by nlinarith
      have hgt : (0 : ℝ) < n := by nlinarith
      have h2 : n = 1 := by
        have h3 : n < 2 := by exact_mod_cast hlt
        have h4 : 0 < n := by exact_mod_cast hgt
        omega
      rw [h2, Int.cast_one] at h1
      linarith
    · exfalso
      have h1 : Real.pi = 2 * n * R.row.key.angle - 2 * δ := by
        have := solve (2 * n - 2 * δ / R.row.key.angle) (by
          rw [hn]
          field_simp)
        rw [this]
        field_simp
      have hlt : (n : ℝ) < 2 := by nlinarith
      have hgt : (1 : ℝ) < n := by nlinarith
      have h3 : n < 2 := by exact_mod_cast hlt
      have h4 : 1 < n := by exact_mod_cast hgt
      omega
  have h := tie_of_sine (hpos (R.ρ 0)) (hpos (R.ρ 1)) R.row.key.Qpos
    (X := -⟪g (R.ρ 0), g (R.ρ 1)⟫) ?_ ?_ ?_ ?_
  · refine ⟨h, ?_⟩
    have := mul_pos (hpos (R.ρ 0)) (hpos (R.ρ 1))
    rw [hcos] at hcpos
    exact (div_pos_iff_of_pos_right this).mp hcpos
  · have := mul_pos (hpos (R.ρ 0)) (hpos (R.ρ 1))
    rw [hcos] at hcpos
    exact (div_pos_iff_of_pos_right this).mp hcpos
  · have := mul_pos (hpos (R.ρ 0)) (hpos (R.ρ 1))
    rwa [hcos, div_lt_one this] at hc1
  · rw [hQ, norm_add_sq_real]
    ring
  · rw [← hcos, ← hsin, hangle, Real.sin_pi_div_two_sub]

/-- **The geometry of the apex ray alone.** -/
theorem apexOnlyGeometry : ApexOnlyGeometry := by
  intro v hv hs L hL hfirst n rows census proper K hK a hcar ho halt
  have carries : PeriodicTrace.Carries v L K (rows a).contact := (hcar a).mp rfl
  obtain ⟨A, G, hA, hKG, -⟩ :=
    altitude_carrier hv hs hL hfirst (rows a) (proper a) halt hK carries
  have hcs := A.scale_pos
  -- there is no tie
  have noTie {r : ℝ} (hr : Occurs A G r) (h0 : r ≠ 0) : False := by
    obtain ⟨i, h1, h2⟩ := exists_row_of_occurs A G hv hL hA hfirst census hKG hr
    obtain rfl := (hcar i).mpr h2
    obtain ⟨h3, -⟩ := (row_of_onSegment A G (rows i) hA hr h1).2 h0
    rcases h3 with h3 | h3 <;> rw [ho] at h3 <;> exact absurd h3 (by decide)
  have hk : ¬ sqK G = 2 * pairing G := fun h =>
    noTie ⟨Or.inr (Or.inl ⟨rfl, h⟩), fun c => absurd c one_ne_zero⟩ one_ne_zero
  have hj : ¬ sqJ G = 2 * pairing G := fun h =>
    noTie (r := -1) ⟨Or.inr (Or.inr ⟨rfl, h⟩), fun c => absurd c (by norm_num)⟩ (by norm_num)
  have hparams (p : ℝ) (hp : p ∈ params G) : p = 0 := by
    rcases hp with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, absurd h hk, absurd h hj]
  have h0 : (0 : ℝ) ∈ params G := Or.inl rfl
  set Z := altitudePath A G 0 with hZ
  -- the carrier is one orbit
  have hfamily (d : ℝ) : timeShift Z d ∈ K := by
    rw [hKG]
    refine ⟨-(A.scale * d), 0, h0, ContinuousMap.ext fun t => ?_⟩
    rw [shiftPath_apply, scalePath_apply, timeShift_apply, hZ, altitudePath_apply, smul_smul,
      mul_inv_cancel₀ hcs.ne', one_smul, mul_add, mul_div_cancel₀ _ hcs.ne',
      neg_add_cancel_right]
  have horbit : K = range (timeShift Z) := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · rw [hKG] at hy
      obtain ⟨d, p, hp, h⟩ := hy
      obtain rfl := hparams p hp
      refine ⟨-(d / A.scale), ContinuousMap.ext fun t => ?_⟩
      have h1 := congrArg (fun z : Path => z (A.scale * t - d)) h
      simp only [shiftPath_apply, scalePath_apply, sub_add_cancel,
        mul_div_cancel_left₀ _ hcs.ne'] at h1
      rw [timeShift_apply, hZ, altitudePath_apply, mul_add, mul_neg, mul_div_cancel₀ _ hcs.ne',
        ← sub_eq_add_neg, ← h1, smul_smul, inv_mul_cancel₀ hcs.ne', one_smul]
    · rintro _ ⟨d, rfl⟩
      exact hfamily d
  -- the vertex of the row
  have hshape := (rows a).row.shape
  simp only [ho] at hshape
  have hz : areaFrozenAngle v L hL (rows a).ρ (rows a).row.key ≠ 0 := by
    rcases halt with ⟨hQ1, -⟩ | ⟨-, -, hnz⟩
    · exact absurd hQ1 hshape.1.ne
    · exact fun h => hnz (zeroAngle_of_row (rows a) h)
  obtain ⟨b, hb⟩ := apex_of_row (rows a) hshape.2.1 hz fun hopen => by
    have := proper a hopen hshape.1
    rw [ho] at this
    exact absurd this (by decide)
  have hb01 : b ≠ (rows a).ρ 0 ∧ b ≠ (rows a).ρ 1 := by
    have hfoot := hb.symm.trans (rows a).cycle_contact
    have off (m : Face) (h2 : m ≠ 2) (h3 : m ≠ 3) : b ≠ (rows a).ρ m := by
      intro h
      have h1 := congrArg (bary v ((rows a).ρ m)) hfoot
      rw [mirrorFoot, bary_line hv, h, bary_vertex v hv, if_pos rfl,
        if_neg ((rows a).ρ.injective.ne h2), if_neg ((rows a).ρ.injective.ne h3)] at h1
      simp at h1
    exact ⟨off 0 (by decide) (by decide), off 1 (by decide) (by decide)⟩
  have hb23 : b = (rows a).ρ 2 ∨ b = (rows a).ρ 3 := by
    obtain ⟨m, rfl⟩ := (rows a).ρ.surjective b
    have h0' : m ≠ 0 := fun h => hb01.1 (by rw [h])
    have h1' : m ≠ 1 := fun h => hb01.2 (by rw [h])
    have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  have hfin3 (l : Fin 3) : l = G.i ∨ l = G.j ∨ l = G.k := by
    have h1 := G.hij
    have h2 := G.hik
    have h3 := G.hjk
    omega
  have hends := zeros G h0 (τ := 1) ⟨zero_le_one, le_rfl⟩
  have hstarts := zeros G h0 (τ := 0) ⟨le_rfl, zero_le_one⟩
  rw [min_self, add_zero] at hends hstarts
  rw [max_self, sub_zero] at hends hstarts
  have hend : path G 0 1 = A.vertices 0 := by
    refine eq_of_bary (A.independent hv) fun m => ?_
    rw [bary_vertex _ (A.independent hv)]
    have hne (l : Fin 3) : bary A.vertices l.succ (path G 0 1) = 0 := by
      rcases hfin3 l with rfl | rfl | rfl
      exacts [hends.2.1.mpr rfl, hends.2.2.1.mpr rfl, hends.2.2.2.mpr rfl]
    refine Fin.cases ?_ (fun l => ?_) m
    · have h1 := bary_sum A.vertices (path G 0 1)
      rw [Fin.sum_univ_succ] at h1
      simp only [hne, Finset.sum_const_zero, add_zero] at h1
      rw [if_pos rfl, h1]
    · rw [if_neg (Fin.succ_ne_zero l), hne]
  have hZray : Z ∈ rays v L := by
    have h1 := hfamily 0
    have h2 : timeShift Z 0 = Z := by
      ext1 t
      rw [timeShift_apply, add_zero]
    rw [h2, hKG] at h1
    rw [← h2, h2]
    exact altitudeFamily_subset_rays hv hA h1
  have hstart (l : Fin 3) : bary A.vertices l.succ (path G 0 0) < 1 := by
    have hnonneg (m : Face) : 0 ≤ bary A.vertices m (path G 0 0) := by
      have h1 : path G 0 0 = A.scale • Z 0 := by
        rw [hZ, altitudePath_apply, mul_zero, smul_smul, mul_inv_cancel₀ hcs.ne', one_smul]
      rw [h1, chart_bary A hv]
      exact hZray.inside 0 (A.perm m)
    have hpos (l : Fin 3) : 0 < bary A.vertices l.succ (path G 0 0) := by
      refine (hnonneg l.succ).lt_of_ne' fun h => ?_
      rcases hfin3 l with rfl | rfl | rfl
      exacts [zero_ne_one (hstarts.2.1.mp h), zero_ne_one (hstarts.2.2.1.mp h),
        zero_ne_one (hstarts.2.2.2.mp h)]
    have h1 := bary_sum A.vertices (path G 0 0)
    rw [Fin.sum_univ_succ, hstarts.1.mpr rfl, zero_add, Fin.sum_univ_three] at h1
    have h2 := hpos 0
    have h3 := hpos 1
    have h4 := hpos 2
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hperm : A.perm 0 = b := by
    obtain ⟨r, hr, hS⟩ := onSegment_of_carries A G hv hKG carries
    obtain rfl := hparams r hr.1.mem_params
    have hmem : v b ∈ (rows a).contact := by
      rw [← hb]
      exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    have h1 : A.scale • v b ∈ segment ℝ (path G 0 0) (path G 0 1) := by
      rw [← hS]
      exact ⟨v b, hmem, rfl⟩
    obtain ⟨m, rfl⟩ := A.perm.surjective b
    congr 1
    symm
    by_contra hm
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hm
    obtain ⟨s, t, hs0, ht0, hst, hx⟩ := h1
    have h2 := congrArg (bary A.vertices l.succ) hx
    rw [chart_bary A hv, bary_vertex v hv, if_pos rfl] at h2
    have h3 : bary A.vertices l.succ (s • path G 0 0 + t • path G 0 1) =
        s * bary A.vertices l.succ (path G 0 0) := by
      have h4 : bary A.vertices l.succ (path G 0 1) = 0 := by
        rw [hend, bary_vertex _ (A.independent hv), if_neg (Fin.succ_ne_zero l)]
      have h5 : s • path G 0 0 + t • path G 0 1 =
          path G 0 0 + t • (path G 0 1 - path G 0 0) := by
        rw [show s = 1 - t by linarith]
        module
      have h6 := bary_sub (v := A.vertices) l.succ
        (path G 0 0 + t • (path G 0 1 - path G 0 0)) (path G 0 0)
      have h7 := bary_sub (v := A.vertices) l.succ (path G 0 1) (path G 0 0)
      rw [add_sub_cancel_left, real_inner_smul_right, ← h7, h4] at h6
      rw [h5, show s = 1 - t by linarith]
      linear_combination h6
    rw [h3] at h2
    have h4 := hstart l
    have h5 : s ≤ 1 := by linarith
    rcases hs0.eq_or_lt with h6 | h6
    · rw [← h6, zero_mul] at h2
      exact zero_ne_one h2
    · have := mul_lt_mul_of_pos_left h4 h6
      linarith
  set Y := timeShift Z A.scale⁻¹ with hY
  have hYray : Y ∈ rays v L := carrier_subset hK (hfamily _)
  have Y0 : Y 0 = v b := by
    rw [hY, timeShift_apply, zero_add, hZ, altitudePath_apply, mul_inv_cancel₀ hcs.ne', hend]
    change A.scale⁻¹ • (A.scale • v (A.perm 0)) = v b
    rw [smul_smul, inv_mul_cancel₀ hcs.ne', one_smul, hperm]
  obtain ⟨hprod, hL2⟩ :=
    productVertex_and_period_eq_of_le_firstActive hv hs hL hfirst.ge hYray ⟨0, Y0⟩
  have hreg : (rows a).row.key.den
      (Real.tan (areaFrozenAngle v L hL (rows a).ρ (rows a).row.key)) ≠ 0 := by
    intro hpole
    obtain ⟨c, e, m, ax, hgeo⟩ := exists_apexGeometry (rows a) hb23 hprod hL2 hz hYray Y0
    have hscale : A.scale⁻¹ = L / 2 := by
      rw [show L / 2 = (A.scale * L) / (2 * A.scale) by field_simp, hA]
      field_simp
    have hn (l : Fin 3) : altitudeNormals A.vertices l = (L / 2) • grad v (A.perm l.succ) := by
      rw [altitudeNormals, chart_grad A hv, hscale]
    obtain ⟨htie, hX⟩ := tie_of_pole (rows a) ho hgeo.azimuth hpole
      (fun m => (L / 2) • grad v m) fun _ => rfl
    have hface (m : Fin 4) (hm : b ≠ (rows a).ρ m) :
        ∃ l : Fin 3, A.perm l.succ = (rows a).ρ m := by
      have h1 : A.perm.symm ((rows a).ρ m) ≠ 0 := fun h => hm (by
        rw [← hperm, ← h, Equiv.apply_symm_apply])
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr h1
      exact ⟨l, by rw [hl, Equiv.apply_symm_apply]⟩
    obtain ⟨l₀, h₀⟩ := hface 0 hb01.1
    obtain ⟨l₁, h₁⟩ := hface 1 hb01.2
    simp only [← h₀, ← h₁, ← hn] at htie hX
    have hne : l₀ ≠ l₁ := by
      rintro rfl
      exact absurd ((rows a).ρ.injective (h₀.symm.trans h₁)) (by decide)
    have hi (l : Fin 3) (hl : l = G.j ∨ l = G.k) :
        ⟪altitudeNormals A.vertices G.i, altitudeNormals A.vertices l⟫ = 0 := by
      rw [G.axial_normal, real_inner_smul_left]
      rcases hl with rfl | rfl
      · rw [G.orthogonal_j, mul_zero]
      · rw [G.orthogonal_k, mul_zero]
    have h₀i : l₀ ≠ G.i := by
      intro h
      have h1 : l₁ = G.j ∨ l₁ = G.k := (hfin3 l₁).resolve_left fun h' => hne (h.trans h'.symm)
      rw [h, hi l₁ h1, neg_zero] at hX
      exact lt_irrefl _ hX
    have h₁i : l₁ ≠ G.i := by
      intro h
      have h1 : l₀ = G.j ∨ l₀ = G.k := (hfin3 l₀).resolve_left h₀i
      rw [h, real_inner_comm, hi l₀ h1, neg_zero] at hX
      exact lt_irrefl _ hX
    rcases (hfin3 l₀).resolve_left h₀i with h | h
    · have h' : l₁ = G.k :=
        ((hfin3 l₁).resolve_left h₁i).resolve_left fun h' => hne (h.trans h'.symm)
      rw [h, h'] at htie
      exact hj htie
    · have h' : l₁ = G.j :=
        ((hfin3 l₁).resolve_left h₁i).resolve_right fun h' => hne (h.trans h'.symm)
      rw [h, h', real_inner_comm] at htie
      exact hk htie
  obtain ⟨r, D, O, hfit, hm, ⟨d, hOY⟩, hO0, hOdir, hmarks, hplace⟩ :=
    exists_apexChain (rows a) ho hb23 hprod hL2 hz hreg hYray Y0
  obtain ⟨hfin, hdis, hcomp⟩ := finiteCarriers v hv hs L hL hfirst.ge
  refine ⟨r, D, O, hfit, hm, orbitCover_single hfin hdis hcomp hK O ?_, hO0, hOdir, hmarks,
    hplace⟩
  have hshift (c : ℝ) : timeShift (timeShift Z A.scale⁻¹) c = timeShift Z (c + A.scale⁻¹) := by
    ext1 t
    simp only [timeShift_apply, add_assoc]
  have hO : O.path = timeShift Z (d + A.scale⁻¹) := by rw [hOY, hY, hshift]
  have hshift2 (c c' : ℝ) : timeShift (timeShift Z c) c' = timeShift Z (c' + c) := by
    ext1 t
    simp only [timeShift_apply, add_assoc]
  rw [horbit, hO]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨c - (d + A.scale⁻¹), by rw [hshift2, sub_add_cancel]⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, (hshift2 _ _).symm⟩

end HearingTetrahedra.Wave.RowEvaluation
