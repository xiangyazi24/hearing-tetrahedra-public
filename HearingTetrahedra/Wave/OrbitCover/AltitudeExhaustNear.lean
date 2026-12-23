import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustTied

/-!
# Local exhaustion of the altitude family

Every closed ray of length two that is close to a member of the family of a normalized product
chart belongs to the family, up to a time shift. The members are the altitude, the rays of the
open bands of the width ties, and the tied ends of the bands.
-/

noncomputable section

open Filter Set InnerProductGeometry
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover.ProductChart

variable {v : Face → Point} (G : ProductGeometry v)

/-- The faces of a product chart. -/
theorem face_cases (m : Face) : m = 0 ∨ m = G.i.succ ∨ m = G.j.succ ∨ m = G.k.succ := by
  refine Fin.cases (Or.inl rfl) (fun l => Or.inr ?_) m
  have h1 := G.hij
  have h2 := G.hik
  have h3 := G.hjk
  have h4 : l = G.i ∨ l = G.j ∨ l = G.k := by omega
  rcases h4 with rfl | rfl | rfl <;> simp

/-- The tied end at small folded times. -/
theorem tied_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    path G 1 t = v 0 + (altitudeBaseNormal v + drift G -
      t • (altitudeBaseNormal v - altitudeNormals v G.k)) := by
  rw [path_apply, foldTime_eq ht, member, if_pos zero_le_one, flight, sub_self,
    min_eq_right ht.1, sub_zero, max_eq_right ht.1]
  module

/-- The coordinate of the second planar face along the tied end. -/
theorem tied_side (htie : sqK G = 2 * pairing G) (t : ℝ) :
    bary v G.k.succ (path G 1 t) = pairing G * foldTime t := by
  have h1 := foldTime_mem t
  rw [bary_side, path_apply, add_sub_cancel_left, member, if_pos zero_le_one, inner_flight,
    sub_self, min_eq_right h1.1, sub_zero, max_eq_right h1.1, inner_sub_left, inner_nk, inner_kk,
    inner_drift_k, htie]
  ring

/-- Every closed ray of length two close to the end of the band at the second planar normal
belongs to the family, up to a time shift. -/
theorem eventually_tied (htie : sqK G = 2 * pairing G) :
    ∀ᶠ y : Path in 𝓝 (path G 1), RayLaws v 2 y →
      ∃ c, ∃ r ∈ params G, shiftPath y c = path G r := by
  have hF := coneForm G
  have hX := hF.X_pos
  have hX2 : pairing G < 1 / 2 := by linarith [sqK_lt_one G]
  have hx : 0 < sqJ G := by linarith [hF.guard_x]
  have hone : (1 : ℝ) ∈ params G := Or.inr (Or.inl ⟨htie, zero_le_one, le_rfl⟩)
  obtain ⟨u, hu, hnu, hKu, hext⟩ := exists_edge G
  set P : Point := path G 1 0 with hP
  have hP0 : bary v 0 P = 0 := by
    rw [hP, base_member G zero_le_one, foldTime_eq ⟨le_rfl, zero_le_one⟩, sub_self, min_self,
      sub_self, max_self]
    ring
  have hPk : bary v G.k.succ P = 0 := by
    rw [hP, tied_side G htie, foldTime_eq ⟨le_rfl, zero_le_one⟩, mul_zero]
  have hnK : ⟪altitudeBaseNormal v, altitudeNormals v G.k⟫ = pairing G := by
    rw [inner_nk, htie]
    ring
  have hKK : ⟪altitudeNormals v G.k, altitudeNormals v G.k⟫ = 2 * pairing G := by
    rw [inner_kk, htie]
  have hcont (m : Face) : Continuous fun t => bary v m (path G 1 t) :=
    (continuous_bary m).comp (path G 1).continuous
  obtain ⟨si, sj, -⟩ := side_start G (s := 1) ⟨zero_le_one, le_rfl⟩
  have hj1 : 0 < sqJ G - pairing G + 1 * pairing G := by linarith
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < bary v G.i.succ (path G 1 t) ∧ 0 < bary v G.j.succ (path G 1 t) :=
    ((hcont _).continuousAt.eventually (lt_mem_nhds (hF.A_pos.trans_eq si.symm))).and
      ((hcont _).continuousAt.eventually (lt_mem_nhds (hj1.trans_eq sj.symm)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨δ, hδ, hδρ, hδ1⟩ : ∃ δ, 0 < δ ∧ δ < ρ ∧ δ < 1 := by
    refine ⟨min ρ 1 / 2, half_pos (lt_min hρ one_pos), ?_, ?_⟩
    · linarith [lt_min hρ one_pos, min_le_left ρ 1]
    · linarith [lt_min hρ one_pos, min_le_right ρ 1]
  have hball' (t : ℝ) (ht : t ∈ Icc (-δ) δ) := hball (y := t) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have ev1 : ∀ᶠ y : Path in 𝓝 (path G 1), ∀ t ∈ Icc (-δ) δ, 0 < bary v G.i.succ (y t) :=
    eventually_pos fun t ht => (hball' t ht).1
  have ev2 : ∀ᶠ y : Path in 𝓝 (path G 1), ∀ t ∈ Icc (-δ) δ, 0 < bary v G.j.succ (y t) :=
    eventually_pos fun t ht => (hball' t ht).2
  have hfold (t : ℝ) (ht : t ∈ Icc δ (2 - δ)) : 0 < foldTime t :=
    foldTime_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ev3 : ∀ᶠ y : Path in 𝓝 (path G 1), ∀ t ∈ Icc δ (2 - δ), 0 < bary v 0 (y t) :=
    eventually_pos fun t ht => by
      have h1 := hfold t ht
      rw [base_member G zero_le_one, sub_self, min_eq_right h1.le, sub_zero, max_eq_right h1.le,
        zero_add]
      exact mul_pos (by linarith) h1
  have ev4 : ∀ᶠ y : Path in 𝓝 (path G 1), ∀ t ∈ Icc δ (2 - δ), 0 < bary v G.k.succ (y t) :=
    eventually_pos fun t ht => by
      rw [tied_side G htie]
      exact mul_pos hX (hfold t ht)
  have hR (t : ℝ) : Continuous fun y : Path => fromEdge P u (y t) :=
    continuous_fromEdge.comp (continuous_eval_const t)
  have r0 : fromEdge P u (path G 1 0) = 0 := by
    rw [← hP, fromEdge, sub_self, inner_zero_left, zero_smul, sub_zero]
  have rδ : fromEdge P u (path G 1 δ) = δ • (altitudeNormals v G.k - altitudeBaseNormal v) := by
    refine fromEdge_of_orthogonal ?_ ?_
    · rw [real_inner_smul_left, inner_sub_left, hKu, hnu, sub_zero, mul_zero]
    · rw [hP, tied_apply G ⟨hδ.le, hδ1.le⟩, tied_apply G ⟨le_rfl, zero_le_one⟩]
      module
  have hneg : path G 1 (-δ) = path G 1 δ := path_neg G 1 δ
  have hd1 : ⟪altitudeNormals v G.k - altitudeBaseNormal v,
      altitudeNormals v G.k - altitudeBaseNormal v⟫ = 1 := by
    simp only [inner_sub_left, inner_sub_right, inner_nn G, hKK, hnK]
    rw [real_inner_comm, hnK]
    ring
  have hd0 : altitudeNormals v G.k - altitudeBaseNormal v ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hd1
    exact zero_ne_one hd1
  have rδ0 : fromEdge P u (path G 1 δ) ≠ 0 := by
    rw [rδ]
    exact smul_ne_zero hδ.ne' hd0
  have hlt : ‖fromEdge P u (path G 1 0)‖ ^ 2 < ‖fromEdge P u (path G 1 δ)‖ ^ 2 := by
    rw [r0, norm_zero, zero_pow two_ne_zero]
    exact pow_pos (norm_pos_iff.mpr rδ0) 2
  have ev5 : ∀ᶠ y : Path in 𝓝 (path G 1),
      ‖fromEdge P u (y 0)‖ ^ 2 < ‖fromEdge P u (y δ)‖ ^ 2 :=
    (((hR 0).norm.pow 2).continuousAt.eventually_lt ((hR δ).norm.pow 2).continuousAt) hlt
  have ev6 : ∀ᶠ y : Path in 𝓝 (path G 1),
      ‖fromEdge P u (y 0)‖ ^ 2 < ‖fromEdge P u (y (-δ))‖ ^ 2 :=
    (((hR 0).norm.pow 2).continuousAt.eventually_lt ((hR (-δ)).norm.pow 2).continuousAt)
      (by
        change _ < ‖fromEdge P u (path G 1 (-δ))‖ ^ 2
        rw [hneg]
        exact hlt)
  set eB : Point := altitudeNormals v G.k - pairing G • altitudeBaseNormal v with heB
  set eS : Point := (1 / 2 : ℝ) • altitudeNormals v G.k - altitudeBaseNormal v with heS
  have heB0 : eB ≠ 0 := by
    intro h
    have h1 : ⟪eB, altitudeNormals v G.k⟫ = pairing G * (2 - pairing G) := by
      rw [heB, inner_sub_left, real_inner_smul_left, hKK, hnK]
      ring
    rw [h, inner_zero_left] at h1
    exact (mul_pos hX (by linarith : 0 < 2 - pairing G)).ne h1
  have cA : ContinuousAt (fun y : Path => angle (fromEdge P u (y (-δ))) eB) (path G 1) :=
    ContinuousAt.comp (g := fun x : Point × Point => angle x.1 x.2)
      (f := fun y : Path => (fromEdge P u (y (-δ)), eB))
      (continuousAt_angle (by rw [hneg]; exact rδ0) heB0)
      ((hR (-δ)).prodMk continuous_const).continuousAt
  have cB : ContinuousAt (fun y : Path => angle eB (fromEdge P u (y δ))) (path G 1) :=
    ContinuousAt.comp (g := fun x : Point × Point => angle x.1 x.2)
      (f := fun y : Path => (eB, fromEdge P u (y δ)))
      (continuousAt_angle heB0 rδ0) (continuous_const.prodMk (hR δ)).continuousAt
  have ev7 : ∀ᶠ y : Path in 𝓝 (path G 1), Real.pi <
      angle (fromEdge P u (y (-δ))) eB + angle eB eS + angle eS eB +
        angle eB (fromEdge P u (y δ)) := by
    refine (((cA.add continuousAt_const).add continuousAt_const).add cB).eventually
      (lt_mem_nhds ?_)
    change Real.pi < angle (fromEdge P u (path G 1 (-δ))) eB + angle eB eS + angle eS eB +
      angle eB (fromEdge P u (path G 1 δ))
    rw [hneg, rδ, angle_smul_left_of_pos _ _ hδ, angle_smul_right_of_pos _ _ hδ]
    exact pi_lt_wedge hX hX2 (inner_nn G) hnK hKK
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with y e1 e2 e3 e4 e5 e6 e7 h
  have hoff (t : ℝ) (ht : t ∈ Icc (-δ) δ) (m : Face) (h0 : m ≠ 0) (hk : m ≠ G.k.succ) :
      0 < bary v m (y t) := by
    rcases face_cases G m with rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact e1 t ht
    · exact e2 t ht
    · exact absurd rfl hk
  have hback (m : Face) (hm : ∀ t ∈ Icc δ (2 - δ), 0 < bary v m (y t)) :
      0 < bary v m (y (-δ)) := by
    rw [← h.periodic (-δ)]
    exact hm _ ⟨by linarith, by linarith⟩
  by_cases hedge : ∃ t ∈ Ioo (-δ) δ, bary v 0 (y t) = 0 ∧ bary v G.k.succ (y t) = 0
  · obtain ⟨c, hc, h0, hk⟩ := hedge
    have hI : ∀ k ∈ ({0, G.k.succ} : Set Face), bary v k (y c) = 0 := by
      intro k hk'
      rcases hk' with rfl | hk'
      · exact h0
      · rw [mem_singleton_iff.mp hk']
        exact hk
    have hoff' : ∀ t ∈ Ioo (-δ) δ, y t ∈ offFaces v {0, G.k.succ} := fun t ht k hk =>
      hoff t (Ioo_subset_Icc_self ht) k (fun h => hk (Or.inl h)) fun h => hk (Or.inr h)
    have hleave (m : Face) (hm : m ∈ ({0, G.k.succ} : Set Face))
        (hpos : ∀ t ∈ Icc δ (2 - δ), 0 < bary v m (y t)) (t : ℝ) (ht : t ∈ Ioo c (c + 2)) :
        0 < bary v m (y t) := by
      rcases le_total t δ with g1 | g1
      · have g2 := h.segment hc hI hoff' (e := δ) (t := t) ⟨by linarith, le_rfl⟩
          ⟨by linarith [ht.1, hc.1], g1⟩ (mul_nonneg (by linarith [ht.1]) (by linarith [hc.2])) hm
        have g3 := mul_pos (sub_pos.mpr ht.1) (hpos δ ⟨le_rfl, by linarith⟩)
        rw [← g2] at g3
        exact (mul_pos_iff_of_pos_left (by linarith [hc.2])).mp g3
      rcases le_total t (2 - δ) with g2 | g2
      · exact hpos t ⟨g1, g2⟩
      · have g3 := h.segment hc hI hoff' (e := -δ) (t := t - 2) ⟨le_rfl, by linarith⟩
          ⟨by linarith, by linarith [ht.2, hc.2]⟩
          (mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [hc.1])) hm
        have g4 := mul_neg_of_neg_of_pos (show t - 2 - c < 0 by linarith [ht.2]) (hback m hpos)
        rw [← g3] at g4
        have g5 := (neg_iff_pos_of_mul_neg g4).mp (by linarith [hc.1])
        rwa [← h.periodic (t - 2), sub_add_cancel] at g5
    refine ⟨c, 1, hone, eq_perpendicular G htie (h.shift c) ?_ ?_ ?_ ?_ fun t ht => ?_⟩
    · rw [shiftPath_apply, zero_add]; exact h0
    · rw [shiftPath_apply, zero_add]; exact hk
    · rw [shiftPath_apply, zero_add]; exact e1 c (Ioo_subset_Icc_self hc)
    · rw [shiftPath_apply, zero_add]; exact e2 c (Ioo_subset_Icc_self hc)
    · rw [shiftPath_apply]
      have g1 : t + c ∈ Ioo c (c + 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨hleave 0 (Or.inl rfl) e3 _ g1, hleave _ (Or.inr rfl) e4 _ g1⟩
  · have hedge' : ∀ t ∈ Ioo (-δ) δ, ¬(bary v 0 (y t) = 0 ∧ bary v G.k.succ (y t) = 0) :=
      fun t ht h' => hedge ⟨t, ht, h'⟩
    have htwo (T₁ T₃ : ℝ) (g1 : -δ < T₁) (g2 : T₁ < T₃) (g3 : T₃ < δ)
        (g4 : bary v 0 (y T₁) = 0) (g5 : bary v 0 (y T₃) = 0) : False :=
      not_two_contacts h hδ hP0 hPk hu hnu hKu hext hX hX2 (inner_nn G)
        hnK hKK hoff e5 e6 e7 hedge' g1 g2 g3 g4 g5
    obtain ⟨hneg0, c, hc, h0⟩ := h.exists_contact hδ1 e3
    have hfree := h.free_of_unique e3 hc fun t ht hne => by
      rcases ht.1.eq_or_lt with g1 | g1
      · rw [← g1]; exact hneg0
      rcases ht.2.eq_or_lt with g2 | g2
      · rw [g2]; exact e3 _ ⟨le_rfl, by linarith⟩
      refine lt_of_le_of_ne (h.inside t 0) fun g3 => ?_
      rcases lt_or_gt_of_ne hne with g4 | g4
      · exact htwo t c g1 g4 hc.2 g3.symm h0
      · exact htwo c t hc.1 g4 g2 h0 g3.symm
    obtain ⟨r, h6, h7⟩ := mem_of_open_base G (h.shift c)
      (by rw [shiftPath_apply, zero_add]; exact h0)
      (fun l => by
        rw [shiftPath_apply, zero_add]
        by_cases g1 : l.succ = G.k.succ
        · rw [g1]
          exact lt_of_le_of_ne (h.inside _ _) fun g2 => hedge' c hc ⟨h0, g2.symm⟩
        · exact hoff c (Ioo_subset_Icc_self hc) _ (Fin.succ_ne_zero l) g1)
      fun t ht => by
        rw [shiftPath_apply]
        exact hfree _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨c, r, h6.imp_right (Or.imp ?_ ?_), h7⟩
    · exact fun h8 => ⟨h8.1, h8.2.1, h8.2.2.le⟩
    · exact fun h8 => ⟨h8.1, h8.2.1.le, h8.2.2⟩

/-- The rays of the family: all time shifts of the members with an admissible parameter. -/
def family : Set Path := {y | ∃ c, ∃ r ∈ params G, shiftPath y c = path G r}

/-- Local exhaustion: a closed ray of length two close to a member of the family belongs to the
family. -/
theorem eventually_mem_family {Y : Path} (hY : Y ∈ family G) :
    ∀ᶠ y : Path in 𝓝 Y, RayLaws v 2 y → y ∈ family G := by
  obtain ⟨c, r, hr, hYr⟩ := hY
  have hmain : ∀ᶠ y : Path in 𝓝 (path G r), RayLaws v 2 y → y ∈ family G := by
    rcases hr with h | ⟨h, h1⟩ | ⟨h, h1⟩
    · rw [h]
      exact eventually_open G ⟨by norm_num, one_pos⟩
    · rcases h1.2.eq_or_lt with h2 | h2
      · rw [h2]
        exact eventually_tied G h
      · exact eventually_open G ⟨by linarith [h1.1], h2⟩
    · rcases h1.1.eq_or_lt with h2 | h2
      · have h3 := eventually_tied G.swapPlanar (by rw [pairing_swap]; exact h)
        rw [path_swap, h2] at h3
        filter_upwards [h3] with y h4 h5
        obtain ⟨c, s, h6, h7⟩ := h4 h5
        exact ⟨c, -s, params_swap G h6, by rw [h7, path_swap]⟩
      · exact eventually_open G ⟨h2, by linarith [h1.2]⟩
  have hc := (continuous_shiftPath_apply c).tendsto Y
  rw [hYr] at hc
  filter_upwards [hc.eventually hmain] with y h1 h2
  obtain ⟨d, s, hs, h3⟩ := h1 (h2.shift c)
  exact ⟨c + d, s, hs, by rw [← h3, shiftPath_add]⟩

end HearingTetrahedra.Wave.OrbitCover.ProductChart
