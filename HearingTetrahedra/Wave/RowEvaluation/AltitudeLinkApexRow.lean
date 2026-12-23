import HearingTetrahedra.Wave.ImageEvaluation.RayMotion
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkGeometry
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkUnfold

/-!
# The geometry of the apex row

The closed orbit of a vertex row runs along the altitude from a product vertex to the base face
and back. The wedge is formed by the two faces of the active edge, the third face at the vertex
is the cap, which is orthogonal to both, and the base face is the one mirror. This file gives the
placement, the normal and the azimuth, the frame of the section, and the gaps of a chain with
local models that unfold to the straight ray. Nothing here assumes anything about ties.
-/

noncomputable section

open Filter Set WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Inverse
open HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity HearingTetrahedra.ActiveRow
open HearingTetrahedra.AreaNormals Geometry
open HearingTetrahedra.Wave.FirstArrival
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- A periodic ray stays in the closed tetrahedron. -/
theorem bary_nonneg_of_ray {y : Path} (hy : y ∈ rays v L) (u : ℝ) (f : Face) :
    0 ≤ FourFacePaths.bary v f (y u) := by
  obtain ⟨Γ, -, -, hs⟩ := hy
  rw [← hs u]
  induction Γ u using Quotient.inductionOn with
  | h a => exact a.property.1 f

/-- **The placement, the normal and the azimuth of the apex.** The vertex goes to the origin, the
cap is the plane orthogonal to the edge with the tetrahedron on its positive side, and the unit
normal from the vertex to the base has the given azimuth inside the opening. -/
structure ApexGeometry (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (L : ℝ) (hL : 0 < L)
    (R : PhysicalRow v hv L hL) (b c : Face) (e : Point ≃ᵃⁱ[ℝ] Point) (n : Point) (a : ℝ) :
    Prop where
  /-- The vertex and the cap face are the two faces off the active pair. -/
  faces : b = R.ρ 2 ∧ c = R.ρ 3 ∨ b = R.ρ 3 ∧ c = R.ρ 2
  /-- The active edge is placed with the vertex at the origin. -/
  placement : EdgePlacement v (R.ρ 0) (R.ρ 1) (v b) e
  /-- The cap is the third coordinate plane. -/
  cap : ∀ x, FourFacePaths.bary v c x = ‖grad v c‖ * e x 2
  /-- The gradient of the cap face does not vanish. -/
  capPos : 0 < ‖grad v c‖
  /-- The normal from the vertex to the base. -/
  normal : n = -((L / 2) • grad v b)
  /-- It is a unit vector. -/
  unit : ‖n‖ = 1
  /-- Its part along the edge is positive. -/
  axial : 0 < a
  /-- The two parts of the normal. -/
  square : a ^ 2 + R.row.key.Q ^ 2 = 1
  /-- The normal in the coordinates of the placement. -/
  coords : e.linearIsometryEquiv n =
    azimuthParts (areaFrozenAngle v L hL R.ρ R.row.key) R.row.key.Q 0 a
  /-- The azimuth is inside the opening. -/
  azimuth : areaFrozenAngle v L hL R.ρ R.row.key ∈ Ioo 0 R.row.key.angle

/-- The path along the altitude: a periodic ray through the vertex, whose period is twice the
altitude there, runs to the base along the normal and returns. -/
theorem apex_arcs (hv : AffineIndependent ℝ v) (hL : 0 < L) {b : Face}
    (hL2 : L = 2 * altitude v b) {Y : Path} (hY : Y ∈ rays v L) (Y0 : Y 0 = v b) {n : Point}
    (hn : n = -((L / 2) • grad v b)) :
    ‖n‖ = 1 ∧ (∀ t : ℝ, FourFacePaths.bary v b (v b + t • n) = 1 - t * (2 / L)) ∧
      (∀ r ∈ Icc 0 (L / 2), Y r = v b + r • n) ∧
      ∀ r ∈ Icc (L / 2) L, Y r = v b + (L - r) • n := by
  have hg : ‖grad v b‖ = 2 / L := by
    have h1 : altitude v b = L / 2 := by linarith
    rw [altitude] at h1
    rw [← inv_inv ‖grad v b‖, h1, inv_div]
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hg]
    field_simp
  have hbn (t : ℝ) : FourFacePaths.bary v b (v b + t • n) = 1 - t * (2 / L) := by
    have h1 := FourFacePaths.bary_sub v b (v b + t • n) (v b)
    have h3 : ⟪grad v b, t • n⟫ = -(t * (2 / L)) := by
      rw [hn, smul_neg, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hg]
      field_simp
    rw [FourFacePaths.bary_vertex v hv, if_pos rfl, add_sub_cancel_left, h3] at h1
    linarith
  have hlip := lipschitz_of_periodicRay hY
  have hper : Function.Periodic Y L := PeriodicRay.periodic hY
  obtain ⟨s₀, hs₀⟩ := exists_mem_faces_of_periodicRay hv hL hY b
  obtain ⟨s, hs, hse⟩ := hper.exists_mem_Ico₀ hL s₀
  rw [hse] at hs₀
  have hb0 : FourFacePaths.bary v b (Y s) = 0 := mem_faces.mp hs₀
  have hlow : L / 2 ≤ dist (v b) (Y s) := by
    have h1 : altitude v b ≤ dist (v b) (Y s) :=
      (altitude_isLeast v hv b).2 ⟨Y s, hb0, rfl⟩
    linarith
  have h1 : dist (v b) (Y s) ≤ s := by
    rw [← Y0]
    refine (dist_le_of_lipschitz hlip 0 s).trans_eq ?_
    rw [zero_sub, abs_neg, abs_of_nonneg hs.1]
  have h2 : dist (v b) (Y s) ≤ L - s := by
    have h3 := hper 0
    rw [zero_add] at h3
    rw [← Y0, ← h3]
    exact (dist_le_of_lipschitz hlip L s).trans_eq (abs_of_nonneg (by linarith [hs.2]))
  have hsh : s = L / 2 := by linarith
  have hdist : ‖Y s - v b‖ = L / 2 := by
    rw [← dist_eq_norm, dist_comm]
    linarith
  have hfoot : Y (L / 2) = v b + (L / 2) • n := by
    have h3 := FourFacePaths.bary_sub v b (Y s) (v b)
    rw [hb0, FourFacePaths.bary_vertex v hv, if_pos rfl] at h3
    have h4 : ⟪Y s - v b, n⟫ = L / 2 := by
      rw [hn, inner_neg_right, real_inner_smul_right, real_inner_comm, ← h3]
      ring
    have h5 : ‖Y s - v b - (L / 2) • n‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, h4, norm_smul, hn1, hdist,
        Real.norm_of_nonneg (by positivity)]
      ring
    have h6 := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5))
    rw [← hsh, add_comm]
    rw [← hsh] at h6
    exact sub_eq_iff_eq_add.mp h6
  refine ⟨hn1, hbn, fun r hr => ?_, fun r hr => ?_⟩
  · have h3 := line_of_lipschitz hlip hn1 Y0 (b := L / 2) (by rwa [sub_zero]) r hr
    rwa [sub_zero] at h3
  · have h3 := hper 0
    rw [zero_add, Y0] at h3
    have h4 := line_of_lipschitz (p := v b + (L / 2) • n) (d := -n) (a := L / 2) (b := L) hlip
      (by rwa [norm_neg]) hfoot (by
        rw [h3]
        module) r hr
    rw [h4]
    module

/-- **The geometry of the apex of a row.** -/
theorem exists_apexGeometry {hv : AffineIndependent ℝ v} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) {b : Face} (hb : b = R.ρ 2 ∨ b = R.ρ 3)
    (hprod : ProductVertex v b) (hL2 : L = 2 * altitude v b)
    (hz : areaFrozenAngle v L hL R.ρ R.row.key ≠ 0) {Y : Path} (hY : Y ∈ rays v L)
    (Y0 : Y 0 = v b) : ∃ (c : Face) (e : Point ≃ᵃⁱ[ℝ] Point) (n : Point) (a : ℝ),
      ApexGeometry v hv L hL R b c e n a := by
  obtain ⟨c, hbc⟩ : ∃ c, b = R.ρ 2 ∧ c = R.ρ 3 ∨ b = R.ρ 3 ∧ c = R.ρ 2 := by
    rcases hb with h | h
    exacts [⟨_, Or.inl ⟨h, rfl⟩⟩, ⟨_, Or.inr ⟨h, rfl⟩⟩]
  have hne (i j : Fin 4) (h : i ≠ j) : R.ρ i ≠ R.ρ j := R.ρ.injective.ne h
  have h0b : R.ρ 0 ≠ b := by
    rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hne _ _ (by decide)
  have h1b : R.ρ 1 ≠ b := by
    rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hne _ _ (by decide)
  have h01 : R.ρ 0 ≠ R.ρ 1 := hne _ _ (by decide)
  have hcover (m : Face) : m = R.ρ 0 ∨ m = R.ρ 1 ∨ m = b ∨ m = c := by
    obtain ⟨i, rfl⟩ := R.ρ.surjective m
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
  obtain ⟨β, hβk⟩ : ∃ z, z = R.row.key.angle := ⟨_, rfl⟩
  obtain ⟨Q, hQk⟩ : ∃ z, z = R.row.key.Q := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ z, z = areaFrozenAngle v L hL R.ρ R.row.key := ⟨_, rfl⟩
  have hβd : β = dihedral v (R.ρ 0) (R.ρ 1) := hβk.trans (row_key_angle_eq_dihedral R)
  have hQ0 : 0 < Q := hQk ▸ R.row.key.Qpos
  have hβ0 : 0 < β := hβk ▸ R.row.key.anglePos
  have hβπ : β < Real.pi := hβk ▸ R.row.key.angleLt
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have hright : β ≠ Real.pi / 2 := by
    intro h
    refine R.active 2 ?_
    rw [← row_key_angle R, ← hβk, h]
    have := Real.pi_ne_zero
    push_cast
    field_simp
  have hgrad (m : Face) : 0 < ‖grad v m‖ := norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv m)
  have horth (i j : Face) (h : dihedral v i j = Real.pi / 2) : ⟪grad v i, grad v j⟫ = 0 := by
    have h1 := cos_dihedral_grad hv i j
    rw [h, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at h1
    exact neg_eq_zero.mp (h1.resolve_right (mul_pos (hgrad i) (hgrad j)).ne')
  -- the cap is orthogonal to the two faces of the edge
  have hcap : ⟪grad v (R.ρ 0), grad v c⟫ = 0 ∧ ⟪grad v (R.ρ 1), grad v c⟫ = 0 := by
    obtain ⟨i, k, l, hib, hkb, hlb, hik, hil, hkl, dk, dl⟩ := hprod
    have pick (m : Face) (hm : m ≠ b) : m = R.ρ 0 ∨ m = R.ρ 1 ∨ m = c := by
      rcases hcover m with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), (hm h).elim, Or.inr (Or.inr h)]
    have bad (h : dihedral v (R.ρ 0) (R.ρ 1) = Real.pi / 2) : False := hright (hβd.trans h)
    have bad' (h : dihedral v (R.ρ 1) (R.ρ 0) = Real.pi / 2) : False :=
      bad (by rwa [dihedral_comm])
    have hi : i = c := by
      rcases pick i hib with h | h | h
      · rcases pick k hkb with hk | hk | hk
        · exact (hik (h.trans hk.symm)).elim
        · exact (bad (h ▸ hk ▸ dk)).elim
        rcases pick l hlb with hl | hl | hl
        · exact (hil (h.trans hl.symm)).elim
        · exact (bad (h ▸ hl ▸ dl)).elim
        · exact (hkl (hk.trans hl.symm)).elim
      · rcases pick k hkb with hk | hk | hk
        · exact (bad' (h ▸ hk ▸ dk)).elim
        · exact (hik (h.trans hk.symm)).elim
        rcases pick l hlb with hl | hl | hl
        · exact (bad' (h ▸ hl ▸ dl)).elim
        · exact (hil (h.trans hl.symm)).elim
        · exact (hkl (hk.trans hl.symm)).elim
      · exact h
    have other (m : Face) (hm : m ≠ b) (him : i ≠ m) : m = R.ρ 0 ∨ m = R.ρ 1 := by
      rcases pick m hm with h | h | h
      exacts [Or.inl h, Or.inr h, (him (hi.trans h.symm)).elim]
    have ok := horth _ _ (hi ▸ dk)
    have ol := horth _ _ (hi ▸ dl)
    rw [real_inner_comm] at ok ol
    rcases other k hkb hik with hk | hk <;> rcases other l hlb hil with hl | hl
    · exact (hkl (hk.trans hl.symm)).elim
    · exact ⟨hk ▸ ok, hl ▸ ol⟩
    · exact ⟨hl ▸ ol, hk ▸ ok⟩
    · exact (hkl (hk.trans hl.symm)).elim
  -- the placement, with the cap on the positive side
  have hz0 (m : Face) (hm : m ≠ b) : FourFacePaths.bary v m (v b) = 0 := by
    rw [FourFacePaths.bary_vertex v hv, if_neg hm]
  have hcb : c ≠ b := by
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne _ _ (by decide)
  obtain ⟨e, he, hec⟩ : ∃ e, EdgePlacement v (R.ρ 0) (R.ρ 1) (v b) e ∧
      e.linearIsometryEquiv (grad v c) = !₂[0, 0, ‖grad v c‖] := by
    obtain ⟨e₀, he₀⟩ := exists_edgePlacement hv h01 (hz0 _ h0b) (hz0 _ h1b)
    have hs : Real.sin (dihedral v (R.ρ 0) (R.ρ 1)) ≠ 0 := hβd ▸ hsinβ.ne'
    obtain ⟨h0, h1⟩ := he₀.axis hs hcap.1 hcap.2
    obtain ⟨z, hz⟩ : ∃ z, z = e₀.linearIsometryEquiv (grad v c) 2 := ⟨_, rfl⟩
    have hv3 : e₀.linearIsometryEquiv (grad v c) = !₂[0, 0, z] := by
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simp [hz]
    have hzn : |z| = ‖grad v c‖ := by
      rw [← e₀.linearIsometryEquiv.norm_map (grad v c), hv3, EuclideanSpace.norm_eq,
        Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
    rcases le_total 0 z with h | h
    · exact ⟨e₀, he₀, by rw [hv3, ← hzn, abs_of_nonneg h]⟩
    · have hlin (w : Point) : (cutPlace e₀).linearIsometryEquiv w =
          flipCoord 2 (e₀.linearIsometryEquiv w) := cutPlace_linear e₀ w
      refine ⟨cutPlace e₀, ⟨?_, he₀.pos_i, he₀.pos_j, fun w => ?_, fun w => ?_⟩, ?_⟩
      · change flipCoord 2 (e₀ (v b)) = 0
        rw [he₀.foot, map_zero]
      · rw [hlin, flipCoord_apply, if_neg (by decide)]
        exact he₀.grad_i w
      · rw [hlin, flipCoord_apply, flipCoord_apply, if_neg (by decide), if_neg (by decide)]
        exact he₀.grad_j w
      · rw [hlin, hv3, ← hzn, abs_of_nonpos h]
        ext i
        rw [flipCoord_apply]
        fin_cases i <;> simp
  have h3 (p q r : ℝ) (w : Point) :
      ⟪(!₂[p, q, r] : Point), w⟫ = p * w 0 + q * w 1 + r * w 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have capEq (x : Point) : FourFacePaths.bary v c x = ‖grad v c‖ * e x 2 := by
    have h1 := FourFacePaths.bary_sub v c x (v b)
    rw [hz0 c hcb, sub_zero, ← e.linearIsometryEquiv.inner_map_map, hec, h3, ← he.apply] at h1
    rw [h1]
    ring
  -- the normal
  obtain ⟨n, hn⟩ : ∃ z, z = -((L / 2) • grad v b) := ⟨_, rfl⟩
  have hsum : grad v (R.ρ 0) + grad v (R.ρ 1) + grad v b + grad v c = 0 := by
    have h1 : ∑ i, grad v (R.ρ i) = 0 := by
      rw [Equiv.sum_comp R.ρ (grad v)]
      exact grad_sum v
    rw [Fin.sum_univ_four] at h1
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rw [add_right_comm]
      exact h1
  have hnsum : n = (L / 2) • (grad v (R.ρ 0) + grad v (R.ρ 1) + grad v c) := by
    have h1 : grad v b = -(grad v (R.ρ 0) + grad v (R.ρ 1) + grad v c) :=
      eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)
    rw [hn, h1, smul_neg, neg_neg]
  obtain ⟨hn1, -, hup, -⟩ := apex_arcs hv hL hL2 hY Y0 hn
  have hwi := affineIndependent_periodVertices hv L hL
  have hN3 (m : Face) : toLp 2 (baryNormal (periodVertices v L hL) m) =
      -((L / 2) • grad v m) := by
    have h1 : grad (periodVertices v L hL) m = (2 / L)⁻¹ • grad v m :=
      HearingTetrahedra.FirstActive.grad_smul v hv (by positivity) m
    rw [baryNormal_eq_outwardGradient _ hwi, CumulativeOrders.outwardGradient, toLp_ofLp, h1, inv_div]
  have h23 : grad v (R.ρ 2) + grad v (R.ρ 3) =
      -(grad v (R.ρ 0) + grad v (R.ρ 1)) := by
    have h1 : grad v (R.ρ 2) + grad v (R.ρ 3) = grad v b + grad v c := by
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [add_comm]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [h1, ← hsum]
    abel
  have hQN : Q = L / 2 * ‖grad v (R.ρ 0) + grad v (R.ρ 1)‖ := by
    rw [hQk, row_key_Q, len_toLp_norm, toLp_add, hN3, hN3, ← neg_add, ← smul_add, norm_neg,
      norm_smul, Real.norm_of_nonneg (by positivity), h23, norm_neg]
  have harea (m : Face) : rowArea R m = L / 2 * ‖grad v (R.ρ m)‖ := by
    rw [rowArea, len_toLp_norm, hN3, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsin : Q * Real.sin δ =
      L / 2 * (‖grad v (R.ρ 0)‖ - ‖grad v (R.ρ 1)‖ * Real.cos β) := by
    have h1 := row_frozen_sin R
    rw [← hδ, ← hQk, ← hβk, harea, harea] at h1
    rw [h1]
    field_simp
  have hδc := abs_lt.mp R.frozen_chart
  rw [← hδ] at hδc
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo hδc
  have hcoord (g u : Point) (h : ∀ w, ⟪g, w⟫ = ⟪u, e.linearIsometryEquiv w⟫) :
      e.linearIsometryEquiv g = u := by
    refine ext_inner_right ℝ fun z => ?_
    have h1 := h (e.linearIsometryEquiv.symm z)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [← h1, ← e.linearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply]
  have hE0 : e.linearIsometryEquiv (grad v (R.ρ 0)) = !₂[0, ‖grad v (R.ρ 0)‖, 0] := by
    refine hcoord _ _ fun w => ?_
    rw [h3, he.grad_i]
    ring
  have hE1 : e.linearIsometryEquiv (grad v (R.ρ 1)) =
      !₂[‖grad v (R.ρ 1)‖ * Real.sin β, -(‖grad v (R.ρ 1)‖ * Real.cos β), 0] := by
    refine hcoord _ _ fun w => ?_
    rw [h3, he.grad_j, hβd]
    ring
  have hEn : e.linearIsometryEquiv n = !₂[L / 2 * (‖grad v (R.ρ 1)‖ * Real.sin β),
      L / 2 * (‖grad v (R.ρ 0)‖ - ‖grad v (R.ρ 1)‖ * Real.cos β), L / 2 * ‖grad v c‖] := by
    rw [hnsum, map_smul, map_add, map_add, hE0, hE1, hec]
    ext i
    fin_cases i <;> simp [sub_eq_add_neg]
    all_goals ring
  have hQcos : L / 2 * (‖grad v (R.ρ 1)‖ * Real.sin β) = Q * Real.cos δ := by
    have h1 : Q ^ 2 = (L / 2 * (‖grad v (R.ρ 1)‖ * Real.sin β)) ^ 2 +
        (L / 2 * (‖grad v (R.ρ 0)‖ - ‖grad v (R.ρ 1)‖ * Real.cos β)) ^ 2 := by
      rw [hQN, mul_pow, ← e.linearIsometryEquiv.norm_map, map_add, hE0, hE1,
        ← real_inner_self_eq_norm_sq, inner_add_left, h3, h3]
      simp only [PiLp.add_apply, Matrix.cons_val]
      ring
    have h2 : 0 ≤ L / 2 * (‖grad v (R.ρ 1)‖ * Real.sin β) :=
      mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) hsinβ.le)
    refine (sq_eq_sq₀ h2 (mul_pos hQ0 hcos).le).mp ?_
    rw [← hsin] at h1
    linear_combination (-1 : ℝ) * h1 - Q ^ 2 * Real.sin_sq_add_cos_sq δ
  have hcoords : e.linearIsometryEquiv n =
      azimuthParts δ Q 0 (L / 2 * ‖grad v c‖) := by
    rw [hEn, hQcos, ← hsin]
    ext i
    fin_cases i <;> simp [azimuthParts]
  have ha : 0 < L / 2 * ‖grad v c‖ := mul_pos (by positivity) (hgrad c)
  have hsq : (L / 2 * ‖grad v c‖) ^ 2 + Q ^ 2 = 1 := by
    have h1 : ‖e.linearIsometryEquiv n‖ ^ 2 = 1 := by
      rw [LinearIsometryEquiv.norm_map, hn1, one_pow]
    rw [hcoords, ← real_inner_self_eq_norm_sq, inner_azimuthParts] at h1
    linear_combination h1
  -- the azimuth is inside the opening
  have hδpos : 0 < δ := by
    have h1 : 0 ≤ FourFacePaths.bary v (R.ρ 0) (v b + (L / 2) • n) := by
      rw [← hup (L / 2) ⟨by positivity, le_rfl⟩]
      exact bary_nonneg_of_ray hY _ _
    have h2 := FourFacePaths.bary_sub v (R.ρ 0) (v b + (L / 2) • n) (v b)
    rw [hz0 _ h0b, sub_zero, add_sub_cancel_left, real_inner_smul_right,
      ← e.linearIsometryEquiv.inner_map_map, hE0, h3, hEn, ← hsin] at h2
    simp only [Matrix.cons_val, zero_mul, zero_add, add_zero] at h2
    rw [h2] at h1
    have h4 : 0 ≤ Real.sin δ := by
      have h5 : 0 < L / 2 * ‖grad v (R.ρ 0)‖ * Q :=
        mul_pos (mul_pos (by positivity) (hgrad _)) hQ0
      refine nonneg_of_mul_nonneg_right ?_ h5
      calc 0 ≤ L / 2 * (‖grad v (R.ρ 0)‖ * (Q * Real.sin δ)) := h1
        _ = _ := by ring
    have h6 : 0 ≤ δ := by
      by_contra h7
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.mp h7)
        (by linarith [hδc.1, Real.pi_pos])).not_ge h4
    exact lt_of_le_of_ne h6 (fun h => hz (hδ ▸ h.symm))
  have hδβ : δ < β := by
    have h1 := R.frozen_le_half
    rw [← hδ, ← hβk] at h1
    linarith
  refine ⟨c, e, n, _, hbc, he, capEq, hgrad c, hn, hn1, ha, hQk ▸ hsq, ?_, ?_⟩
  · rw [← hδ, ← hQk]
    exact hcoords
  · rw [← hδ, ← hβk]
    exact ⟨hδpos, hδβ⟩

/-- The reflection in the base face sends the point at the distance `s` along the normal to the
point at the distance `L - s`. -/
theorem faceMirror_apex (hv : AffineIndependent ℝ v) (hL : 0 < L) {b : Face}
    (hL2 : L = 2 * altitude v b) {Y : Path} (hY : Y ∈ rays v L) (Y0 : Y 0 = v b) {n : Point}
    (hn : n = -((L / 2) • grad v b)) :
    (∀ s : ℝ, faceMirror v b (v b + s • n) = v b + (L - s) • n) ∧
      ∀ w : Point, (faceMirror v b).linearIsometryEquiv w = w - (2 * ⟪n, w⟫) • n := by
  obtain ⟨-, hbn, -, -⟩ := apex_arcs hv hL hL2 hY Y0 hn
  have hg : ‖grad v b‖ = 2 / L := by
    have h1 : altitude v b = L / 2 := by linarith
    rw [altitude] at h1
    rw [← inv_inv ‖grad v b‖, h1, inv_div]
  have hgn : grad v b = -((2 / L) • n) := by
    rw [hn, smul_neg, neg_neg, smul_smul, div_mul_div_cancel₀ hL.ne', div_self two_ne_zero,
      one_smul]
  refine ⟨fun s => ?_, fun w => ?_⟩
  · have h1 : 2 * (1 - s * (2 / L)) / (2 / L) ^ 2 * (2 / L) = L - 2 * s := by
      field_simp
    rw [faceMirror_apply, reflectFace, hbn, hg, hgn, smul_neg, smul_smul, h1]
    module
  · have h1 : 2 * -(2 / L * ⟪n, w⟫) / (2 / L) ^ 2 * (2 / L) = -(2 * ⟪n, w⟫) := by
      field_simp
    rw [faceMirror_linear, faceTurn_apply, hg, hgn, inner_neg_left, real_inner_smul_left,
      smul_neg, smul_smul, h1, neg_smul, neg_neg]

/-- **The frame at the apex.** For every distance `X` of the base point from the vertex along the
normal. -/
theorem ApexGeometry.exists_frame {hv : AffineIndependent ℝ v} {hL : 0 < L}
    {R : PhysicalRow v hv L hL} {b c : Face} {e : Point ≃ᵃⁱ[ℝ] Point} {n : Point} {a : ℝ}
    (h : ApexGeometry v hv L hL R b c e n a) (hL2 : L = 2 * altitude v b) {Y : Path}
    (hY : Y ∈ rays v L) (Y0 : Y 0 = v b) (X : ℝ) :
    ∃ (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point),
      MirrorFrame (cutPlace e) (areaFrozenAngle v L hL R.ρ R.row.key)
          (areaFrozenAngle v L hL R.ρ R.row.key) a R.row.key.Q 0 R.row.key.Q X (L - X) o p₀
          (apexTurn e (faceMirror v b)) ∧
        p₀ = v b + X • n ∧ o 0 = -n := by
  obtain ⟨hpoint, hlin⟩ := faceMirror_apex hv hL hL2 hY Y0 h.normal
  exact exists_apex_mirrorFrame h.placement.foot R.row.key.Qpos h.square h.coords hpoint hlin X

/-- **The unfolding at the apex.** For every small distance `x` of the base point from the vertex,
the closed ray along the altitude has gaps with local models that unfold to the straight ray
leaving the vertex, and a directed orbit along it. The first gap, through the vertex, has the
product model, and the reflection in the base is one image. -/
theorem ApexGeometry.exists_unfolding {hv : AffineIndependent ℝ v} {hL : 0 < L}
    {R : PhysicalRow v hv L hL} {b c : Face} {e : Point ≃ᵃⁱ[ℝ] Point} {n : Point} {a : ℝ}
    (h : ApexGeometry v hv L hL R b c e n a) (hL2 : L = 2 * altitude v b) {Y : Path}
    (hY : Y ∈ rays v L) (Y0 : Y 0 = v b) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∃ (r : ℕ) (model : Fin (r + 1) → WaveModel) (place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point)
        (image : (j : Fin (r + 1)) → (model j).images.Element) (delay : Fin (r + 1) → ℝ)
        (center : Fin (r + 2) → Point) (O : DirectedOrbit v L),
        UnfoldsTo (fun t => v b + t • n) (r + 1) model place image delay center
            (AffineIsometryEquiv.refl ℝ Point) x ∧
          center 0 = v b + x • n ∧ center (Fin.last (r + 1)) = v b + x • n ∧
          (∀ z, pathMotion (r + 1) model place image z = faceMirror v b z) ∧
          pathSign model image = -1 ∧ (∀ m, 0 < delay m) ∧
          (∀ m, model m = .free ∨ model m = .image 0) ∧ x + x + ∑ m, delay m = L ∧
          O.path 0 = v b + x • n ∧ O.dir = -n ∧
          (∀ m : Fin (r + 1), center m.castSucc = O.path (lateTime L delay m)) ∧
          (∃ d, O.path = timeShift Y d) ∧ O.path x = v b ∧
          HasLinkModels v (Fin.cons (v b + x • n) center) (linkDelay (x + x) delay)
            (linkModels (.edgeProduct R.row.key.angle) model) (linkPlaces e place) ∧
          ∀ z ∈ rays v L, z 0 = O.path 0 →
            (∀ m : Fin (r + 1), z (lateTime L delay m) = O.path (lateTime L delay m)) →
              z = O.path := by
  obtain ⟨hn1, hbn, up, down⟩ := apex_arcs hv hL hL2 hY Y0 h.normal
  obtain ⟨hM, -⟩ := faceMirror_apex hv hL hL2 hY Y0 h.normal
  obtain ⟨H, hH⟩ : ∃ z, z = L / 2 := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  have hHL : L = H + H := by rw [hH]; ring
  rw [← hH] at up down
  obtain ⟨δ, hδ⟩ : ∃ z, z = areaFrozenAngle v L hL R.ρ R.row.key := ⟨_, rfl⟩
  obtain ⟨β, hβk⟩ : ∃ z, z = R.row.key.angle := ⟨_, rfl⟩
  have hβd : β = dihedral v (R.ρ 0) (R.ρ 1) := hβk.trans (row_key_angle_eq_dihedral R)
  have hazi := h.azimuth
  rw [← hδ, ← hβk] at hazi
  have hβm : β ∈ Ioo 0 Real.pi :=
    ⟨hβk ▸ R.row.key.anglePos, hβk ▸ R.row.key.angleLt⟩
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβm.1 hβm.2
  have hper : Function.Periodic Y L := PeriodicRay.periodic hY
  have hlip := lipschitz_of_periodicRay hY
  have hne (i j : Fin 4) (hij : i ≠ j) : R.ρ i ≠ R.ρ j := R.ρ.injective.ne hij
  have h0b : R.ρ 0 ≠ b := by
    rcases h.faces with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hne _ _ (by decide)
  have h1b : R.ρ 1 ≠ b := by
    rcases h.faces with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hne _ _ (by decide)
  have hcover (m : Face) : m = R.ρ 0 ∨ m = R.ρ 1 ∨ m = b ∨ m = c := by
    obtain ⟨i, rfl⟩ := R.ρ.surjective m
    rcases h.faces with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
  have hz0 (m : Face) (hm : m ≠ b) : FourFacePaths.bary v m (v b) = 0 := by
    rw [FourFacePaths.bary_vertex v hv, if_neg hm]
  -- the coordinates of the two faces of the edge along the normal
  have mem (z : Point) : z ∈ (tetrahedronInterior v : Set Point) ↔ ∀ m, 0 < FourFacePaths.bary v m z :=
    ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv z
  have en (t : ℝ) : e (v b + t • n) =
      t • azimuthParts δ R.row.key.Q 0 a := by
    rw [h.placement.apply, add_sub_cancel_left, map_smul, h.coords, hδ]
  have int (t : ℝ) (ht0 : 0 < t) (htH : t ≤ H) (htlt : t < H) :
      v b + t • n ∈ (tetrahedronInterior v : Set Point) := by
    have hQ := R.row.key.Qpos
    obtain ⟨h1, h2⟩ := h.placement.coords (hz0 _ h0b) (hz0 _ h1b) (v b + t • n)
    refine (mem _).mpr fun m => ?_
    rcases hcover m with rfl | rfl | rfl | rfl
    · rw [h1, en]
      refine mul_pos h.placement.pos_i ?_
      have h3 : (t • azimuthParts δ R.row.key.Q 0 a) 1 = t * (R.row.key.Q * Real.sin δ) := by
        simp [azimuthParts]
      rw [h3]
      exact mul_pos ht0 (mul_pos hQ
        (Real.sin_pos_of_pos_of_lt_pi hazi.1 (hazi.2.trans hβm.2)))
    · rw [h2, en, ← hβd]
      refine mul_pos h.placement.pos_j ?_
      have h3 : Real.sin β * (t • azimuthParts δ R.row.key.Q 0 a) 0 -
          Real.cos β * (t • azimuthParts δ R.row.key.Q 0 a) 1 =
          t * (R.row.key.Q * Real.sin (β - δ)) := by
        rw [Real.sin_sub]
        simp [azimuthParts]
        ring
      rw [h3]
      exact mul_pos ht0 (mul_pos hQ (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hazi.2)
        (by linarith [hazi.1, hβm.2])))
    · rw [hbn, sub_pos, ← mul_div_assoc, div_lt_one hL]
      linarith
    · rw [h.cap, en]
      refine mul_pos h.capPos ?_
      have h3 : (t • azimuthParts δ R.row.key.Q 0 a) 2 = t * a := by
        simp [azimuthParts]
      rw [h3]
      exact mul_pos ht0 h.axial
  have int1 (r : ℝ) (h0 : 0 < r) (h1 : r < H) : Y r ∈ (tetrahedronInterior v : Set Point) := by
    rw [up r ⟨h0.le, h1.le⟩]
    exact int r h0 h1.le h1
  have int3 (r : ℝ) (h0 : H < r) (h1 : r < L) : Y r ∈ (tetrahedronInterior v : Set Point) := by
    rw [down r ⟨h0.le, h1.le⟩]
    exact int (L - r) (by linarith) (by linarith) (by linarith)
  have only : ∀ u, Y u = v b → ∃ m : ℤ, u = m * L := by
    intro u hu
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hL u 0
    rw [zero_add] at hm
    obtain ⟨r, hrm⟩ : ∃ z, z = u + m • L := ⟨_, rfl⟩
    have hr : r ∈ Ico 0 L := hrm ▸ hm
    have hrA : Y r = v b := by rw [hrm, hper.zsmul m u, hu]
    have zero (c : ℝ) (heq : v b + c • n = v b) : c = 0 := by
      rw [add_eq_left] at heq
      exact (smul_eq_zero.mp heq).resolve_right fun h0 => by simp [h0] at hn1
    have hr0 : r = 0 := by
      rcases le_or_gt r H with h4 | h4
      · rw [up r ⟨hr.1, h4⟩] at hrA
        exact zero r hrA
      · rw [down r ⟨h4.le, hr.2.le⟩] at hrA
        linarith [zero (L - r) hrA, hr.2]
    refine ⟨-m, ?_⟩
    rw [hr0, zsmul_eq_mul] at hrm
    push_cast
    linarith
  -- radii
  obtain ⟨F, hF⟩ : ∃ z, z = v b + H • n := ⟨_, rfl⟩
  have YH : Y H = F := by rw [hF, up H ⟨hH0.le, le_rfl⟩]
  have hFpos (m : Face) (hm : m ≠ b) : 0 < FourFacePaths.bary v m F := by
    have h1 := hbn (H / 2)
    have h2 : FourFacePaths.bary v m F = 2 * FourFacePaths.bary v m (v b + (H / 2) • n) := by
      have h3 := FourFacePaths.bary_sub v m F (v b)
      have h4 := FourFacePaths.bary_sub v m (v b + (H / 2) • n) (v b)
      rw [hz0 m hm, sub_zero, hF, add_sub_cancel_left, real_inner_smul_right] at h3
      rw [hz0 m hm, sub_zero, add_sub_cancel_left, real_inner_smul_right] at h4
      rw [hF, h3, h4]
      ring
    rw [h2]
    exact mul_pos two_pos ((mem _).mp (int (H / 2) (by positivity) (by linarith) (by linarith)) m)
  have ballF : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball F ρ, ∀ m, m ≠ b → 0 < FourFacePaths.bary v m z := by
    have h1 : IsOpen {z : Point | ∀ m, m ≠ b → 0 < FourFacePaths.bary v m z} := by
      have h2 : {z : Point | ∀ m, m ≠ b → 0 < FourFacePaths.bary v m z} =
          ⋂ m ∈ ({m | m ≠ b} : Set Face), {z | 0 < FourFacePaths.bary v m z} := by
        ext z
        simp
      rw [h2]
      exact (Set.toFinite _).isOpen_biInter fun m _ =>
        isOpen_lt continuous_const (continuous_bary m)
    obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.mp h1 F hFpos
    exact ⟨ρ, hρ, fun z hz => h3 hz⟩
  obtain ⟨ρF, hρF, bF⟩ := ballF
  have hbv : 0 < FourFacePaths.bary v b (v b) := by
    rw [FourFacePaths.bary_vertex v hv, if_pos rfl]
    exact one_pos
  obtain ⟨ρV, hρV, bV⟩ := exists_ball_bary v hbv hbv
  obtain ⟨x₀, hx₀, q1, q2, q3⟩ : ∃ x₀ : ℝ, 0 < x₀ ∧ 8 * x₀ ≤ ρF ∧ 8 * x₀ ≤ ρV ∧ 8 * x₀ ≤ H := by
    refine ⟨min ρF (min ρV H) / 8, div_pos (lt_min hρF (lt_min hρV hH0)) (by norm_num), ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨x₀, hx₀, fun x hx hxx => ?_⟩
  have arcball (p q : ℝ) (hpq : ∀ r ∈ Icc p q, Y r ∈ (tetrahedronInterior v : Set Point)) :
      ∃ ν : ℝ, 0 < ν ∧ ∀ r ∈ Icc p q, Metric.ball (Y r) ν ⊆
        (tetrahedronInterior v : Set Point) :=
    exists_ball_subset (tetrahedronInterior v).isOpen Y.continuous hpq
  obtain ⟨ν1, hν1, n1⟩ := arcball x (H - x) fun r hr =>
    int1 r (by linarith [hr.1]) (by linarith [hr.2])
  obtain ⟨ν3, hν3, n3⟩ := arcball (H + x) (L - x) fun r hr =>
    int3 r (by linarith [hr.1]) (by linarith [hr.2])
  obtain ⟨μ, hμ, μx, μ1, μ3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ x ∧ 2 * μ ≤ ν1 ∧ 2 * μ ≤ ν3 := by
    refine ⟨min x (min ν1 ν3 / 2), lt_min hx (div_pos (lt_min hν1 hν3) two_pos),
      min_le_left _ _, ?_⟩
    have h3 : 2 * min x (min ν1 ν3 / 2) ≤ min ν1 ν3 := by
      linarith [min_le_right x (min ν1 ν3 / 2)]
    exact ⟨h3.trans (min_le_left _ _), h3.trans (min_le_right _ _)⟩
  obtain ⟨M, hMd⟩ : ∃ z, z = faceMirror v b := ⟨_, rfl⟩
  rw [← hMd] at hM ⊢
  have G3 (r : ℝ) (hr : r ∈ Icc H L) : M (Y r) = v b + r • n := by
    rw [down r hr, hM, sub_sub_cancel]
  obtain ⟨Z, hZ⟩ : ∃ z, z = timeShift Y (-x) := ⟨_, rfl⟩
  have hZY (r : ℝ) : Z (r + x) = Y r := by
    rw [hZ, timeShift_apply, add_neg_cancel_right]
  have back (r : ℝ) (hr : r ∈ Icc (-H) 0) : Y r = v b + (-r) • n := by
    rw [← hper r, down (r + L) ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      show L - (r + L) = -r by ring]
  have hYx : Y (-x) = v b + x • n := by
    rw [back (-x) ⟨by linarith, by linarith⟩, neg_neg]
  have hYLx : Y (L - x) = v b + x • n := by
    rw [sub_eq_neg_add, hper (-x), hYx]
  let ray : ℝ → Point := fun r => v b + r • n
  let end_ : Point := v b + x • n
  have tail0 : HasSignedTail v ray (⇑Z) M end_ L x μ ∅ 1 M (L - x) := by
    refine hasSignedTail_end ?_
    exact hM x
  obtain ⟨τ1, tail1, -, m1⟩ := HasSignedTail.stretch (v := v) (x := ⇑Y) (T₁ := H + x)
    (ν := ν3) (by linarith) hμ μ3 tail0 (fun r hr => G3 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr => ⟨n3 r hr, (hZY r).symm⟩)
  obtain ⟨em, hem⟩ := exists_edgePlacement hv h0b.symm (i := b) (j := R.ρ 0) (p := v (R.ρ 1))
    (by rw [FourFacePaths.bary_vertex v hv, if_neg h1b.symm])
    (by rw [FourFacePaths.bary_vertex v hv, if_neg (hne _ _ (by decide))])
  have tail2 := HasSignedTail.mirror (R := ray) (T := H - x) (a₀ := x + x)
    (G := AffineIsometryEquiv.refl ℝ Point) (G' := M) hv hem
    (by rw [FourFacePaths.bary_vertex v hv, if_neg h1b.symm]) (fun z => by rw [hMd]; rfl) (by
      rwa [show H - x + (x + x) = H + x by ring]) (x₀ := Y (H - x))
    (x₁ := Y (H + x)) (up (H - x) ⟨by linarith, by linarith⟩) (by
      rw [show H - x + (x + x) = H + x by ring]
      exact G3 _ ⟨by linarith, by linarith⟩) (by linarith)
    ((mem _).mp (int1 _ (by linarith) (by linarith)) b)
    ((mem _).mp (int3 _ (by linarith) (by linarith)) b) (fun z hz f hf => by
      refine bF z ?_ f hf
      have h3 : dist (Y (H - x)) F ≤ x := by
        rw [← YH]
        exact (dist_le_of_lipschitz hlip _ _).trans_eq (by
          rw [show H - x - H = -x by ring, abs_neg, abs_of_pos hx])
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (Y (H - x)) F]) (hZY _).symm
  obtain ⟨τ3, tail3, s3, m3⟩ := HasSignedTail.stretch (v := v) (x := ⇑Y) (T₁ := x)
    (ν := ν1) (by linarith) hμ μ1 tail2 (fun r hr =>
      up r ⟨by linarith [hr.1], by linarith [hr.2]⟩) (fun r hr => ⟨n1 r hr, (hZY r).symm⟩)
  have t1 : x + x ∈ τ3 := m3
  have t2 : H - x + x ∈ τ3 := s3 (mem_insert _ _)
  have t3 : H + x + x ∈ τ3 := s3 (mem_insert_of_mem _ m1)
  obtain ⟨k, model, place, image, delay, center, hc⟩ := tail3
  have hk : k ≠ 0 := by
    rintro rfl
    have h3 := hc.total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h3
    linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have Z0 : Z 0 = v b + x • n := by rw [hZ, timeShift_apply, zero_add, hYx]
  have Zray : Z ∈ rays v L := hZ ▸ periodicRay_shiftPath hY (-x)
  have Zx : Z x = v b := by rw [hZ, timeShift_apply, add_neg_cancel, Y0]
  have only' : ∀ u, Z u = v b → ∃ m : ℤ, u = x + m * L := by
    intro u hu
    obtain ⟨m, hm⟩ := only (u + -x) (by rwa [hZ, timeShift_apply] at hu)
    exact ⟨m, by linarith⟩
  let O : DirectedOrbit v L :=
    { path := Z
      dir := -n
      radius := x
      mem := Zray
      norm_dir := by rwa [norm_neg]
      radius_pos := hx
      straight := fun u hu => by
        obtain ⟨h3, h4⟩ := abs_lt.mp hu
        have h5 : Z u = Y (u + -x) := by rw [hZ, timeShift_apply]
        rw [h5, Z0, back (u + -x) ⟨by linarith, by linarith⟩]
        module
      least := fun u hu heq => by
        have h3 : Z (x + u) = v b := by
          have h4 := congrArg (fun w : Path => w x) heq
          change Z (x + u) = Z x at h4
          rw [h4, Zx]
        obtain ⟨m, hm⟩ := only' _ h3
        have h5 : u = m * L := by linarith
        have h6 : (0 : ℝ) < m := pos_of_mul_pos_left (h5 ▸ hu.1) hL.le
        have h7 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by rw [one_mul, ← h5]; exact hu.2) hL.le
        have h8 : 0 < m := by exact_mod_cast h6
        have h9 : m < 1 := by exact_mod_cast h7
        omega }
  have hsum : x + x + ∑ m, delay m = L := by
    have h3 := hc.total
    linarith
  have hlast : center (Fin.last (r + 1)) = v b + x • n := hc.last
  have h0c : center 0 = v b + x • n := hc.unfolds.start
  refine ⟨r, model, place, image, delay, center, O, hc.unfolds, h0c, hlast, fun z => ?_,
    hc.sign, hc.pos, hc.kinds, hsum, Z0, rfl, hc.places, ⟨-x, hZ⟩, Zx, ⟨μ, hμ, ?_⟩, ?_⟩
  · have h3 := motionFrom_last (r + 1) (AffineIsometryEquiv.refl ℝ Point) model place image z
    rw [hc.turn] at h3
    exact h3.symm
  · refine fun m => Fin.cases ?_ (fun m => Fin.lastCases ?_ (fun m => ?_) m) m
    · have h3 : linkDelay (x + x) delay 0 = x + x := rfl
      rw [h3, ← hβk]
      change (tetrahedronInterior v : Set Point) ∩ Metric.ball (v b + x • n) (x + x + μ) =
        (WaveModel.edgeProduct β).placedDomain e ∩ Metric.ball (v b + x • n) (x + x + μ)
      refine Set.ext fun z => and_congr_left fun hz => ?_
      have h4 : dist (v b + x • n) (v b) = x := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn1, mul_one,
          Real.norm_of_nonneg hx.le]
      have hzb := (bV z (by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (v b + x • n) (v b)])).1
      obtain ⟨h1, h2⟩ := h.placement.coords (hz0 _ h0b) (hz0 _ h1b) z
      change z ∈ (tetrahedronInterior v : Set Point) ↔ e z ∈ wedgeSet β ∧ 0 < e z 2
      rw [mem, mem_wedgeSet hβm]
      rw [← hβd] at h2
      constructor
      · intro hall
        have p0 := hall (R.ρ 0)
        have p1 := hall (R.ρ 1)
        have pc := hall c
        rw [h1] at p0
        rw [h2] at p1
        rw [h.cap] at pc
        exact ⟨⟨pos_of_mul_pos_right p0 (norm_nonneg _),
          pos_of_mul_pos_right p1 (norm_nonneg _)⟩, pos_of_mul_pos_right pc (norm_nonneg _)⟩
      · rintro ⟨⟨p0, p1⟩, pc⟩ f
        rcases hcover f with rfl | rfl | rfl | rfl
        · rw [h1]
          exact mul_pos h.placement.pos_i p0
        · rw [h2]
          exact mul_pos h.placement.pos_j p1
        · exact hzb
        · rw [h.cap]
          exact mul_pos h.capPos pc
    · have h3 : linkDelay (x + x) delay (Fin.last (r + 1)).succ = 0 := by
        rw [Fin.succ_last]
        exact (linkDelay_facts _ _).2.2
      have h4 : (Fin.cons (v b + x • n) center : Fin (r + 3) → Point) (Fin.last (r + 1)).succ =
          v b + x • n := by rw [Fin.cons_succ, hlast]
      have h5 : linkModels (.edgeProduct R.row.key.angle) model (Fin.last (r + 1)).succ =
          .free := by
        simp only [linkModels, Fin.cons_succ, Fin.snoc_last]
      rw [h3, h4, h5, zero_add]
      have h6 : Metric.ball (v b + x • n) μ ⊆ (tetrahedronInterior v : Set Point) := by
        rw [← hYLx]
        exact (Metric.ball_subset_ball (by linarith)).trans (n3 _ ⟨by linarith, le_rfl⟩)
      rw [inter_eq_right.mpr h6]
      exact (univ_inter _).symm
    · have h3 := (linkDelay_facts (x + x) delay).2.1 m
      have h4 : (Fin.cons (v b + x • n) center : Fin (r + 3) → Point) m.castSucc.succ =
          center m.castSucc := by rw [Fin.cons_succ]
      have h5 : linkModels (.edgeProduct R.row.key.angle) model m.castSucc.succ = model m := by
        simp only [linkModels, Fin.cons_succ, Fin.snoc_castSucc]
      have h6 : linkPlaces e place m.castSucc.succ = place m := by
        simp only [linkPlaces, Fin.cons_succ, Fin.snoc_castSucc]
      rw [h3, h4, h5, h6]
      exact hc.agree m
  · intro z hz z0 zs
    change z = Z
    change z 0 = Z 0 at z0
    change ∀ m : Fin (r + 1), z (lateTime L delay m) = Z (lateTime L delay m) at zs
    have zat (s : ℝ) (hs : s + x ∈ τ3) : z (s + x) = Y s := by
      obtain ⟨m, hm⟩ := hc.times _ hs
      have h3 : lateTime L delay m = s + x := hm
      rw [← h3, zs m, h3, hZY]
    obtain ⟨z', hz'⟩ : ∃ w, w = timeShift z x := ⟨_, rfl⟩
    have z'r : z' ∈ rays v L := hz' ▸ periodicRay_shiftPath hz x
    have z'lip := lipschitz_of_periodicRay z'r
    have z'per : Function.Periodic z' L := PeriodicRay.periodic z'r
    have z'at (s : ℝ) (hs : s + x ∈ τ3) : z' s = Y s := by
      rw [hz', timeShift_apply, zat s hs]
    have z'end : z' (L - x) = Y (L - x) := by
      rw [hz', timeShift_apply, sub_add_cancel]
      have h3 := PeriodicRay.periodic hz 0
      rw [zero_add] at h3
      rw [h3, z0, Z0, hYLx]
    have l1 (c q : ℝ) (hc : c ∈ Icc 0 H) (hq : c + q ∈ Icc 0 H) : Y (c + q) = Y c + q • n := by
      rw [up _ hq, up _ hc]
      module
    have l3 (c q : ℝ) (hc : c ∈ Icc H L) (hq : c + q ∈ Icc H L) :
        Y (c + q) = Y c + q • -n := by
      rw [down _ hq, down _ hc]
      module
    have seg (p q : ℝ) (d : Point) (hd : ‖d‖ = 1) (hpq : p ≤ q) (ha : z' p = Y p)
        (hb : z' q = Y q) (hline : ∀ c s, c ∈ Icc p q → c + s ∈ Icc p q → Y (c + s) = Y c + s • d) :
        ∀ r ∈ Icc p q, z' r = Y r := fun r hr => by
      have h3 (w : ℝ) (hw : w ∈ Icc p q) : Y w = Y p + (w - p) • d := by
        have h4 := hline p (w - p) ⟨le_rfl, hpq⟩ (by rwa [add_sub_cancel])
        rwa [add_sub_cancel] at h4
      rw [h3 r hr]
      exact line_of_lipschitz z'lip hd ha (hb.trans (h3 q ⟨hpq, le_rfl⟩)) r hr
    have w1 := seg x (H - x) n hn1 (by linarith) (z'at x t1) (z'at _ t2)
      (fun c q hc hq => l1 c q ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    -- the far side, from the end of the path
    have w3 := seg (H + x) (L - x) (-n) (by rwa [norm_neg]) (by linarith) (z'at _ t3) z'end
      (fun c q hc hq => l3 c q ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    have cont (σ t₀ δ ℓ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (hℓ : 0 < ℓ) (d : Point)
        (hz' : ∀ q ∈ Icc (-δ) 0, z' (t₀ + σ * q) = Y (t₀ + σ * q))
        (hback : ∀ q ∈ Icc (-δ) 0, Y (t₀ + σ * q) = Y t₀ + q • d)
        (hfor : ∀ q ∈ Icc 0 ℓ, Y (t₀ + σ * q) = Y t₀ + q • d)
        (hin : ∀ q ∈ Ico 0 ℓ, Y (t₀ + σ * q) ∈ (tetrahedronInterior v : Set Point)) :
        z' (t₀ + σ * ℓ) = Y (t₀ + σ * ℓ) := by
      have h3 := continue_line z'r hσ hδ hℓ (p := Y t₀) (d := d)
        (fun q hq => (hz' q hq).trans (hback q hq)) (fun q hq m => by
          rw [← hfor q (Ico_subset_Icc_self hq)]
          exact (mem _).mp (hin q hq) m) ℓ ⟨hℓ.le, le_rfl⟩
      rw [h3, hfor ℓ ⟨hℓ.le, le_rfl⟩]
    have c0 : z' 0 = Y 0 := by
      have line (q : ℝ) (h1 : 0 ≤ x + -1 * q) (h2 : x + -1 * q ≤ H) :
          Y (x + -1 * q) = Y x + q • -n := by
        rw [l1 x (-1 * q) ⟨hx.le, by linarith⟩ ⟨h1, h2⟩]
        module
      have h3 := cont (-1) x (H - x - x) x (Or.inr rfl) (by linarith) hx (-n)
        (fun q hq => w1 _ ⟨by linarith [hq.2], by linarith [hq.1]⟩)
        (fun q hq => line q (by linarith [hq.2]) (by linarith [hq.1]))
        (fun q hq => line q (by linarith [hq.2]) (by linarith [hq.1]))
        (fun q hq => int1 _ (by linarith [hq.2]) (by linarith [hq.1]))
      rwa [show x + -1 * x = 0 by ring] at h3
    have cF : z' H = Y H := by
      have h3 := cont 1 (H - x) (H - x - x) x (Or.inl rfl) (by linarith) hx n
        (fun q hq => w1 _ ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l1 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l1 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact int1 _ (by linarith [hq.1]) (by linarith [hq.2]))
      rwa [one_mul, sub_add_cancel] at h3
    have cL : z' L = Y L := by
      have h3 := cont 1 (L - x) (L - x - (H + x)) x (Or.inl rfl) (by linarith) hx (-n)
        (fun q hq => w3 _ ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l3 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l3 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact int3 _ (by linarith [hq.1]) (by linarith [hq.2]))
      rwa [one_mul, sub_add_cancel] at h3
    have half1 := seg 0 H n hn1 hH0.le c0 cF
      (fun c q hc hq => l1 c q hc hq)
    have half2 := seg H L (-n) (by rwa [norm_neg]) (by linarith) cF cL
      (fun c q hc hq => l3 c q hc hq)
    have all (s : ℝ) : z' s = Y s := by
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hL s 0
      rw [zero_add] at hm
      rw [← z'per.zsmul m s, ← hper.zsmul m s]
      rcases le_or_gt (s + m • L) H with h1 | h1
      · exact half1 _ ⟨hm.1, h1⟩
      · exact half2 _ ⟨h1.le, hm.2.le⟩
    refine ContinuousMap.ext fun s => ?_
    have h1 := all (s - x)
    rw [hz', timeShift_apply, sub_add_cancel] at h1
    rw [h1, hZ, timeShift_apply, sub_eq_add_neg]

end HearingTetrahedra.Wave.RowEvaluation
