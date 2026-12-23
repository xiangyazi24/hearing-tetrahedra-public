import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.FirstArrival.FirstClock
import HearingTetrahedra.Wave.FirstArrival.FirstClockPair

/-!
# The first active time and the altitudes

At every vertex of a tetrahedron of a wave type the first active time is less than twice the
altitude, unless two of the three opening angles at the vertex are right angles. A closed ray
through a vertex is at least as long as twice the altitude. Up to the first active time only
vertices with two right angles can therefore be met.
-/

noncomputable section

open Set InnerProductGeometry
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.FirstArrival
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v w : Fin 4 → Point}

/-- One of the edges at the vertex `j` has a face that is orthogonal to the two other faces through
the vertex. -/
def ProductVertex (v : Fin 4 → Point) (j : Fin 4) : Prop :=
  ∃ i k l : Fin 4, i ≠ j ∧ k ≠ j ∧ l ≠ j ∧ i ≠ k ∧ i ≠ l ∧ k ≠ l ∧
    dihedral v i k = Real.pi / 2 ∧ dihedral v i l = Real.pi / 2

/-- For shapes without diametral winners the first active time is less than twice every altitude,
except at product vertices. -/
theorem firstActive_lt_altitude_of_nonDiametral (hv : AffineIndependent ℝ v) (hn : NonDiametral v)
    (j : Fin 4) :
    firstActive v < ((2 * altitude v j : ℝ) : WithTop ℝ) ∨ ProductVertex v j := by
  have hb := firstActive_le_two_mul_min_of_nonDiametral hv hn
  by_cases hj : min (minAltitude v) (width v) < altitude v j
  · refine Or.inl (hb.trans_lt (WithTop.coe_lt_coe.mpr ?_))
    linarith
  have hj' := le_min_iff.mp (not_lt.mp hj)
  let ρ := Equiv.swap 0 j
  have hw : AffineIndependent ℝ (v ∘ ρ) := hv.comp_embedding ρ.toEmbedding
  have hnw : NonDiametral (v ∘ ρ) := (nonDiametral_permute v hv ρ).mpr hn
  have hzero : altitude (v ∘ ρ) 0 = altitude v j := by
    rw [altitude_permute v hv ρ, Equiv.swap_apply_left]
  have hp : 0 < altitude v j := by
    rw [altitude]
    exact inv_pos.mpr (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv j))
  have hc : 0 < (altitude v j)⁻¹ := inv_pos.mpr hp
  have hu := affineIndependent_smul (v ∘ ρ) hw hc
  have hnu := (nonDiametral_smul (v ∘ ρ) hw hc).mpr hnw
  have hone : altitude ((altitude v j)⁻¹ • (v ∘ ρ)) 0 = 1 := by
    rw [altitude_smul _ hw hc, hzero, inv_mul_cancel₀ hp.ne']
  have hwu : 1 ≤ width ((altitude v j)⁻¹ • (v ∘ ρ)) := by
    rw [width_smul _ hw hc, width_permute v hv ρ, ← div_eq_inv_mul, le_div_iff₀ hp, one_mul]
    exact hj'.2
  rcases firstActive_lt_two_or_twoRightDots hu hone hwu
    (by simpa only [normalSlack, CumulativeOrders.AltitudeOrders.normalSlack, altitudeNormals,
      altitudeBaseNormal, Equiv.refl_apply] using hnu.pos_slack (Equiv.refl _)) with
    hlt | ⟨i, k, l, hik, hil, hkl, h1, h2⟩
  · left
    obtain ⟨L, _, hL⟩ := exists_firstActive_of_nonDiametral hw hnw
    have hne : {t | FeasibleTriangle (v ∘ ρ) t}.Nonempty := by
      by_contra h
      have h1 : firstActive (v ∘ ρ) = ⊤ := by simp [firstActive, h]
      rw [h1] at hL
      exact WithTop.coe_ne_top hL.symm
    rw [firstActive_smul _ hw hc hne, hL, ← WithTop.coe_mul] at hlt
    have hlt' : (altitude v j)⁻¹ * L < 2 := WithTop.coe_lt_coe.mp hlt
    rw [← firstActive_permute v hv ρ, hL]
    apply WithTop.coe_lt_coe.mpr
    rwa [← div_eq_inv_mul, div_lt_iff₀ hp] at hlt'
  · right
    have hinner (a b : Fin 3) (h : ⟪altitudeNormals ((altitude v j)⁻¹ • (v ∘ ρ)) a,
        altitudeNormals ((altitude v j)⁻¹ • (v ∘ ρ)) b⟫ = 0) :
        dihedral v (ρ a.succ) (ρ b.succ) = Real.pi / 2 := by
      apply NonzeroPairChart.dihedral_eq_right_of_inner_zero hv
      simp only [altitudeNormals] at h
      rw [grad_smul _ hw hc, grad_smul _ hw hc, real_inner_smul_left, real_inner_smul_right,
        grad_permute v hv ρ, grad_permute v hv ρ] at h
      have h3 : ((altitude v j)⁻¹)⁻¹ ≠ 0 := inv_ne_zero hc.ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3)).resolve_left h3
    have hne (a : Fin 3) : ρ a.succ ≠ j := fun h => by
      rw [← Equiv.swap_apply_left 0 j] at h
      exact Fin.succ_ne_zero a (ρ.injective h)
    have hd {a b : Fin 3} (h : a ≠ b) : ρ a.succ ≠ ρ b.succ := fun h1 =>
      h (Fin.succ_injective _ (ρ.injective h1))
    exact ⟨ρ i.succ, ρ k.succ, ρ l.succ, hne i, hne k, hne l, hd hik, hd hil, hd hkl,
      hinner i k h1, hinner i l h2⟩

/-- In the comparison domain the squared least half-length times each squared normal is less than
one. -/
theorem NonzeroPairChart.dOff_sq_mul_lt (C : NonzeroPairChart w) (j : Fin 4) :
    C.dOff ^ 2 * ‖grad w j‖ ^ 2 < 1 := by
  have hx := C.hx0
  have hy := C.hy0
  obtain ⟨hu, _, hv, _⟩ := C.uv_bounds
  have hU := C.U_pos
  have hH := C.hH
  have hDp := C.D_pos
  have huy : C.u ≤ C.y := by
    have := C.hxy
    simp only [NonzeroPairChart.u]
    linarith
  have hvx : C.v ≤ C.x := by
    have := C.hxy
    simp only [NonzeroPairChart.v]
    linarith
  have hUe : C.U = C.x * C.v + C.u * C.y + 2 * C.H := by
    simp only [NonzeroPairChart.U, NonzeroPairChart.u, NonzeroPairChart.v]
    ring
  have hD : C.D < C.x * C.y * C.u * C.v := by
    simp only [NonzeroPairChart.D]
    nlinarith [mul_pos hH hH]
  have hT : 0 < C.x * C.y * C.U := by positivity
  have hsq : C.dOff ^ 2 = 1 + C.D / (C.x * C.y * C.U) := by
    rw [NonzeroPairChart.dOff, Real.sq_sqrt]
    · rfl
    · rw [NonzeroPairChart.rhoSq]
      positivity
  have key {n : ℝ} (hn : 0 < n) (h : n * (C.x * C.y * C.u * C.v) ≤ (1 - n) * (C.x * C.y * C.U)) :
      C.dOff ^ 2 * n < 1 := by
    have h1 : n * C.D < (1 - n) * (C.x * C.y * C.U) := (mul_lt_mul_of_pos_left hD hn).trans_le h
    have h2 : n * (C.D / (C.x * C.y * C.U)) < 1 - n := by
      rw [← mul_div_assoc, div_lt_iff₀ hT]
      exact h1
    rw [hsq]
    linarith
  have hux : 1 - C.x = C.u := rfl
  have hvy : 1 - C.y = C.v := rfl
  have hxu : 1 - C.u = C.x := by simp only [NonzeroPairChart.u]; ring
  have hyv : 1 - C.v = C.y := by simp only [NonzeroPairChart.v]; ring
  have p1 : 0 < C.x * C.v := by positivity
  have p2 : 0 < C.u * C.y := by positivity
  rcases C.four.cases j with rfl | rfl | rfl | rfl
  · rw [C.norm_a]
    refine key hx ?_
    rw [hux, hUe]
    have : 0 ≤ C.x * C.y * C.u * (C.u * C.y + 2 * C.H) := by positivity
    nlinarith
  · rw [C.norm_b, hux]
    refine key hu ?_
    rw [hxu, hUe]
    have h1 : C.u * C.v * C.u ≤ C.x * (C.u * C.y) := by
      nlinarith [mul_le_mul hvx huy hu.le hx.le]
    have h2 : 0 ≤ C.x * (C.x * C.v + 2 * C.H) := by positivity
    have h3 : 0 < C.x * C.y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show C.u * C.v * C.u ≤
      C.x * (C.x * C.v + C.u * C.y + 2 * C.H) by nlinarith) h3.le]
  · rw [C.norm_c]
    refine key hy ?_
    rw [hvy, hUe]
    have : 0 ≤ C.x * C.y * C.v * (C.x * C.v + 2 * C.H) := by positivity
    nlinarith
  · rw [C.norm_d, hvy]
    refine key hv ?_
    rw [hyv, hUe]
    have h1 : C.u * C.v * C.v ≤ C.y * (C.x * C.v) := by
      nlinarith [mul_le_mul hvx huy hu.le hx.le]
    have h3 : 0 < C.x * C.y := by positivity
    have h2 : 0 ≤ C.y * (C.u * C.y + 2 * C.H) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show C.u * C.v * C.v ≤
      C.y * (C.x * C.v + C.u * C.y + 2 * C.H) by nlinarith) h3.le]

/-- On the hinge the squared least half-length times each squared normal is less than one. -/
theorem NonzeroPairChart.dHinge_sq_mul_lt (C : NonzeroPairChart w) (hh : C.H = C.u * C.v) (j : Fin 4) :
    C.dHinge ^ 2 * ‖grad w j‖ ^ 2 < 1 := by
  have key {n : ℝ} (h : n < C.U) : C.dHinge ^ 2 * n < 1 := by
    rw [C.dHinge_sq, ← div_eq_inv_mul, div_lt_one C.U_pos]
    exact h
  rcases C.four.cases j with rfl | rfl | rfl | rfl
  · rw [C.norm_a]
    exact key (C.hinge_x_lt_U hh)
  · rw [C.norm_b]
    exact key C.U_gt_u
  · rw [C.norm_c]
    exact key (C.hinge_y_lt_U hh)
  · rw [C.norm_d]
    exact key C.U_gt_v

/-- A normalized partition chart has a first active time less than twice every altitude. -/
theorem NonzeroPairChart.firstActive_lt_altitude (C : NonzeroPairChart w) (j : Fin 4) :
    firstActive w < ((2 * altitude w j : ℝ) : WithTop ℝ) := by
  have hg : 0 < ‖grad w j‖ := norm_pos_iff.mpr (FirstActive.grad_ne_zero C.independent j)
  have key {d : ℝ} (h : d ^ 2 * ‖grad w j‖ ^ 2 < 1) : 2 * d < 2 * altitude w j := by
    rw [altitude]
    have h1 : (d * ‖grad w j‖) ^ 2 < 1 := by rwa [mul_pow]
    have h2 : d * ‖grad w j‖ < 1 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h1)).2
    have h3 : d < ‖grad w j‖⁻¹ := by rwa [← one_div, lt_div_iff₀ hg]
    linarith
  by_cases hh : C.H = C.u * C.v
  · rw [C.firstActive_hinge hh]
    exact WithTop.coe_lt_coe.mpr (key (NonzeroPairChart.dHinge_sq_mul_lt C hh j))
  · rw [C.firstActive_off_hinge hh]
    exact WithTop.coe_lt_coe.mpr (key (NonzeroPairChart.dOff_sq_mul_lt C j))

/-- For a partition shape the first active time is less than twice every altitude. -/
theorem firstActive_lt_altitude_of_partition (hv : AffineIndependent ℝ v)
    (hh : (HearingTetrahedra.ContactTypes.SupportLabel.pair false).Holds v)
    (hd : NonzeroPairComparisonDomain v) (j : Fin 4) :
    firstActive v < ((2 * altitude v j : ℝ) : WithTop ℝ) := by
  obtain ⟨L, _, hL⟩ := exists_firstActive_of_pair hv hh hd
  obtain ⟨s, hs, ⟨C⟩⟩ := NonzeroPairTransport.nonzeroPairChartTransport v hv hh hd
  have h1 := NonzeroPairChart.firstActive_lt_altitude C j
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra h
    have h1 : firstActive v = ⊤ := by simp [firstActive, h]
    rw [h1] at hL
    exact WithTop.coe_ne_top hL.symm
  rw [firstActive_smul v hv hs hne, hL, ← WithTop.coe_mul, altitude_smul v hv hs] at h1
  have h2 : s * L < 2 * (s * altitude v j) := WithTop.coe_lt_coe.mp h1
  rw [hL]
  apply WithTop.coe_lt_coe.mpr
  nlinarith

/-- For every wave type the first active time is less than twice every altitude, except at product
vertices. -/
theorem firstActive_lt_altitude (hv : AffineIndependent ℝ v) (hs : WaveShape v) (j : Fin 4) :
    firstActive v < ((2 * altitude v j : ℝ) : WithTop ℝ) ∨ ProductVertex v j := by
  obtain ⟨l, hl, hh, hd⟩ := hs
  match l, hl, hh, hd with
  | .interior k, _, hh, _ =>
    exact firstActive_lt_altitude_of_nonDiametral hv
      (HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv k hh) j
  | .triangle true, _, hh, _ =>
    exact firstActive_lt_altitude_of_nonDiametral hv
      (HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv hh) j
  | .pair false, _, hh, hd =>
    exact Or.inl (firstActive_lt_altitude_of_partition hv hh (hd rfl) j)

end HearingTetrahedra.Wave.ImageEvaluation
