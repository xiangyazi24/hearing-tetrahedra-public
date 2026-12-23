import HearingTetrahedra.Wave.OrbitCover.RowMirrorTriangle
import HearingTetrahedra.Wave.RowEvaluation.FrontPole

/-!
# The centre of the running arm of an optical two-mirror row

The two sides of the least triangle at the active edge lie inside the dihedral angle. Their
azimuths are the frozen angle plus and minus `arctan c₀`, so `arctan c₀` is smaller than the
frozen angle. For an optical row the frozen angle is a pole, and two optical conditions cannot
hold together: the centre of the running arm is not a pole.
-/

noncomputable section

open Set WithLp Matrix
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.FirstArrival
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The side of the least triangle towards the first mirror face points into the first active
half-space. -/
theorem side_pos_of_mirrorTriangle {v : Face → Point} {i j k l : Face} {A B P Q : Point}
    {κ L : ℝ} (T : MirrorTriangle v i j k l A B P Q κ L) {p q : ℝ}
    (hp : p * ‖grad v k‖ ^ 2 = ⟪grad v k, grad v l⟫)
    (hq : q * ‖grad v l‖ ^ 2 = ⟪grad v k, grad v l⟫) :
    0 < (p + 2 * p * q - 1) * ⟪grad v i, grad v k⟫ - (1 + q) * ⟪grad v i, grad v l⟫ := by
  have hg : ‖grad v k‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (OrbitCover.grad_ne_zero T.independent k))
  have hh : ‖grad v l‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (OrbitCover.grad_ne_zero T.independent l))
  obtain ⟨a, b, ha, -, -, -, h1, -⟩ := T.side_directions
  set w : Point := (p + 2 * p * q - 1) • grad v k - (1 + q) • grad v l with hw
  have hchord : unfoldedChord v k l A = (2 * κ * (1 + p)) • grad v k -
      (2 * κ * (1 + q)) • grad v l := by
    have e1 : 2 * (κ * (‖grad v k‖ ^ 2 + ⟪grad v k, grad v l⟫)) / ‖grad v k‖ ^ 2 =
        2 * κ * (1 + p) := by
      rw [← hp, div_eq_iff hg]
      ring
    have e2 : 2 * (κ * (‖grad v l‖ ^ 2 + ⟪grad v k, grad v l⟫)) / ‖grad v l‖ ^ 2 =
        2 * κ * (1 + q) := by
      rw [← hq, div_eq_iff hh]
      ring
    rw [unfoldedChord_eq, T.A_k_eq, T.A_l_eq, e1, e2]
  have hinner : ⟪grad v k, unfoldedChord v k l A⟫ =
      2 * κ * ‖grad v k‖ ^ 2 * (1 - p * q) := by
    rw [hchord, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hp]
    ring
  have hrefl : unfoldedChord v k l A -
      (2 * ⟪grad v k, unfoldedChord v k l A⟫ / ‖grad v k‖ ^ 2) • grad v k = (2 * κ) • w := by
    have hc : 2 * ⟪grad v k, unfoldedChord v k l A⟫ / ‖grad v k‖ ^ 2 =
        4 * κ * (1 - p * q) := by
      rw [hinner, div_eq_iff hg]
      ring
    rw [hc, hchord, hw]
    module
  rw [hrefl, smul_smul] at h1
  have h2 : P - A = (a * (L⁻¹ * (2 * κ))) • w := by
    have h3 := congrArg (a • ·) h1
    rwa [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, smul_smul] at h3
  have h4 := T.P_off_i
  have h5 := bary_sub v i P A
  rw [T.A_i, sub_zero, h2, real_inner_smul_right] at h5
  rw [h5] at h4
  have hL := T.pos
  have hκ := T.scale
  have h6 := pos_of_mul_pos_right h4 (show 0 ≤ a * (L⁻¹ * (2 * κ)) by positivity)
  rwa [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at h6

/-- The azimuths of the two sides of the least triangle are inside the dihedral angle:
`arctan c₀` is smaller than the frozen angle. -/
theorem arctan_c₀_lt_frozen {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} (R : PhysicalRow v hv L hL) (hC : R.row.owner = .c3) {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v (R.ρ 0) (R.ρ 1) (R.ρ 2) (R.ρ 3) A B P Q κ L) :
    Real.arctan R.row.key.c₀ < areaFrozenAngle v L hL R.ρ R.row.key := by
  set w := periodVertices v L hL with hwdef
  have hwi : AffineIndependent ℝ w := affineIndependent_periodVertices hv L hL
  set a : Face → Vec := fun m => baryNormal w (R.ρ m) with ha
  set Q' := R.row.key.Q with hQdef
  set σ := R.row.key.skew with hσdef
  have hQ0 : 0 < Q' := R.row.key.Qpos
  have hQ1 : Q' < 1 := by
    have hs := R.row.shape
    simp only [hC] at hs
    exact hs
  have hc : 0 < 2 / L := by positivity
  have hgrad (m : Face) : toLp 2 (baryNormal w m) = -((L / 2) • grad v m) := by
    have h1 : grad w m = (2 / L)⁻¹ • grad v m := grad_smul v hv hc m
    rw [baryNormal_eq_outwardGradient w hwi, CumulativeOrders.outwardGradient, toLp_ofLp, h1, inv_div]
  have hg (m : Face) : grad v (R.ρ m) = (-(2 / L)) • toLp 2 (a m) := by
    rw [ha, hgrad, smul_neg, neg_smul, neg_neg, smul_smul, div_mul_div_comm, mul_comm L 2,
      div_self (by positivity), one_smul]
  have hdot (m n : Face) : ⟪grad v (R.ρ m), grad v (R.ρ n)⟫ = (2 / L) ^ 2 * (a m ⬝ᵥ a n) := by
    rw [hg, hg, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    ring
  have hself (m : Face) : ‖grad v (R.ρ m)‖ ^ 2 = (2 / L) ^ 2 * (a m ⬝ᵥ a m) := by
    rw [← real_inner_self_eq_norm_sq, hdot]
  have pos (m : Face) : 0 < len (a m) := rowArea_pos R m
  have posq (m : Face) : 0 < a m ⬝ᵥ a m := by
    rw [← len_sq]
    exact pow_pos (pos m) 2
  have bal : a 0 + a 1 + (a 2 + a 3) = 0 := by
    have h1 := bary_balance w R.ρ
    rw [ha, ← h1]
    abel
  set c := a 2 ⬝ᵥ a 2 with hcdef
  set d := a 3 ⬝ᵥ a 3 with hddef
  set s := a 2 ⬝ᵥ a 3 with hsdef
  have hc0 : 0 < c := posq 2
  have hd0 : 0 < d := posq 3
  set p := s / c with hpdef
  set q := s / d with hqdef
  have hp : p * ‖grad v (R.ρ 2)‖ ^ 2 = ⟪grad v (R.ρ 2), grad v (R.ρ 3)⟫ := by
    rw [hself, hdot, hpdef, ← hcdef, ← hsdef]
    field_simp
  have hq : q * ‖grad v (R.ρ 3)‖ ^ 2 = ⟪grad v (R.ρ 2), grad v (R.ρ 3)⟫ := by
    rw [hself, hdot, hqdef, ← hddef, ← hsdef]
    field_simp
  set α₂ := a 0 ⬝ᵥ a 2 with h2def
  set α₃ := a 0 ⬝ᵥ a 3 with h3def
  have hL2 : 0 < (2 / L) ^ 2 := by positivity
  have E1 : 0 < (p + 2 * p * q - 1) * α₂ - (1 + q) * α₃ := by
    have h1 := side_pos_of_mirrorTriangle T hp hq
    rw [hdot, hdot, ← h2def, ← h3def] at h1
    refine pos_of_mul_pos_right (a := (2 / L) ^ 2) ?_ hL2.le
    linear_combination h1
  have E2 : 0 < (q + 2 * q * p - 1) * α₃ - (1 + p) * α₂ := by
    have h1 := side_pos_of_mirrorTriangle T.swapMirror (p := q) (q := p)
      (by rw [hq, real_inner_comm]) (by rw [hp, real_inner_comm])
    rw [hdot, hdot, ← h2def, ← h3def] at h1
    refine pos_of_mul_pos_right (a := (2 / L) ^ 2) ?_ hL2.le
    linear_combination h1
  have hQ : len (a 2 + a 3) = Q' := by
    rw [hQdef, row_key_Q]
  have hQs : Q' = Real.sin (opening (a 2) (a 3)) := by
    rw [← hQ]
    exact (tetrahedron_key w hwi R.ρ R.s R.t R.radial R.measured).1
  have hV : (a 2 ⨯₃ a 3) ⬝ᵥ (a 2 ⨯₃ a 3) = c * d * Q' ^ 2 := by
    rw [← len_sq, cross_open _ _ (pos 2) (pos 3), ← hQs, mul_pow, mul_pow, len_sq, len_sq]
  have hs2 : s ^ 2 = c * d * (1 - Q' ^ 2) := by
    have h1 := hV
    rw [cross_dot_cross, dotProduct_comm (a 3) (a 2), ← hcdef, ← hddef, ← hsdef] at h1
    linear_combination -h1
  have hpq : p * q = 1 - Q' ^ 2 := by
    rw [hpdef, hqdef]
    field_simp
    linear_combination hs2
  set α := a 0 ⬝ᵥ (a 0 + a 1) with hαdef
  have hX : a 0 + a 1 = -(a 2 + a 3) := eq_neg_of_add_eq_zero_left bal
  have hα : α = -(α₂ + α₃) := by
    rw [hαdef, hX, dotProduct_neg, dotProduct_add, ← h2def, ← h3def]
  set Y := (p + p * q) * α₂ - (q + p * q) * α₃ with hYdef
  have hsum : 0 < Q' ^ 2 * α - Y := by
    have h1 : Q' ^ 2 * α - Y = (q + 2 * q * p - 1) * α₃ - (1 + p) * α₂ := by
      rw [hα, hYdef]
      linear_combination -(α₂ + α₃) * hpq
    rwa [h1]
  have hdiff : 0 < Q' ^ 2 * α + Y := by
    have h1 : Q' ^ 2 * α + Y = (p + 2 * p * q - 1) * α₂ - (1 + q) * α₃ := by
      rw [hα, hYdef]
      linear_combination -(α₂ + α₃) * hpq
    rwa [h1]
  have hY : Y ^ 2 < (Q' ^ 2 * α) ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  have hα0 : 0 < α := by
    have h1 : 0 < Q' ^ 2 * α := by linarith
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  set U := (a 0 ⨯₃ a 1) ⬝ᵥ (a 0 ⨯₃ a 1) with hUdef
  set W := (a 0 ⨯₃ a 1) ⬝ᵥ (a 2 ⨯₃ a 3) with hWdef
  have h1a : a 1 = -(a 0 + a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← bal]
    abel
  have hW : W = -(α₂ * (s + d)) + α₃ * (c + s) := by
    rw [hWdef, cross_dot_cross, ← h2def, ← h3def, h1a, neg_dotProduct, neg_dotProduct,
      add_dotProduct, add_dotProduct, add_dotProduct, add_dotProduct, ← h2def, ← h3def,
      dotProduct_comm (a 3) (a 2), ← hcdef, ← hddef, ← hsdef]
    ring
  have hYW : Y * (c * d) = -(s * W) := by
    have e1 : p * c = s := by rw [hpdef]; field_simp
    have e2 : q * d = s := by rw [hqdef]; field_simp
    rw [hYdef, hW]
    linear_combination (α₂ * d * (1 + q) - α₃ * s) * e1 +
      (α₂ * s - α₃ * c * (1 + p)) * e2
  have hUpos : 0 < U := by
    rw [hUdef, ← len_sq, cross_open _ _ (pos 0) (pos 1)]
    have h1 : 0 < Real.sin (opening (a 0) (a 1)) := by
      have h2 := Real.sin_pos_of_pos_of_lt_pi R.row.key.anglePos R.row.key.angleLt
      rwa [row_key_angle R] at h2
    exact pow_pos (mul_pos (mul_pos (pos 0) (pos 1)) h1) 2
  have hσ : σ = edgeSkew (a 0) (a 1) (a 2) (a 3) := by
    rw [hσdef, R.key_computed]
    rfl
  have hV0 : 0 < c * d * Q' ^ 2 := by positivity
  have hW2 : W ^ 2 = (1 - σ ^ 2) * U * (c * d * Q' ^ 2) := by
    have h1 : σ ^ 2 * (U * (c * d * Q' ^ 2)) = U * (c * d * Q' ^ 2) - W ^ 2 := by
      rw [hσ, edgeSkew, div_pow, mul_pow, len_sq, len_sq, len_sq, ← hUdef, hV,
        div_mul_cancel₀ _ (mul_pos hUpos hV0).ne', cross_dot_cross, ← hUdef, hV,
        dotProduct_comm (a 2 ⨯₃ a 3), ← hWdef]
      ring
    linear_combination h1
  have hσ1 : σ ≤ 1 := by
    rw [hσ]
    exact skew_le_one _ _ _ _
  have hσ0 : 0 ≤ σ := by
    rw [hσ, edgeSkew]
    exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hc₀ : (R.row.key.c₀ * Q') ^ 2 = (1 - Q' ^ 2) * (1 - σ ^ 2) := by
    have h1 : 0 ≤ (1 - Q' ^ 2) * (1 - σ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hQ0.le hQ1.le))
        (sub_nonneg.mpr (pow_le_one₀ hσ0 hσ1))
    rw [Key.c₀, ← hQdef, ← hσdef, div_mul_cancel₀ _ hQ0.ne', Real.sq_sqrt h1]
  have hY2 : Y ^ 2 = (Q' ^ 2) ^ 2 * (R.row.key.c₀ ^ 2 * U) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 (mul_pos hc0 hd0).ne') ?_
    rw [← mul_pow, hYW, neg_sq, mul_pow, hs2, hW2]
    rw [mul_pow] at hc₀
    linear_combination (-(c ^ 2 * d ^ 2 * Q' ^ 2 * U)) * hc₀
  have hmain : R.row.key.c₀ ^ 2 * U < α ^ 2 := by
    rw [hY2, mul_pow] at hY
    exact lt_of_mul_lt_mul_left hY (sq_nonneg _)
  set δ := areaFrozenAngle v L hL R.ρ R.row.key with hδ
  have hchart := abs_lt.mp R.frozen_chart
  rw [← hδ] at hchart
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo hchart
  have h00 : len (a 0) ^ 2 = a 0 ⬝ᵥ a 0 := len_sq _
  have hsin : Real.sin δ * (len (a 0) * Q') = α := by
    have h1 := row_frozen_sin R
    have h2 := dot_cos (a 0) (a 1) (pos 0) (pos 1)
    rw [← hδ, ← hQdef] at h1
    change _ = (len (a 0) - len (a 1) * Real.cos R.row.key.angle) / Q' at h1
    rw [row_key_angle R] at h1
    change _ = (len (a 0) - len (a 1) * Real.cos (opening (a 0) (a 1))) / Q' at h1
    rw [h1, hαdef, dotProduct_add, ← h00]
    field_simp
    linear_combination -h2
  have hUX : U = (len (a 0) * Q') ^ 2 - α ^ 2 := by
    have h11 : a 1 ⬝ᵥ a 1 = Q' ^ 2 - 2 * α + a 0 ⬝ᵥ a 0 := by
      have h1 : Q' ^ 2 = (a 0 + a 1) ⬝ᵥ (a 0 + a 1) := by
        rw [hX, neg_dotProduct_neg, ← len_sq, hQ]
      rw [h1, hαdef]
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm (a 1) (a 0)]
      ring
    have h01 : a 0 ⬝ᵥ a 1 = α - a 0 ⬝ᵥ a 0 := by
      rw [hαdef, dotProduct_add]
      ring
    rw [hUdef, cross_dot_cross, dotProduct_comm (a 1) (a 0), h11, h01, mul_pow, h00]
    ring
  have hlt : R.row.key.c₀ * Real.cos δ < Real.sin δ := by
    have hpos : 0 < len (a 0) * Q' := mul_pos (pos 0) hQ0
    have hsin0 : 0 < Real.sin δ := pos_of_mul_pos_left (hsin ▸ hα0) hpos.le
    have h1 : U = (Real.cos δ * (len (a 0) * Q')) ^ 2 := by
      rw [hUX, ← hsin]
      linear_combination -(len (a 0) * Q') ^ 2 * Real.sin_sq_add_cos_sq δ
    have h2 : (R.row.key.c₀ * Real.cos δ * (len (a 0) * Q')) ^ 2 <
        (Real.sin δ * (len (a 0) * Q')) ^ 2 := by
      rw [hsin]
      rw [h1] at hmain
      linear_combination hmain
    have h3 := abs_lt_of_sq_lt_sq h2 (mul_pos hsin0 hpos).le
    exact lt_of_mul_lt_mul_right ((le_abs_self _).trans_lt h3) hpos.le
  have h1 : R.row.key.c₀ < Real.tan δ := by
    rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos]
  have h2 := Real.arctan_strictMono h1
  rwa [Real.arctan_tan hchart.1 hchart.2] at h2

end HearingTetrahedra.Wave.RowEvaluation
