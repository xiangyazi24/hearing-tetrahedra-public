import HearingTetrahedra.BridgeGerm.LeadingTerm
import HearingTetrahedra.BridgeGerm.TetraOrders
import HearingTetrahedra.HeatTrace.BridgeReading

/-!
# The leading coefficient of a tetrahedron with four contacts

For every nondegenerate tetrahedron the normalized exponential moments of the bridge maximum
converge to the four-contact coefficient whose multiplicity is the Gaussian mass of the cones of
admissible displacements.  If a maximizing order has four contacts, the squared radius and the
four-contact coefficient are therefore read from the heat trace.
-/

noncomputable section

open Filter MeasureTheory WithLp
open HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw HearingTetrahedra.ContactTypes
open HearingTetrahedra.HeatReadings
open scoped ENNReal RealInnerProductSpace Topology Matrix

namespace HearingTetrahedra.BridgeGerm

/-- The matrix whose columns are the last three face steps. -/
def stepMatrix (v : Fin 4 → Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => HeatReadings.step v j.succ i

/-- The face steps are dual to the edges from the first vertex. -/
theorem stepMatrix_transpose_mul (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    (stepMatrix v)ᵀ * edgeMatrix v = -1 := by
  ext i j
  have h : ⟪HeatReadings.step v i.succ, v j.succ - v 0⟫ = if i = j then -1 else 0 := by
    rw [BridgeLaw.step_eq v hv, real_inner_smul_left, normal_inner_sub]
    have h0 := signedContent_ne_zero v hv
    simp only [Fin.succ_inj, Fin.succ_ne_zero, if_false, sub_zero]
    split_ifs
    · field_simp
    · simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  refine Eq.trans (Eq.trans ?_ h) (by split_ifs <;> simp)
  rfl

/-- The determinant of the face steps is the inverse of six times the volume. -/
theorem abs_det_stepMatrix (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    |(stepMatrix v).det| = (6 * TetraGram.volume v)⁻¹ := by
  have hm : (edgeMatrix v).det = signedContent v := by
    rw [signedContent, triple_product_eq_det, ← Matrix.det_transpose]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := congrArg Matrix.det (stepMatrix_transpose_mul v hv)
  rw [Matrix.det_mul, Matrix.det_transpose, hm, Matrix.det_neg, Matrix.det_one] at h
  have h1 := congrArg abs h
  rw [abs_mul] at h1
  norm_num at h1
  rw [TetraGram.volume, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
  exact eq_inv_of_mul_eq_one_left h1

/-- The last three face steps are linearly independent. -/
theorem linearIndependent_faceStep (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    LinearIndependent ℝ fun j : Fin 3 => HeatReadings.step v j.succ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun x => ⟪x, v j.succ - v 0⟫) hg
  simp only [sum_inner, inner_zero_left, real_inner_smul_left] at h
  have h0 := signedContent_ne_zero v hv
  have h1 (i : Fin 3) : ⟪HeatReadings.step v i.succ, v j.succ - v 0⟫ = if i = j then -1 else 0 := by
    rw [BridgeLaw.step_eq v hv, real_inner_smul_left, normal_inner_sub]
    simp only [Fin.succ_inj, Fin.succ_ne_zero, if_false, sub_zero]
    split_ifs
    · field_simp
    · simp
  simpa [h1] using h

/-- The full Gaussian integral of the quadratic form of the face steps. -/
theorem lintegral_directionWeight_faceStep (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∫⁻ z : Fin 3 → ℝ, directionWeight (HeatReadings.step v) z =
      ENNReal.ofReal (6 * TetraGram.volume v * √Real.pi ^ 3) := by
  have hV := volume_pos v hv
  have hd := abs_det_stepMatrix v hv
  have h0 : (stepMatrix v).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hd
    exact (inv_pos.mpr (by positivity : 0 < 6 * TetraGram.volume v)).ne hd
  refine (lintegral_exp_neg_directions (b := fun j => HeatReadings.step v j.succ) h0).trans ?_
  change ENNReal.ofReal (|(stepMatrix v).det|⁻¹ * _) = _
  rw [hd, inv_inv]

/-- The multiplicity is finite. -/
theorem coneMultiplicity_ne_top (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    coneMultiplicity v hv ≠ ⊤ := by
  classical
  refine ENNReal.sum_ne_top.mpr fun k _ => ?_
  split_ifs
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (coneMass_le_one _)
  · exact ENNReal.zero_ne_top

/-- The multiplicity is positive when a maximizing row has four contacts. -/
theorem coneMultiplicity_pos (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (h : FourOn v) :
    0 < coneMultiplicity v hv := by
  classical
  obtain ⟨k, hk, hs⟩ := h
  have hfin : ∫⁻ z : Fin 3 → ℝ, directionWeight (HeatReadings.step v) z ≠ ⊤ := by
    rw [lintegral_directionWeight_faceStep v hv]
    exact ENNReal.ofReal_ne_top
  have h1 : 0 < if ContributingRow v k then coneMass (rowBall v hv k) else 0 := by
    rw [if_pos ⟨hk, hs⟩]
    exact coneMass_pos _ hfin
  exact h1.trans_le (Finset.single_le_sum (f := fun k =>
    if ContributingRow v k then coneMass (rowBall v hv k) else 0) (fun _ _ => zero_le)
      (Finset.mem_univ k))

/-- The product of the squared lengths of the face steps. -/
theorem prod_norm_faceStep_sq (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∏ i, ‖HeatReadings.step v i‖ ^ 2 =
      CumulativeOrders.faceAreaProduct v ^ 2 / (3 * TetraGram.volume v) ^ 8 := by
  simp only [norm_faceStep v hv, CumulativeOrders.faceAreaProduct, Fin.prod_univ_four]
  ring

/-- The face steps do not vanish. -/
theorem faceStep_ne_zero (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (i : Fin 4) :
    HeatReadings.step v i ≠ 0 := by
  have hV := volume_pos v hv
  rw [← norm_pos_iff, norm_faceStep v hv]
  exact div_pos (faceArea_pos v hv i) (by positivity)

/-- The balls of the representative orders and their reversals. -/
def orientedBall (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) : ∀ p : Fin 3 × Bool,
    EnclosingBall fun l : Fin (3 + 1) => orderPoint (HeatReadings.step v) (orderEquiv p) l
  | (k, false) => rowBall v hv k
  | (k, true) => reversedBall (sum_faceStep v hv) (rowBall v hv k)

/-- An enclosing ball for every order of the faces. -/
def orderBall (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) : ∀ σ : Equiv.Perm (Fin 3),
    EnclosingBall fun l : Fin (3 + 1) => orderPoint (HeatReadings.step v) σ l :=
  Equiv.piCongrLeft (fun σ : Equiv.Perm (Fin 3) =>
    EnclosingBall fun l : Fin (3 + 1) => orderPoint (HeatReadings.step v) σ l) orderEquiv
      (orientedBall v hv)

/-- The balls of the enumerated orders. -/
theorem orderBall_apply (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (p : Fin 3 × Bool) :
    orderBall v hv (orderEquiv p) = orientedBall v hv p :=
  Equiv.piCongrLeft_apply_apply _ _ _ p

/-- The radii are at most the cumulative radius. -/
theorem radius_orderBall_le (v : Fin 4 → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm (Fin 3)) : (orderBall v hv σ).radius ≤ Rigidity.cumulativeRadius v := by
  obtain ⟨⟨k, o⟩, rfl⟩ := orderEquiv.surjective σ
  rw [orderBall_apply]
  cases o
  · exact radius_rowBall_le v hv k
  · exact (radius_reversedBall (sum_faceStep v hv) (rowBall v hv k)).trans_le
      (radius_rowBall_le v hv k)

/-- The normalized moments converge in the extended nonnegative numbers. -/
theorem tendsto_lintegral_tetra (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    Tendsto (fun N : ℕ => (ENNReal.ofReal (N * √N ^ 3))⁻¹ *
      (ENNReal.ofReal (Real.exp (-(N * Rigidity.cumulativeRadius v ^ 2))) *
        ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (HeatReadings.step v i) ω))
          ∂bridgeProb Point)) atTop
      (𝓝 (ENNReal.ofReal
        (fourCoeff (TetraGram.volume v) (coneMultiplicity v hv).toReal
          (CumulativeOrders.faceAreaProduct v)))) := by
  classical
  have ha := sum_faceStep v hv
  have hV := volume_pos v hv
  have h := tendsto_moment (by norm_num) ha (faceStep_ne_zero v hv)
    (linearIndependent_faceStep v hv) (orderBall v hv) (radius_orderBall_le v hv)
  convert h using 2
  have hfin : ∫⁻ z : Fin 3 → ℝ, directionWeight (HeatReadings.step v) z ≠ ⊤ := by
    rw [lintegral_directionWeight_faceStep v hv]
    exact ENNReal.ofReal_ne_top
  rw [← Equiv.sum_comp orderEquiv]
  simp only [orderBall_apply]
  rw [Fintype.sum_prod_type]
  have h1 (k : Fin 3) : ∑ o, ∫⁻ z, orderDensity (orientedBall v hv (k, o)) (Rigidity.cumulativeRadius v) z =
      2 * ∫⁻ z, orderDensity (rowBall v hv k) (Rigidity.cumulativeRadius v) z := by
    rw [Fintype.sum_bool, two_mul]
    congr 1
    exact lintegral_orderDensity_reversedBall ha (rowBall v hv k) _
  simp only [h1]
  simp only [lintegral_orderDensity _ _ hfin, hasFullContact_rowBall]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  change _ = 2 * (_ * coneMultiplicity v hv)
  rw [lintegral_directionWeight_faceStep v hv,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => sq_nonneg _, prod_norm_faceStep_sq v hv,
    ← ENNReal.ofReal_toReal (coneMultiplicity_ne_top v hv), ENNReal.toReal_ofReal
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ^ (3 / 2 : ℝ) = √Real.pi ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [fourCoeff, hpi]
  ring

/-- The moments of the bridge maximum in terms of the maxima along the face steps. -/
theorem lintegral_faceStep_eq (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (N : ℕ) :
    ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (HeatReadings.step v i) ω))
      ∂bridgeProb Point =
        ENNReal.ofReal (∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_tetraMax v hv (Real.sqrt_nonneg _))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  refine lintegral_congr_ae ((tetraMax_ae_eq v hv).mono fun ω hω => ?_)
  beta_reduce
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  rw [hω, Finset.mul_sum]

/-- **The leading coefficient of the bridge moments.** -/
theorem tendsto_bridge_moment (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    Tendsto (fun N : ℕ => Real.exp (-(N * Rigidity.cumulativeRadius v ^ 2)) *
      (∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point) / (N * √N ^ 3)) atTop
      (𝓝 (fourCoeff (TetraGram.volume v) (coneMultiplicity v hv).toReal
        (CumulativeOrders.faceAreaProduct v))) := by
  have hV := volume_pos v hv
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (tendsto_lintegral_tetra v hv)
  rw [ENNReal.toReal_ofReal (by unfold fourCoeff; positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := lintegral_faceStep_eq v hv N
  have h2 : 0 ≤ ∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  rw [Function.comp_apply, h1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal h2, inv_mul_eq_div]

end HearingTetrahedra.BridgeGerm
