import HearingTetrahedra.BridgeLaw.Tetrahedron
import HearingTetrahedra.ContactRate.Limit
import HearingTetrahedra.ContactRate.GridTransfer

/-!
# Exponential moments of the tetrahedral bridge maximum

Along the powers of two, the moment of order `N` of the bridge maximum of a
nondegenerate tetrahedron lies between two positive multiples of
`exp (N R ^ 2) * N ^ ((r + 1) / 2)`.  Here `R` is the cumulative radius and `r` is
the largest number of contacts of a maximizing order.
-/

noncomputable section

open Filter MeasureTheory Module WithLp
open HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.ContactRate

/-- The normalized face step has the coordinates used on the grid. -/
theorem step_eq_normalCoordinate (v : Fin 4 → Point) (i : Fin 4) :
    HeatReadings.step v i = toLp 2 (normalCoordinate v i) := by
  ext r
  change HeatReadings.step v i r = normalCoordinate v i r
  simp only [HeatReadings.step, normalCoordinate, AreaNormals.outwardAreaVector,
    AreaNormals.areaVector, normal, PiLp.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The scaled grid maximum is the score of the grid increments. -/
theorem sqrt_mul_tetraGridMax (v : Fin 4 → Point) (N : ℕ) {n : ℕ} (hn : n ≠ 0)
    (ω : BridgeSpace Point) :
    √(N : ℝ) * tetraGridMax v n ω =
      score (fun i => (toLp 2 (normalCoordinate v i) : Point)) (gridIncrement N n ω) := by
  rw [tetraGridMax, score, Finset.mul_sum, loop_gridIncrement _ hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _)]
  simp only [step_eq_normalCoordinate, real_inner_smul_right]

/-- The exponential moment of the scaled grid maximum as an integral over increments. -/
theorem lintegral_exp_tetraGridMax (v : Fin 4 → Point) {N L : ℕ} (hN : 0 < N) (hL : 0 < L) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (√(N : ℝ) * tetraGridMax v (N * L) ω)) ∂bridgeProb Point =
      ∫⁻ d, ENNReal.ofReal (Real.exp
        (score (fun i => (toLp 2 (normalCoordinate v i) : Point)) d))
          ∂Measure.pi (fun _ : Fin (N * L) => gaussMeasure Point (1 / L)) := by
  have hn : N * L ≠ 0 := (Nat.mul_pos hN hL).ne'
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have he : (1 : ℝ) / L = (N : ℝ) / ((N * L : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [he, ← map_gridIncrement hN' hn, lintegral_map (measurable_exp_score _)
    (measurable_gridIncrement _ _)]
  simp only [sqrt_mul_tetraGridMax v N hn]

/-- The exponential moment of the bridge maximum. -/
def bridgeMoment (v : Fin 4 → Point) (N : ℕ) : ℝ :=
  ∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point

/-- The bridge moment as an extended nonnegative integral. -/
theorem ofReal_bridgeMoment (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (N : ℕ) :
    ENNReal.ofReal (bridgeMoment v N) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (√(N : ℝ) * tetraMax v ω)) ∂bridgeProb Point :=
  ofReal_integral_eq_lintegral_ofReal (integrable_exp_tetraMax v hv (Real.sqrt_nonneg _))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)

/-- The grid moment is at most the bridge moment at a dyadic index. -/
theorem gridMoment_le_bridgeMoment (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (e : ℕ) :
    gridMoment (2 ^ e) (normalCoordinate v) ≤ bridgeMoment v (2 ^ e) := by
  have hN : 0 < 2 ^ e := by positivity
  have h1 := gridMoment_le (N := 2 ^ e) (normalCoordinate v)
  have h2 := lintegral_exp_tetraGridMax v (L := 1) hN one_pos
  rw [Nat.cast_one, div_one, Nat.mul_one] at h2
  rw [← h2] at h1
  have h3 : 0 ≤ bridgeMoment v (2 ^ e) := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [← ENNReal.ofReal_le_ofReal_iff h3, ofReal_bridgeMoment v hv]
  refine h1.trans (lintegral_mono_ae ?_)
  obtain ⟨hmono, hlim⟩ := tetraGridMax_increases v hv
  filter_upwards [hlim] with ω hω
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((hmono ω).ge_of_tendsto hω e) (Real.sqrt_nonneg _)))

/-- The bridge moment at a dyadic index is bounded by the sum over sampling times. -/
theorem bridgeMoment_le (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (e : ℕ) :
    bridgeMoment v (2 ^ e) ≤ cellConstant (fun i => (toLp 2 (normalCoordinate v i) : Point)) *
      ∑ t, Real.exp (GridGaussian.energy (gridCoeff (N := 2 ^ e) (normalCoordinate v) t)) := by
  have hN : 0 < 2 ^ e := by positivity
  let B : ℝ := cellConstant (fun i => (toLp 2 (normalCoordinate v i) : Point)) *
      ∑ t, Real.exp (GridGaussian.energy (gridCoeff (N := 2 ^ e) (normalCoordinate v) t))
  have hB : 0 ≤ B := mul_nonneg (cellConstant_pos _).le
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hgrid (j : ℕ) : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (√((2 ^ e : ℕ) : ℝ) * tetraGridMax v (2 ^ (e + j)) ω)) ∂bridgeProb Point ≤
        ENNReal.ofReal B := by
    have h := lintegral_exp_score_le (N := 2 ^ e) (L := 2 ^ j) hN (by positivity)
      (fun i => (toLp 2 (normalCoordinate v i) : Point))
    rw [← lintegral_exp_tetraGridMax v hN (by positivity), ← pow_add] at h
    simp only [B, energy_gridCoeff]
    exact h
  obtain ⟨-, hlim⟩ := tetraGridMax_increases v hv
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_bridgeMoment v hv]
  have hmeas (j : ℕ) : Measurable fun ω => ENNReal.ofReal
      (Real.exp (√((2 ^ e : ℕ) : ℝ) * tetraGridMax v (2 ^ (e + j)) ω)) := by
    simp only [sqrt_mul_tetraGridMax v (2 ^ e) (pow_ne_zero (e + j) two_ne_zero)]
    exact (measurable_exp_score _).comp (measurable_gridIncrement _ _)
  calc _ = ∫⁻ ω, liminf (fun j : ℕ => ENNReal.ofReal
        (Real.exp (√((2 ^ e : ℕ) : ℝ) * tetraGridMax v (2 ^ (e + j)) ω))) atTop
          ∂bridgeProb Point := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        have h1 : Tendsto (fun j : ℕ => tetraGridMax v (2 ^ (e + j)) ω) atTop
            (𝓝 (tetraMax v ω)) := by
          simpa only [add_comm e] using (tendsto_add_atTop_iff_nat e).mpr hω
        exact (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
          (h1.const_mul (√((2 ^ e : ℕ) : ℝ))))).liminf_eq.symm
    _ ≤ liminf (fun j : ℕ => ∫⁻ ω, ENNReal.ofReal
        (Real.exp (√((2 ^ e : ℕ) : ℝ) * tetraGridMax v (2 ^ (e + j)) ω)) ∂bridgeProb Point)
          atTop := lintegral_liminf_le hmeas
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
        liminf_le_liminf (Eventually.of_forall hgrid)
    _ = _ := liminf_const _

/-- The bridge moments at dyadic indices have the exponential rate given by the
cumulative radius and the power given by the largest contact number. -/
theorem bridgeMoment_rate (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ e : ℕ,
      c * contactScale v (2 ^ e) ≤ bridgeMoment v (2 ^ e) ∧
        bridgeMoment v (2 ^ e) ≤ C * contactScale v (2 ^ e) := by
  obtain ⟨c, _, hc, _, hl⟩ := grid_contact_rate v hv
  obtain ⟨A, hA, hu⟩ := physical_anchor_upper v hv
  have hK := cellConstant_pos fun i => (toLp 2 (normalCoordinate v i) : Point)
  refine ⟨c, _, hc, mul_pos hK hA, fun e => ⟨?_, ?_⟩⟩
  · exact (hl (2 ^ e) (by positivity)).1.trans (gridMoment_le_bridgeMoment v hv e)
  · refine (bridgeMoment_le v hv e).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu (2 ^ e) (by positivity)) hK.le

end HearingTetrahedra.ContactRate
