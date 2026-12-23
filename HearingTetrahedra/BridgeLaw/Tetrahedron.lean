import HearingTetrahedra.BridgeLaw.Maximum
import HearingTetrahedra.BridgeLaw.Moments
import HearingTetrahedra.BridgeLaw.SimplexVolume

/-!
# The bridge law of a tetrahedron

For a nondegenerate tetrahedron the slopes of the barycentric coordinates are the
normalized face steps of `HeatReadings.step`, and the Lebesgue measure of the
interior is `TetraGram.volume`.  The finite cyclic identity, the dyadic limit and
the readings of the volume, the law and the exponential moments are stated here in
these terms.
-/

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory
open HearingTetrahedra.HeatReadings HearingTetrahedra.TetraGram
open OpenProblems.QEDM009
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeLaw

/-- The vertices of a nondegenerate tetrahedron as an affine basis. -/
def tetraBasis (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) : AffineBasis (Fin 4) ℝ Point where
  toFun := v
  ind' := hv
  tot' := by
    rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp

/-- The open simplex of the vertex basis is the interior of the closed tetrahedron. -/
theorem openSimplex_tetraBasis (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    openSimplex (tetraBasis v hv) = interior (tetra v) := rfl

/-- The Lebesgue measure of the interior is the triple-product volume. -/
theorem volume_interior_tetra (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    MeasureTheory.volume.real (interior (tetra v)) = TetraGram.volume v := by
  have h := volume_openSimplex (tetraBasis v hv)
  have hm : (edgeMatrix (tetraBasis v hv)).det = signedContent v := by
    rw [signedContent, triple_product_eq_det, ← Matrix.det_transpose]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [openSimplex_tetraBasis, hm] at h
  rw [h, TetraGram.volume]
  norm_num [Nat.factorial]

/-- The normalized face step is the scaled cofactor vector, for either orientation. -/
theorem step_eq (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (i : Fin 4) :
    HeatReadings.step v i = (-(signedContent v)⁻¹) • normal v i := by
  have h0 := signedContent_ne_zero v hv
  rw [HeatReadings.step, TetraGram.volume]
  congr 1
  split_ifs with h
  · rw [abs_of_pos h]
    field_simp
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) h0)]
    field_simp

/-- The slope of each barycentric coordinate is the normalized face step. -/
theorem slope_tetraBasis (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (i : Fin 4) (z : Point) :
    slope (tetraBasis v hv) i z = ⟪HeatReadings.step v i, z⟫ := by
  have h0 := signedContent_ne_zero v hv
  have h : slope (tetraBasis v hv) i = (innerSL ℝ (HeatReadings.step v i)).toLinearMap := by
    refine ((tetraBasis v hv).basisOf 0).ext fun k => ?_
    rw [AffineBasis.basisOf_apply]
    have hc : slope (tetraBasis v hv) i (tetraBasis v hv k -ᵥ tetraBasis v hv 0) =
        -((if i = k then 1 else 0) - (if i = 0 then 1 else 0)) := by
      rw [slope, LinearMap.neg_apply, AffineMap.linearMap_vsub, AffineBasis.coord_apply,
        AffineBasis.coord_apply]
      rfl
    rw [hc]
    change _ = ⟪HeatReadings.step v i, v k - v 0⟫
    rw [step_eq v hv, real_inner_smul_left, normal_inner_sub]
    split_ifs <;> field_simp <;> ring
  rw [h]
  rfl

/-- The kernel in three dimensions with its usual exponent. -/
theorem gaussKernel_point (s : ℝ) (x : Point) :
    gaussKernel s x =
      (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * s)) := by
  rw [gaussKernel, finrank_euclideanSpace_fin, Nat.cast_ofNat, neg_div]

/-- Sum over the four faces of the maximum of the projected bridge on the grid
with `n` steps in unit time. -/
def tetraGridMax (v : Fin 4 → Point) (n : ℕ) (ω : BridgeSpace Point) : ℝ :=
  ∑ i, ⨆ j : Fin n, ⟪HeatReadings.step v i, bridge ((j : ℝ) / n) ω⟫

/-- Sum over the four faces of the projected bridge maxima, as a supremum over dyadic grids. -/
def tetraMax (v : Fin 4 → Point) (ω : BridgeSpace Point) : ℝ := ⨆ k : ℕ, tetraGridMax v (2 ^ k) ω

/-- The grid maximum of the vertex basis is the one written with face steps. -/
theorem gridMax_tetraBasis (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (n : ℕ) :
    gridMax (tetraBasis v hv) n = tetraGridMax v n := by
  funext ω
  simp only [gridMax, totalMax, faceMax, tetraGridMax, slope_tetraBasis]

/-- The bridge maximum of the vertex basis is the one written with face steps. -/
theorem bridgeMax_tetraBasis (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    bridgeMax (tetraBasis v hv) = tetraMax v := by
  funext ω
  simp only [bridgeMax, gridMax_tetraBasis, tetraMax]

/-- The tetrahedral bridge maximum is measurable. -/
theorem measurable_tetraMax (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    Measurable (tetraMax v) := by
  rw [← bridgeMax_tetraBasis v hv]
  exact measurable_bridgeMax _

/-- The tetrahedral bridge maximum is nonnegative. -/
theorem tetraMax_nonneg (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (ω : BridgeSpace Point) :
    0 ≤ tetraMax v ω := by
  rw [← bridgeMax_tetraBasis v hv]
  exact bridgeMax_nonneg _ ω

/-- The dyadic grid maxima increase, and almost surely they converge to the bridge maximum. -/
theorem tetraGridMax_increases (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    (∀ ω, Monotone fun k : ℕ => tetraGridMax v (2 ^ k) ω) ∧
      ∀ᵐ ω ∂bridgeProb Point,
        Tendsto (fun k : ℕ => tetraGridMax v (2 ^ k) ω) atTop (𝓝 (tetraMax v ω)) := by
  have h1 := monotone_gridMax (tetraBasis v hv)
  have h2 := ae_tendsto_gridMax (tetraBasis v hv)
  simp only [gridMax_tetraBasis, bridgeMax_tetraBasis] at h1 h2
  exact ⟨h1, h2⟩

/-- The tetrahedral bridge maximum has a sub-Gaussian tail. -/
theorem tetraMax_tail (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → bridgeProb Point {ω | r < tetraMax v ω} ≤
      ENNReal.ofReal (8 * Real.exp (-(c * r ^ 2))) := by
  refine ⟨tailRate (tetraBasis v hv), tailRate_pos _, fun r hr => ?_⟩
  have h := measure_bridgeMax_gt_le (tetraBasis v hv) hr
  rw [bridgeMax_tetraBasis, Fintype.card_fin,
    show (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 by norm_num] at h
  exact h

/-- Every exponential moment of nonnegative rate is finite. -/
theorem integrable_exp_tetraMax (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) {r : ℝ}
    (hr : 0 ≤ r) : Integrable (fun ω => Real.exp (r * tetraMax v ω)) (bridgeProb Point) := by
  obtain ⟨c, hc, h⟩ := tetraMax_tail v hv
  exact integrable_exp_of_tail (measurable_tetraMax v hv) (tetraMax_nonneg v hv) hc (by norm_num)
    h hr

/-- The dyadic cyclic Gaussian integrals over a tetrahedron converge. -/
theorem tendsto_cyclicIntegral_tetra (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun k : ℕ => cyclicIntegral (interior (tetra v)) (t / (2 ^ k : ℕ)) (2 ^ k)) atTop
      (𝓝 ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * (TetraGram.volume v *
        ∫ ω, max (1 - √t * tetraMax v ω) 0 ^ 3 ∂bridgeProb Point))) := by
  have h := tendsto_cyclicIntegral (tetraBasis v hv) ht
  rwa [finrank_euclideanSpace_fin, bridgeMax_tetraBasis, openSimplex_tetraBasis,
    volume_interior_tetra v hv, Nat.cast_ofNat] at h

/-- Equality of the truncated cubic functions of two tetrahedra gives equality of
their volumes and of the laws of their bridge maxima. -/
theorem volume_and_law_eq (v w : Fin 4 → Point) (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (h : ∀ t : ℝ, 0 < t →
      TetraGram.volume v * ∫ ω, max (1 - √t * tetraMax v ω) 0 ^ 3 ∂bridgeProb Point =
        TetraGram.volume w * ∫ ω, max (1 - √t * tetraMax w ω) 0 ^ 3 ∂bridgeProb Point) :
    TetraGram.volume v = TetraGram.volume w ∧
      (bridgeProb Point).map (tetraMax v) = (bridgeProb Point).map (tetraMax w) :=
  scale_and_law_eq (volume_pos v hv) (volume_pos w hw) (measurable_tetraMax v hv)
    (measurable_tetraMax w hw) (tetraMax_nonneg v hv) (tetraMax_nonneg w hw) h

/-- If a function is the limit of the dyadic cyclic Gaussian integrals at every positive
time, then its readings are the volume, the distribution function and the
exponential moments of the bridge maximum. -/
theorem readings_of_cyclic_limit (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) {h : ℝ → ℝ}
    (hh : ∀ t : ℝ, 0 < t →
      Tendsto (fun k : ℕ => cyclicIntegral (interior (tetra v)) (t / (2 ^ k : ℕ)) (2 ^ k)) atTop
        (𝓝 (h t))) :
    readVolume h = TetraGram.volume v ∧
      (∀ u : ℝ, readCdf h u = (bridgeProb Point).real {ω | tetraMax v ω ≤ u}) ∧
      ∀ N : ℕ, readMoment h N =
        ∫ ω, Real.exp (√(N : ℝ) * tetraMax v ω) ∂bridgeProb Point := by
  have hc : IsCubicHeat h (TetraGram.volume v) (bridgeProb Point) (tetraMax v) := fun t ht =>
    tendsto_nhds_unique (hh t ht) (tendsto_cyclicIntegral_tetra v hv ht)
  have hX := measurable_tetraMax v hv
  have h0 := tetraMax_nonneg v hv
  have hV := (volume_pos v hv).ne'
  exact ⟨readVolume_eq hX h0 hc, readCdf_eq hV hX h0 hc, fun N =>
    readMoment_eq hV hX h0 hc N (integrable_exp_tetraMax v hv (Real.sqrt_nonneg _))⟩

end HearingTetrahedra.BridgeLaw
