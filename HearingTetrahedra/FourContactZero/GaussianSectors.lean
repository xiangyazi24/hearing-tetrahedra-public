import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Gaussian measures of wedges

A wedge is the set of combinations of three directions with nonnegative coefficients at two of them.
Reflections and null hyperplanes give the exact Gaussian measure of a half-space, of two complementary
wedges, of the three wedges of a closed triangle, and a strict bound for an acute wedge.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.FourContactZero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The measure with the rotation-invariant Gaussian density. -/
def gaussMeasure : Measure V :=
  volume.withDensity fun y => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))

/-- The Gaussian measure of a set. -/
theorem gaussMeasure_apply (S : Set V) :
    gaussMeasure V S = ∫⁻ y in S, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) :=
  withDensity_apply' _ S

/-- Isometries preserve the Gaussian measure. -/
theorem gaussMeasure_preimage (e : V ≃ₗᵢ[ℝ] V) (S : Set V) :
    gaussMeasure V (e ⁻¹' S) = gaussMeasure V S := by
  have h := e.measurePreserving.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))) S
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [gaussMeasure_apply, gaussMeasure_apply]
  exact h

/-- The central reflection preserves the Gaussian measure. -/
theorem gaussMeasure_neg (S : Set V) : gaussMeasure V {y | -y ∈ S} = gaussMeasure V S :=
  gaussMeasure_preimage (LinearIsometryEquiv.neg ℝ) S

/-- Hyperplanes have Gaussian measure zero. -/
theorem gaussMeasure_hyperplane {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) : gaussMeasure V {y | φ y = 0} = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  refine Measure.addHaar_submodule volume (LinearMap.ker φ) fun h => hφ (LinearMap.ext fun y => ?_)
  have hy : y ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp hy

/-- Nonempty open sets have positive Gaussian measure. -/
theorem gaussMeasure_pos {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) : gaussMeasure V U ≠ 0 := by
  intro h
  have h1 : (volume : Measure V) ≪ gaussMeasure V :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (Filter.Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  exact (hU.measure_pos volume hne).ne' (h1 h)

/-- A hyperplane divides the measure of a set. -/
theorem gaussMeasure_split {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (S : Set V) :
    gaussMeasure V {y | y ∈ S ∧ 0 ≤ φ y} + gaussMeasure V {y | y ∈ S ∧ φ y ≤ 0} =
      gaussMeasure V S := by
  have hcont : Continuous φ := φ.continuous_of_finiteDimensional
  have hm : MeasurableSet {y | 0 ≤ φ y} := (isClosed_le continuous_const hcont).measurableSet
  rw [← measure_inter_add_sdiff S hm]
  congr 1
  refine le_antisymm ?_ (measure_mono fun y hy => ⟨hy.1, (not_le.mp hy.2).le⟩)
  have hsub : {y | y ∈ S ∧ φ y ≤ 0} ⊆ (S \ {y | 0 ≤ φ y}) ∪ {y | φ y = 0} := fun y hy => by
    rcases hy.2.lt_or_eq with h | h
    · exact Or.inl ⟨hy.1, not_le.mpr h⟩
    · exact Or.inr h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [gaussMeasure_hyperplane hφ, add_zero]

/-- A half-space has half of the measure. -/
theorem two_mul_gaussMeasure_halfspace {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    2 * gaussMeasure V {y | 0 ≤ φ y} = gaussMeasure V univ := by
  have h1 := gaussMeasure_split hφ univ
  have h2 : gaussMeasure V {y | φ y ≤ 0} = gaussMeasure V {y | 0 ≤ φ y} := by
    rw [← gaussMeasure_neg {y | 0 ≤ φ y}]
    congr 1
    ext y
    simp only [mem_ofPred_eq, map_neg, neg_nonneg]
  simp only [mem_univ, true_and] at h1
  rw [h2, ← two_mul] at h1
  exact h1

/-- A right angle has a quarter of the measure. -/
theorem four_mul_gaussMeasure_quadrant {e f : V} (he : e ≠ 0) (hf : f ≠ 0) (h : ⟪e, f⟫ = 0) :
    4 * gaussMeasure V {y | 0 ≤ ⟪e, y⟫ ∧ 0 ≤ ⟪f, y⟫} = gaussMeasure V univ := by
  have hne {e : V} (he : e ≠ 0) : (innerSL ℝ e : V →L[ℝ] ℝ).toLinearMap ≠ 0 := by
    intro h
    have h1 := LinearMap.congr_fun h e
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.zero_apply,
      inner_self_eq_zero] at h1
    exact he h1
  have h1 := two_mul_gaussMeasure_halfspace (hne he)
  have h2 := gaussMeasure_split (hne hf) {y | 0 ≤ ⟪e, y⟫}
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, mem_ofPred_eq] at h1 h2
  let ρ := (ℝ ∙ f)ᗮ.reflection
  have hρe : ρ e = e := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h)
  have hρf : ρ f = -f := Submodule.reflection_orthogonalComplement_singleton_eq_neg f
  have h3 : gaussMeasure V {y | 0 ≤ ⟪e, y⟫ ∧ ⟪f, y⟫ ≤ 0} =
      gaussMeasure V {y | 0 ≤ ⟪e, y⟫ ∧ 0 ≤ ⟪f, y⟫} := by
    rw [← gaussMeasure_preimage ρ {y | 0 ≤ ⟪e, y⟫ ∧ 0 ≤ ⟪f, y⟫}]
    congr 1
    ext y
    have h4 : ⟪e, ρ y⟫ = ⟪e, y⟫ := by
      rw [← ρ.inner_map_map e y, hρe]
    have h5 : ⟪f, ρ y⟫ = -⟪f, y⟫ := by
      rw [← ρ.inner_map_map f y, hρf, inner_neg_left, neg_neg]
    simp only [mem_ofPred_eq, mem_preimage, h4, h5, neg_nonneg]
  rw [h3, ← two_mul] at h2
  rw [← h1, ← h2, ← mul_assoc]
  norm_num

/-- The combinations of three directions with nonnegative coefficients at the last two. -/
def wedge (D U W : V) : Set V := {y | ∃ r s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ r • D + s • U + t • W = y}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A wedge in coordinates. -/
theorem exists_wedge_coordinates (hdim : Module.finrank ℝ V = 3) {D U W : V}
    (hind : LinearIndependent ℝ ![D, U, W]) : ∃ φ ψ : V →ₗ[ℝ] ℝ, (∀ r s t : ℝ,
      φ (r • D + s • U + t • W) = s ∧ ψ (r • D + s • U + t • W) = t) ∧
        ∀ y, ∃ r : ℝ, y = r • D + φ y • U + ψ y • W := by
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by rw [hdim, Fintype.card_fin])
  have hb0 : b 0 = D := by simp [b]
  have hb1 : b 1 = U := by simp [b]
  have hb2 : b 2 = W := by simp [b]
  have hrepr (r s t : ℝ) (i : Fin 3) : b.coord i (r • D + s • U + t • W) = ![r, s, t] i := by
    rw [← hb0, ← hb1, ← hb2]
    simp only [map_add, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
    fin_cases i <;> simp
  refine ⟨b.coord 1, b.coord 2, fun r s t => ⟨hrepr r s t 1, hrepr r s t 2⟩, fun y => ⟨b.coord 0 y, ?_⟩⟩
  have h := b.sum_repr y
  rw [Fin.sum_univ_three, hb0, hb1, hb2] at h
  exact h.symm

/-- **Complementary wedges.**  A wedge and the wedge with one reversed direction fill a half-space. -/
theorem two_mul_gaussMeasure_supplementary (hdim : Module.finrank ℝ V = 3) {D U W : V}
    (hind : LinearIndependent ℝ ![D, U, W]) :
    2 * (gaussMeasure V (wedge D U W) + gaussMeasure V (wedge D U (-W))) = gaussMeasure V univ := by
  obtain ⟨φ, ψ, hφψ, hex⟩ := exists_wedge_coordinates hdim hind
  have hφ : φ ≠ 0 := fun h => by simpa [h] using (hφψ 0 1 0).1
  have hψ : ψ ≠ 0 := fun h => by simpa [h] using (hφψ 0 0 1).2
  have h1 : wedge D U W = {y | y ∈ {y | 0 ≤ φ y} ∧ 0 ≤ ψ y} := by
    ext y
    constructor
    · rintro ⟨r, s, t, hs, ht, rfl⟩
      exact ⟨hs.trans_eq (hφψ r s t).1.symm, ht.trans_eq (hφψ r s t).2.symm⟩
    · rintro ⟨hs, ht⟩
      obtain ⟨r, hr⟩ := hex y
      exact ⟨r, φ y, ψ y, hs, ht, hr.symm⟩
  have h2 : wedge D U (-W) = {y | y ∈ {y | 0 ≤ φ y} ∧ ψ y ≤ 0} := by
    ext y
    constructor
    · rintro ⟨r, s, t, hs, ht, rfl⟩
      have h3 := hφψ r s (-t)
      rw [neg_smul, ← smul_neg] at h3
      exact ⟨hs.trans_eq h3.1.symm, h3.2.trans_le (neg_nonpos.mpr ht)⟩
    · rintro ⟨hs, ht⟩
      obtain ⟨r, hr⟩ := hex y
      exact ⟨r, φ y, -ψ y, hs, neg_nonneg.mpr ht, by rw [smul_neg, neg_smul, neg_neg]; exact hr.symm⟩
  rw [h1, h2, gaussMeasure_split hψ, two_mul_gaussMeasure_halfspace hφ]

/-- **The wedges of a closed triangle.**  Three directions with sum in the axis give three wedges that fill
a half-space, up to central reflections. -/
theorem two_mul_gaussMeasure_triangle (hdim : Module.finrank ℝ V = 3) {D U W X : V}
    (hind : LinearIndependent ℝ ![D, U, W]) (hsum : D + U + W + X = 0) :
    2 * (gaussMeasure V (wedge D U (-W)) + gaussMeasure V (wedge D U (-X)) +
      gaussMeasure V (wedge D W (-X))) = gaussMeasure V univ := by
  obtain ⟨φ, ψ, hφψ, hex⟩ := exists_wedge_coordinates hdim hind
  have hψφ : ψ - φ ≠ 0 := fun h => by
    have h1 := LinearMap.congr_fun h ((0 : ℝ) • D + (0 : ℝ) • U + (1 : ℝ) • W)
    rw [LinearMap.sub_apply, (hφψ 0 0 1).1, (hφψ 0 0 1).2] at h1
    simp at h1
  have hX : -X = D + U + W := (eq_neg_of_add_eq_zero_left hsum).symm
  have h1 : wedge D U (-X) = {y | y ∈ wedge D U W ∧ (ψ - φ) y ≤ 0} := by
    ext y
    constructor
    · rintro ⟨r, s, t, hs, ht, rfl⟩
      have he : r • D + s • U + t • -X = (r + t) • D + (s + t) • U + t • W := by
        rw [hX]
        module
      rw [he]
      refine ⟨⟨_, _, _, by positivity, ht, rfl⟩, ?_⟩
      rw [LinearMap.sub_apply, (hφψ _ _ _).1, (hφψ _ _ _).2]
      linarith
    · rintro ⟨⟨r, s, t, hs, ht, rfl⟩, hle⟩
      rw [LinearMap.sub_apply, (hφψ _ _ _).1, (hφψ _ _ _).2] at hle
      refine ⟨r - t, s - t, t, by linarith, ht, ?_⟩
      rw [hX]
      module
  have h2 : wedge D W (-X) = {y | y ∈ wedge D U W ∧ 0 ≤ (ψ - φ) y} := by
    ext y
    constructor
    · rintro ⟨r, s, t, hs, ht, rfl⟩
      have he : r • D + s • W + t • -X = (r + t) • D + t • U + (s + t) • W := by
        rw [hX]
        module
      rw [he]
      refine ⟨⟨_, _, _, ht, by positivity, rfl⟩, ?_⟩
      rw [LinearMap.sub_apply, (hφψ _ _ _).1, (hφψ _ _ _).2]
      linarith
    · rintro ⟨⟨r, s, t, hs, ht, rfl⟩, hle⟩
      rw [LinearMap.sub_apply, (hφψ _ _ _).1, (hφψ _ _ _).2] at hle
      refine ⟨r - s, t - s, s, by linarith, hs, ?_⟩
      rw [hX]
      module
  rw [← two_mul_gaussMeasure_supplementary hdim hind, h1, h2, add_assoc, add_comm (gaussMeasure V
    {y | y ∈ wedge D U W ∧ (ψ - φ) y ≤ 0}), gaussMeasure_split hψφ, add_comm]

/-- **An acute wedge** has less than a quarter of the measure. -/
theorem four_mul_gaussMeasure_wedge_lt {D U W : V} (hind : LinearIndependent ℝ ![D, U, W])
    (hfin : gaussMeasure V univ ≠ ⊤) (hacute : ⟪U, D⟫ * ⟪W, D⟫ < ⟪U, W⟫ * ‖D‖ ^ 2) :
    4 * gaussMeasure V (wedge D U W) < gaussMeasure V univ := by
  have hlin := Fintype.linearIndependent_iff.mp hind
  have hD : D ≠ 0 := hind.ne_zero 0
  have hD2 : 0 < ‖D‖ ^ 2 := by positivity
  let u : V := U - (⟪U, D⟫ / ‖D‖ ^ 2) • D
  let w : V := W - (⟪W, D⟫ / ‖D‖ ^ 2) • D
  have huD : ⟪u, D⟫ = 0 := by
    simp only [u, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hwD : ⟪w, D⟫ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have huw : 0 < ⟪u, w⟫ := by
    have h1 : ⟪u, w⟫ = ⟪U, W⟫ - ⟪U, D⟫ * ⟪W, D⟫ / ‖D‖ ^ 2 := by
      simp only [w]
      rw [inner_sub_right, real_inner_smul_right, huD, mul_zero, sub_zero]
      simp only [u]
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm W D]
      ring
    rw [h1, sub_pos, div_lt_iff₀ hD2]
    exact hacute
  have hu : u ≠ 0 := fun h => by simp [h] at huw
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  let c := ⟪u, w⟫ / ‖u‖ ^ 2
  let f : V := w - c • u
  have hf : f ≠ 0 := by
    intro h
    have h1 := hlin ![-(⟪W, D⟫ / ‖D‖ ^ 2) + c * (⟪U, D⟫ / ‖D‖ ^ 2), -c, 1] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← h]
      simp only [f, w, u]
      module) 2
    simp at h1
  have hf2 : 0 < ‖f‖ ^ 2 := by positivity
  have huf : ⟪u, f⟫ = 0 := by
    simp only [f, c, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hDf : ⟪f, D⟫ = 0 := by
    simp only [f, inner_sub_left, real_inner_smul_left, hwD, huD, mul_zero, sub_zero]
  have hU : U = u + (⟪U, D⟫ / ‖D‖ ^ 2) • D := by simp only [u, sub_add_cancel]
  have hW : W = f + c • u + (⟪W, D⟫ / ‖D‖ ^ 2) • D := by simp only [f, w, sub_add_cancel]
  have huy (r s t : ℝ) : ⟪u, r • D + s • U + t • W⟫ = s * ‖u‖ ^ 2 + t * ⟪u, w⟫ := by
    have h1 : ⟪u, U⟫ = ‖u‖ ^ 2 := by
      rw [hU, inner_add_right, real_inner_smul_right, huD, real_inner_self_eq_norm_sq]
      ring
    have h2 : ⟪u, W⟫ = ⟪u, w⟫ := by
      simp only [w, inner_sub_right, real_inner_smul_right, huD, mul_zero, sub_zero]
    simp only [inner_add_right, real_inner_smul_right, huD, h1, h2]
    ring
  have hfy (r s t : ℝ) : ⟪f, r • D + s • U + t • W⟫ = t * ‖f‖ ^ 2 := by
    have h1 : ⟪f, U⟫ = 0 := by
      rw [hU, inner_add_right, real_inner_smul_right, hDf, real_inner_comm, huf]
      ring
    have h2 : ⟪f, W⟫ = ‖f‖ ^ 2 := by
      rw [hW, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hDf,
        real_inner_comm u f, huf, real_inner_self_eq_norm_sq]
      ring
    simp only [inner_add_right, real_inner_smul_right, hDf, h1, h2]
    ring
  let Q : Set V := {y | 0 ≤ ⟪u, y⟫ ∧ 0 ≤ ⟪f, y⟫}
  let O : Set V := {y | 0 < ⟪u, y⟫} ∩ {y | 0 < ⟪f, y⟫} ∩ {y | ⟪u, y⟫ * ‖f‖ ^ 2 < ⟪u, w⟫ * ⟪f, y⟫}
  have hO : IsOpen O := ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hOne : O.Nonempty := by
    refine ⟨(⟪u, w⟫ / (2 * ‖u‖ ^ 2)) • u + f, ?_⟩
    have h1 : ⟪u, (⟪u, w⟫ / (2 * ‖u‖ ^ 2)) • u + f⟫ = ⟪u, w⟫ / 2 := by
      rw [inner_add_right, real_inner_smul_right, huf, real_inner_self_eq_norm_sq]
      field_simp
      ring
    have h2 : ⟪f, (⟪u, w⟫ / (2 * ‖u‖ ^ 2)) • u + f⟫ = ‖f‖ ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_comm u f, huf,
        real_inner_self_eq_norm_sq]
      ring
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq, h1, h2]
    · positivity
    · exact hf2
    · nlinarith [mul_pos huw hf2]
  have hdisj : Disjoint (wedge D U W) O := by
    refine disjoint_left.mpr ?_
    rintro y ⟨r, s, t, hs, ht, rfl⟩ ⟨-, h2⟩
    simp only [mem_ofPred_eq, huy, hfy] at h2
    nlinarith [mul_nonneg hs (mul_pos hu2 hf2).le]
  have hsub : wedge D U W ∪ O ⊆ Q := by
    rintro y (⟨r, s, t, hs, ht, rfl⟩ | ⟨⟨h1, h2⟩, -⟩)
    · simp only [Q, mem_ofPred_eq, huy, hfy]
      exact ⟨by positivity, by positivity⟩
    · exact ⟨le_of_lt h1, le_of_lt h2⟩
  have hle := measure_mono (μ := gaussMeasure V) hsub
  rw [measure_union hdisj hO.measurableSet] at hle
  have hlt : gaussMeasure V (wedge D U W) < gaussMeasure V Q :=
    (ENNReal.lt_add_right (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _)))
      (gaussMeasure_pos hO hOne)).trans_le hle
  rw [← four_mul_gaussMeasure_quadrant hu hf huf]
  exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hlt

end HearingTetrahedra.FourContactZero
