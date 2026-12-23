import HearingTetrahedra.Wave.LocalModel.HankelWedge
import HearingTetrahedra.Wave.LocalModel.HankelWedgeMeasure

/-!
# Cylindrical coordinates for the wedge

The volume on the wedge in cylindrical coordinates, and the radial spectral measure as an
iterated integral over the radial frequency, the axial frequency and the angular order.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.LocalModel

/-- Cartesian coordinates of space, with the third coordinate split off. -/
def axialCoordEquiv : ℝ × (ℝ × ℝ) ≃ᵐ Point :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

/-- The coordinates in explicit form. -/
theorem axialCoordEquiv_apply (z x y : ℝ) :
    axialCoordEquiv (z, (x, y)) = WithLp.toLp 2 ![x, y, z] := by
  change WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z ![x, y]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The coordinates preserve volume. -/
theorem measurePreserving_axialCoordEquiv : MeasurePreserving axialCoordEquiv volume volume := by
  have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h3 := PiLp.volume_preserving_toLp (Fin 3)
  exact h3.comp (h2.comp h1)

/-- Cylindrical splitting of space into the edge coordinate and the orthogonal plane. -/
def cylinderEquiv : ℝ × ℂ ≃ᵐ Point :=
  ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivRealProd).trans axialCoordEquiv

/-- The cylindrical splitting preserves volume. -/
theorem measurePreserving_cylinderEquiv : MeasurePreserving cylinderEquiv volume volume :=
  measurePreserving_axialCoordEquiv.comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_real_prod)

/-- The splitting in explicit form. -/
theorem cylinderEquiv_apply (z : ℝ) (w : ℂ) :
    cylinderEquiv (z, w) = WithLp.toLp 2 ![w.re, w.im, z] :=
  axialCoordEquiv_apply z w.re w.im

/-- The planar part of the point over `w` is `w`. -/
theorem planePart_cylinderEquiv (z : ℝ) (w : ℂ) : planePart (cylinderEquiv (z, w)) = w := by
  rw [cylinderEquiv_apply]
  simp [planePart, Complex.re_add_im]

/-- Polar coordinates in the plane give the radial points. -/
theorem cylinderEquiv_polar (r θ z : ℝ) :
    cylinderEquiv (z, Complex.polarCoord.symm (r, θ)) = radialPoint r θ z := by
  have hre : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [cylinderEquiv_apply, hre, him]
  rfl

/-- Integration over the part of the wedge above a set of edge coordinates. -/
theorem lintegral_wedge_cylinder (β : ℝ) (A : Set ℝ) {φ : Point → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x in wedgeSet β ∩ {x | x 2 ∈ A}, φ x) =
      ∫⁻ z in A, ∫⁻ w in hankelSector β, φ (cylinderEquiv (z, w)) := by
  have hpre : cylinderEquiv ⁻¹' (wedgeSet β ∩ {x | x 2 ∈ A}) = A ×ˢ hankelSector β := by
    ext ⟨z, w⟩
    have h2 : cylinderEquiv (z, w) 2 = z := by
      rw [cylinderEquiv_apply]
      rfl
    change (Complex.arg (planePart (cylinderEquiv (z, w))) ∈ Ioo 0 β ∧
      cylinderEquiv (z, w) 2 ∈ A) ↔ z ∈ A ∧ Complex.arg w ∈ Ioo 0 β
    rw [planePart_cylinderEquiv, h2, and_comm]
  rw [← measurePreserving_cylinderEquiv.setLIntegral_comp_preimage_emb
    cylinderEquiv.measurableEmbedding, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ (hφ.comp cylinderEquiv.measurable).aemeasurable

/-- The radial spectral measure as an iterated integral, for functions which do not depend
on the dummy coordinate. -/
theorem lintegral_radialMeasure {S : Set Point} {Z : Set ℝ}
    (hS : ∀ ξ, ξ ∈ S ↔ ξ 1 ∈ Z) {φ : ModeIndex → ℝ≥0∞} (hφ : Measurable φ)
    (ht : ∀ ρ ζ t j, 0 < ρ → φ (radialIndex ρ ζ t j) = φ (radialIndex ρ ζ 0 j)) :
    (∫⁻ a, φ a ∂radialMeasure S) =
      ∑' j : ℕ, ∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal ρ * ∫⁻ ζ in Z, φ (radialIndex ρ ζ 0 j) := by
  unfold radialMeasure
  rw [lintegral_prod_symm' _ hφ, lintegral_count]
  refine tsum_congr fun j => ?_
  have hd : Measurable fun ξ : Point => ENNReal.ofReal (ξ 0) :=
    (by fun_prop : Continuous fun ξ : Point => ξ 0).measurable.ennreal_ofReal
  have hφj : Measurable fun ξ : Point => φ (ξ, j) := hφ.comp measurable_prodMk_right
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hφj]
  have hpre : axialCoordEquiv ⁻¹' (S ∩ {ξ | 0 < ξ 0 ∧ ξ 2 ∈ Icc 0 1}) =
      Icc (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Z) := by
    ext ⟨t, ρ, ζ⟩
    have h0 : axialCoordEquiv (t, (ρ, ζ)) 0 = ρ := by
      rw [axialCoordEquiv_apply]
      rfl
    have h1 : axialCoordEquiv (t, (ρ, ζ)) 1 = ζ := by
      rw [axialCoordEquiv_apply]
      rfl
    have h2 : axialCoordEquiv (t, (ρ, ζ)) 2 = t := by
      rw [axialCoordEquiv_apply]
      rfl
    simp only [mem_preimage, mem_inter_iff, hS, mem_ofPred_eq, h0, h1, h2, mem_prod, mem_Ioi]
    tauto
  rw [← measurePreserving_axialCoordEquiv.setLIntegral_comp_preimage_emb
    axialCoordEquiv.measurableEmbedding, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : Measurable fun q : ℝ × (ℝ × ℝ) =>
      ((fun ξ : Point => ENNReal.ofReal (ξ 0)) * fun ξ => φ (ξ, j)) (axialCoordEquiv q) :=
    (hd.mul hφj).comp axialCoordEquiv.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  have hinner (t : ℝ) : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Z,
      ((fun ξ : Point => ENNReal.ofReal (ξ 0)) * fun ξ => φ (ξ, j)) (axialCoordEquiv (t, p))
        ∂(volume : Measure (ℝ × ℝ))) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ ζ in Z, φ (radialIndex ρ ζ 0 j) := by
    have hm' : Measurable fun p : ℝ × ℝ =>
        ((fun ξ : Point => ENNReal.ofReal (ξ 0)) * fun ξ => φ (ξ, j)) (axialCoordEquiv (t, p)) :=
      hm.comp measurable_prodMk_left
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm'.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have he (ζ : ℝ) :
        ((fun ξ : Point => ENNReal.ofReal (ξ 0)) * fun ξ => φ (ξ, j))
            (axialCoordEquiv (t, (ρ, ζ))) =
          ENNReal.ofReal ρ * φ (radialIndex ρ ζ 0 j) := by
      rw [← ht ρ ζ t j hρ, axialCoordEquiv_apply]
      rfl
    simp only [he]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp only [hinner]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

end HearingTetrahedra.Wave.LocalModel
