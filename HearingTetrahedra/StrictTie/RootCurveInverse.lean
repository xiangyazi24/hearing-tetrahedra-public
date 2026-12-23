import HearingTetrahedra.StrictTie.RootCurve.Branches

/-!
# Heat equality determines the strict-tie Gram matrix

The four roots of the strict-tie heat quartic are identified up to permutation along the
complete level interval.  This recovers every Gram entry of the area vectors from common heat
data.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie

open TetraGram
open scoped BigOperators InnerProductSpace

namespace StrictTieShape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product of the four normalized weights is positive. -/
theorem normalizedProduct_pos (S : StrictTieShape (E := E)) :
    0 < S.normalizedProduct :=
  Finset.prod_pos fun i _ => (S.normalizedWeight_mem i).1

/-- The product of the complements of the four normalized weights is
positive. -/
theorem normalizedComplementProduct_pos (S : StrictTieShape (E := E)) :
    0 < S.normalizedComplementProduct :=
  Finset.prod_pos fun i _ => sub_pos.mpr (S.normalizedWeight_mem i).2

/-- The second elementary symmetric weight of a strict-tie shape is a
four-root heat level for its normalized products. -/
theorem hasFourHeatRoots (S : StrictTieShape (E := E)) :
    HasFourHeatRoots S.normalizedProduct S.normalizedComplementProduct
      (secondElementary S.normalizedWeight) :=
  ⟨S.normalizedWeight, S.normalizedWeight_mem,
    S.normalizedWeight_quartic_factor⟩

end StrictTieShape

/-- Common Crelle data and the weight sum determine the normalized weight
product. -/
theorem normalizedProduct_eq_of_common_heat
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : StrictTieShape (E := E)} {T : StrictTieShape (E := F)}
    {P D R : ℝ} (hW : S.weightSum = T.weightSum)
    (hSC : CrelleEquation P D R (-2 * S.weightProduct))
    (hTC : CrelleEquation P D R (-2 * T.weightProduct)) :
    S.normalizedProduct = T.normalizedProduct := by
  rw [S.normalizedProduct_eq_heat hSC, T.normalizedProduct_eq_heat hTC, hW]

/-- Common Crelle data, the weight sum, and the normalized area product
determine the complementary normalized weight product. -/
theorem normalizedComplementProduct_eq_of_common_heat
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : StrictTieShape (E := E)} {T : StrictTieShape (E := F)}
    {P D R : ℝ} (hW : S.weightSum = T.weightSum)
    (hSP : P = ∏ i, ‖S.areaVector i‖) (hTP : P = ∏ i, ‖T.areaVector i‖)
    (hSC : CrelleEquation P D R (-2 * S.weightProduct))
    (hTC : CrelleEquation P D R (-2 * T.weightProduct)) :
    S.normalizedComplementProduct = T.normalizedComplementProduct := by
  rw [S.normalizedComplementProduct_eq_heat hSP hSC,
    T.normalizedComplementProduct_eq_heat hTP hTC, hW]

/-- On a complete root curve, equal normalized area products, determinants,
circumradii, and areas determine the strict-tie Gram matrix up to a face
permutation. -/
theorem gram_eq_of_common_heat_complete_curve
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : StrictTieShape (E := E)} {T : StrictTieShape (E := F)}
    {a b P Q R A : ℝ} {H : CompleteHeatRootCurve S.normalizedProduct
      S.normalizedComplementProduct a b}
    (hSD : Q = S.weightSum ^ 2 * S.weightProduct)
    (hTD : Q = T.weightSum ^ 2 * T.weightProduct)
    (hSP : P = ∏ i, ‖S.areaVector i‖) (hTP : P = ∏ i, ‖T.areaVector i‖)
    (hSC : CrelleEquation P Q R (-2 * S.weightProduct))
    (hTC : CrelleEquation P Q R (-2 * T.weightProduct))
    (hSA : A = ∑ i, ‖S.areaVector i‖) (hTA : A = ∑ i, ‖T.areaVector i‖) :
    ∃ ρ : Equiv.Perm Face, (∀ i, S.weight i = T.weight (ρ i)) ∧
      ∀ i j, ⟪S.areaVector i, S.areaVector j⟫_ℝ =
        ⟪T.areaVector (ρ i), T.areaVector (ρ j)⟫_ℝ := by
  have hW : S.weightSum = T.weightSum :=
    (S.weightSum_eq_heat hSD hSC).trans (T.weightSum_eq_heat hTD hTC).symm
  have hU : S.normalizedProduct = T.normalizedProduct :=
    normalizedProduct_eq_of_common_heat hW hSC hTC
  have hB : S.normalizedComplementProduct = T.normalizedComplementProduct :=
    normalizedComplementProduct_eq_of_common_heat hW hSP hTP hSC hTC
  let t := secondElementary S.normalizedWeight
  let u := secondElementary T.normalizedWeight
  have ht : t ∈ Set.Icc a b := (H.level_iff t).mpr S.hasFourHeatRoots
  have hu : u ∈ Set.Icc a b := by
    apply (H.level_iff u).mpr
    refine ⟨T.normalizedWeight, T.normalizedWeight_mem, fun z => ?_⟩
    rw [hU, hB]
    simpa only [u] using (T.normalizedWeight_quartic_factor z)
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_sub_eq
    (x := S.normalizedWeight) (y := fun i => H.root i t) (fun z => by
      calc
        ∏ i, (z - S.normalizedWeight i) = heatQuartic S.normalizedProduct
            S.normalizedComplementProduct (secondElementary S.normalizedWeight) z :=
          (S.normalizedWeight_quartic_factor z).symm
        _ = heatQuartic S.normalizedProduct S.normalizedComplementProduct t z := by
          simp only [t]
        _ = ∏ i, (z - H.root i t) := H.factor t ht z)
  obtain ⟨τ, hτ⟩ := exists_perm_of_prod_sub_eq
    (x := T.normalizedWeight) (y := fun i => H.root i u) (fun z => by
      calc
        ∏ i, (z - T.normalizedWeight i) = heatQuartic T.normalizedProduct
            T.normalizedComplementProduct (secondElementary T.normalizedWeight) z :=
          (T.normalizedWeight_quartic_factor z).symm
        _ = heatQuartic S.normalizedProduct S.normalizedComplementProduct u z := by
          simp only [u, hU, hB]
        _ = ∏ i, (z - H.root i u) := H.factor u hu z)
  exact gram_eq_of_common_heat_root_curve (H := H.toHeatRootCurve) ht hu hSD hTD
    hSC hTC hSA hTA σ τ hσ hτ

/-- Equal normalized area products, determinants, circumradii, and surface
areas determine the strict-tie Gram matrix up to a face permutation. -/
theorem gram_eq_of_common_heat
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : StrictTieShape (E := E)} {T : StrictTieShape (E := F)}
    {P Q R A : ℝ}
    (hSD : Q = S.weightSum ^ 2 * S.weightProduct)
    (hTD : Q = T.weightSum ^ 2 * T.weightProduct)
    (hSP : P = ∏ i, ‖S.areaVector i‖) (hTP : P = ∏ i, ‖T.areaVector i‖)
    (hSC : CrelleEquation P Q R (-2 * S.weightProduct))
    (hTC : CrelleEquation P Q R (-2 * T.weightProduct))
    (hSA : A = ∑ i, ‖S.areaVector i‖) (hTA : A = ∑ i, ‖T.areaVector i‖) :
    ∃ ρ : Equiv.Perm Face, (∀ i, S.weight i = T.weight (ρ i)) ∧
      ∀ i j, ⟪S.areaVector i, S.areaVector j⟫_ℝ =
        ⟪T.areaVector (ρ i), T.areaVector (ρ j)⟫_ℝ := by
  obtain ⟨a, b, ⟨H⟩⟩ := exists_complete_heatRootCurve S.normalizedProduct_pos
    S.normalizedComplementProduct_pos ⟨_, S.hasFourHeatRoots⟩
  exact gram_eq_of_common_heat_complete_curve (H := H) hSD hTD hSP hTP hSC hTC hSA hTA

end HearingTetrahedra.StrictTie
