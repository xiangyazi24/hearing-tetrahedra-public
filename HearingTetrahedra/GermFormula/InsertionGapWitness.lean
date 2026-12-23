import HearingTetrahedra.GermFormula.InsertionOrderGeometry
import HearingTetrahedra.HeatPairs.SingleInsertionGram

/-! # Positive and zero slots of the minimum ball -/
noncomputable section
namespace HearingTetrahedra.GermFormula.InsertionRay
open TetraGram CumulativeOrders ContactTypes HeatPairs
open scoped BigOperators InnerProductSpace

/-- On triangle data the omitted unoriented orbit is strictly
smaller. This calls the proved comparison on an attained minimum radius,
not an arbitrary containing sphere. -/
theorem triangle_omitted_gap {v σ} (hv : AffineIndependent ℝ v)
    (h : SingleInsertionLabelling v σ)
    (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k)) :
    (g 0).radius=rawMaximum v ∧ (g 1).radius=rawMaximum v ∧
    (g 2).radius<rawMaximum v := by
  obtain ⟨O,r,B,hY,hC,_,_⟩ := h
  rw [triangle_rawMaximum hv σ B hY hC]
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  have hI : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point) := by
    simpa only [supportChart,X,Z,Y] using areaChart_independent v hv σ
  have hmin (k : Fin 3) : MinimumRadius (cumulativeOrders Z X Y k) (g k).radius := by
    simpa only [cumulativeOrdersOfSteps, Function.comp_apply,X,Z,Y] using (g k).minimum
  exact triangle_pair_gap PlanarComparison.triangle_comparison hI B hY hC
    (fun k => (g k).radius) hmin

end HearingTetrahedra.GermFormula.InsertionRay
