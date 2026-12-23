import HearingTetrahedra.CumulativeOrders.RadiusComparison
import HearingTetrahedra.ContactTypes.IntrinsicSupport

/-! # Attained gap at the third order 
The three radii are true minimum radii. -/
noncomputable section
namespace HearingTetrahedra.CumulativeOrders.PlanarComparison
open TetraGram ContactTypes

/-- The two midpoint orders attain one half and the alternating one does not. -/
theorem midpoint_order_radii {X Y Z : Point} (hZ : ‖Z‖=1)
    (hi : AffineIndependent ℝ (![0,X,Z,Y] : Fin 4 → Point))
    (hx : ‖X-(1/2:ℝ) • Z‖≤1/2) (hy : ‖Y-(1/2:ℝ) • Z‖≤1/2)
    (r : Fin 3 → ℝ) (hr : ∀ k, MinimumRadius (cumulativeOrders Z X Y k) (r k)) :
    r 0=1/2 ∧ r 1=1/2 ∧ r 2<1/2 :=
  midpoint_pair_gap diameter_comparison hZ hi hx hy r hr

end HearingTetrahedra.CumulativeOrders.PlanarComparison
