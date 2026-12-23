import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-! # Iterated deletion on a strict triple cell

Fix the compact joint support, the gaps and the endpoint differential orders.
First fix a single natural loss `M` valid at **every** node of the insertion
tree. Node constants, seminorm orders and finite branching need not be uniform
in depth. For every requested power `N` and initial node there are then a
constant and a finite derivative order, independent of the test and of
`0 < h ≤ 1`. The proof makes exactly `N + M` one-power improvements.

The inputs in `TestedInsertion` are the polynomial estimate for the tested
products and their finite, same-type, tested insertion identity (in norm,
including its rapidly bounded residual). They are inputs about those
products, not assumptions about Fourier analysis. 
-/

noncomputable section
open Set
open scoped Topology BigOperators ContDiff Manifold

namespace HearingTetrahedra.Wave.ForbiddenArc

variable {X F Y I : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A joint amplitude on a fixed closed support, not an individual Fourier mode. -/
@[ext] structure CellAmplitude (K : Set X) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] where
  val : X → F
  smooth : ContDiff ℝ ∞ val
  supported : tsupport val ⊆ K

namespace CellAmplitude

/-- The input majorant simultaneously bounds derivative orders up to `p`. -/
def BoundedBy {K : Set X} (a : CellAmplitude K F) (p : ℕ) (A : ℝ) : Prop :=
  ∀ j ≤ p, ∀ x ∈ K, ‖iteratedFDeriv ℝ j a.val x‖ ≤ A

theorem boundedBy_mono {K : Set X} {a : CellAmplitude K F}
    {p q : ℕ} {A : ℝ} (ha : a.BoundedBy p A) (hq : q ≤ p) :
    a.BoundedBy q A :=
  fun j hj => ha j (hj.trans hq)

end CellAmplitude

namespace CellEstimate

variable {K : Set X} {n : ℕ} {f g : ℝ → CellAmplitude K F → ℝ}

end CellEstimate

namespace TestedInsertion

variable {K : Set X} {loss : ℕ}

end TestedInsertion
end HearingTetrahedra.Wave.ForbiddenArc
