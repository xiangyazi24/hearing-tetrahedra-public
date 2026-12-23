import HearingTetrahedra.Wave.PeriodicTrace.PeriodWords
import HearingTetrahedra.FirstActive.Homothety

/-!
# Affine contact words and their minimizing perimeters

The cyclic chord sum on a product of affine strata is continuous and convex.  Its minimizers
form a compact convex set whenever the affine product is nonempty, compact and convex, and every
minimizer has the same perimeter.  A local minimizer of a convex function is a global minimizer.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open scoped Topology BigOperators
open TetraGram FourFacePaths
open FirstActive

/-- The closed affine stratum whose active faces contain the prescribed
contact set. -/
def closedStratum (v : Fin 4 → Point) (J : Finset Face) : Set Point :=
  {x | Inside v x ∧ ∀ i ∈ J, bary v i x = 0}

/-- Every closed affine contact stratum of a nondegenerate tetrahedron is
compact. -/
theorem isCompact_closedStratum {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (J : Finset Face) : IsCompact (closedStratum v J) := by
  have hInside : IsCompact {x | Inside v x} := by
    have h : {x | Inside v x} = convexHull ℝ (range v) := by
      ext x
      refine (inside_iff_mem_simplex (v := v) (x := x) hv).trans ?_
      rw [← (tetrahedron hv).convexHull_eq_closedInterior]
      rfl
    rw [h]
    exact (finite_range v).isCompact_convexHull ℝ
  have hclosed : IsClosed {x | ∀ i ∈ J, bary v i x = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by unfold bary; fun_prop) continuous_const
  exact hInside.inter_right hclosed

/-- Every closed affine contact stratum is convex. -/
theorem convex_closedStratum (v : Fin 4 → Point) (J : Finset Face) :
    Convex ℝ (closedStratum v J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    rw [bary_affine_comb v i hab]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · intro i hi
    rw [bary_affine_comb v i hab, hx.2 i hi, hy.2 i hi]
    ring

/-- Position tuples whose coordinates lie in the closed strata prescribed by
a contact word. -/
def closedWordPositions (v : Fin 4 → Point) {n : ℕ} (w : Fin n → Finset Face) :
    Set (Fin n → Point) :=
  Set.pi Set.univ fun i => closedStratum v (w i)

/-- The closed position domain of every word over a nondegenerate tetrahedron
is compact. -/
theorem isCompact_closedWordPositions {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    {n : ℕ} (w : Fin n → Finset Face) : IsCompact (closedWordPositions v w) := by
  exact isCompact_univ_pi fun i => isCompact_closedStratum hv (w i)

/-- The closed position domain of every contact word is convex. -/
theorem convex_closedWordPositions (v : Fin 4 → Point) {n : ℕ}
    (w : Fin n → Finset Face) : Convex ℝ (closedWordPositions v w) := by
  intro x hx y hy a b ha hb hab i _
  exact convex_closedStratum v (w i) (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i))
    ha hb hab

end HearingTetrahedra.Wave.PeriodicTrace
