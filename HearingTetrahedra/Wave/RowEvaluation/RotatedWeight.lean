import HearingTetrahedra.Wave.ImageEvaluation.CyclicSymmetry
import HearingTetrahedra.Wave.ImageEvaluation.OrbitNormalForm
import HearingTetrahedra.Wave.RowEvaluation.RetracedChoices

/-!
# The weight of an orbit after a cyclic relabelling

In the normal form the short gap comes first. The chain of a carrier starts with the gap across
the active edge and ends with the short gap. The two weights differ by a cyclic relabelling of
the marks, so the traces agree.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ}

/-- The next mark after the last one is the first one, and the marks between move by one. -/
theorem next_mark : (Fin.last (r + 2) : Fin (r + 3)) + 1 = 0 ∧
    ∀ j : Fin (r + 1), (j.castSucc.succ : Fin (r + 3)) + 1 = j.succ.succ := by
  refine ⟨Fin.last_add_one _, fun j => ?_⟩
  have h1 : (j.castSucc.succ : Fin (r + 3)) = j.succ.castSucc := (Fin.succ_castSucc j).symm ▸ rfl
  rw [h1, Fin.coeSucc_eq_succ]

namespace RetracedRay

variable {v : Fin 4 → Point} {L : ℝ} {D : RetracedRay r}

/-- The weight of the orbit is the weight of the chain with the marks moved by one. -/
theorem orbitWeight_eq (O : DirectedOrbit v L) (hbase : O.path 0 = D.base)
    (hdir : O.dir = D.frame 0) (f : ℝ → ℝ) (c : Fin (r + 3) → Point → ℝ) (g : ℝ × ℝ → ℝ)
    (κ : Fin (r + 1) → ℝ → ℝ) (z : MarkedPoint (r + 2)) :
    orbitWeight O f (fun j => c (j - 1)) g κ z =
      D.chainWeight c κ g f (fun j => z.1 (j + 1), fun j => z.2 (j + 1)) := by
  obtain ⟨h1, h2⟩ := next_mark (r := r)
  have h3 : ∑ j : Fin (r + 3), z.2 (j + 1) = ∑ j, z.2 j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (r + 3))) z.2
  have h4 : ∏ j : Fin (r + 3), c (j - 1) (z.1 j) = ∏ j, c j (z.1 (j + 1)) := by
    rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (r + 3)))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [orbitWeight, productLaw, chainWeight, h4]
  simp only [h1, h2, h3, zero_add, DirectedOrbit.coord, hbase, hdir]

/-- The traces of the two weights agree. -/
theorem dirichletTrace_orbitWeight (B : DirichletEigenbasis (tetrahedronInterior v))
    (O : DirectedOrbit v L) (hbase : O.path 0 = D.base) (hdir : O.dir = D.frame 0) (f : ℝ → ℝ)
    (c : Fin (r + 3) → Point → ℝ) (g : ℝ × ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ) (k : ℝ) :
    dirichletTrace B (orbitWeight O f (fun j => c (j - 1)) g κ) k =
      dirichletTrace B (D.chainWeight c κ g f) k := by
  have h1 := cyclicTrace_rotate (f := eigenModes B) (freq := eigenFrequency B)
    (1 : Fin (r + 3)) (fun z => ((D.chainWeight c κ g f z : ℝ) : ℂ)) k
  rw [dirichletTrace, dirichletTrace, ← h1]
  congr 1
  funext z
  rw [orbitWeight_eq O hbase hdir]
  rfl

end RetracedRay

end HearingTetrahedra.Wave.RowEvaluation
