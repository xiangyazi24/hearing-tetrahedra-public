import HearingTetrahedra.ActiveRow.PhysicalRow

/-! Assemble a physical row from its marked contact geometry. -/

noncomputable section

namespace HearingTetrahedra.Wave.FirstArrival.PhysicalRowConstruction

open OpenProblems.QEDM009 HearingTetrahedra TetraGram
open ActiveRow FirstActive
open CumulativeOrders
open HearingTetrahedra.AreaNormals (footDisplacement len opening)

/-- Build a row from the two feet and a contact triangle. The choice of
slot is constrained by the computed key and frozen number. -/
def ofContact
    {v : Fin 4 → E3} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (ρ : Equiv.Perm (Fin 4)) (s t : ℝ)
    (radial : ∃ μ : ℝ, footDisplacement (Rigidity.periodVertices v L hL) ρ s t =
      μ • (Geometry.baryNormal (Rigidity.periodVertices v L hL) (ρ 2) +
        Geometry.baryNormal (Rigidity.periodVertices v L hL) (ρ 3)))
    (measured : len (Geometry.mirrorChord
      (Geometry.unitVec (Geometry.baryNormal (Rigidity.periodVertices v L hL) (ρ 2)))
      (Geometry.unitVec (Geometry.baryNormal (Rigidity.periodVertices v L hL) (ρ 3)))
      (footDisplacement (Rigidity.periodVertices v L hL) ρ s t)) = 2)
    (active : ∀ z : ℤ, Real.pi / opening
      (Geometry.baryNormal (Rigidity.periodVertices v L hL) (ρ 0))
      (Geometry.baryNormal (Rigidity.periodVertices v L hL) (ρ 1)) ≠ (z : ℝ))
    (owner : Slot)
    (sorted : faceArea v (ρ 0) ≤ faceArea v (ρ 1))
    (cycle : Triple) (feasible : FeasibleTriangle v cycle)
    (least : ∀ q : Triple, FeasibleTriangle v q → trianglePerimeter cycle ≤ trianglePerimeter q)
    (clock : trianglePerimeter cycle = L) (contact : cycle.1 = Rigidity.mirrorFoot v ρ s)
    (key : Key)
    (computed : key = Geometry.keyOfMark (Rigidity.periodVertices v L hL)
      (Rigidity.affineIndependent_periodVertices hv L hL) ρ s t radial measured active)
    (law : key.skew * Real.sin key.angle = (2 / L) * Rigidity.normalizedKeyScale v)
    (half : Rigidity.areaFrozenAngle v L hL ρ key ≤ key.angle / 2)
    (chart : |Rigidity.areaFrozenAngle v L hL ρ key| < Real.pi / 2)
    (shape : match owner with
      | .c3 => key.Q < 1
      | .ordinaryPlanar | .capPlanar =>
          key.Q < 1 ∧ key.skew = 1 ∧ (Rigidity.areaFrozen v L hL ρ key chart).isZeroAngle
      | .ordinaryHA =>
          key.Q = 1 ∧ Real.pi / 3 < key.angle ∧ key.angle < Real.pi / 2 ∧
            (Rigidity.areaFrozen v L hL ρ key chart).isRegular
      | .apex =>
          key.Q < 1 ∧ key.skew = 1 ∧ Real.pi / 3 < key.angle ∧ key.angle < Real.pi / 2
      | .tieI | .tieK =>
          key.Q = 1 ∧ Real.pi / 3 < key.angle ∧ key.angle < Real.pi / 2 ∧
            (Rigidity.areaFrozen v L hL ρ key chart).isPole)
    (feet : Inverse.OpenRowSlot owner → Inverse.OpenOppositeFeet (Rigidity.periodVertices v L hL) ρ) :
    Rigidity.PhysicalRow v hv L hL where
  row := ⟨owner, key, Rigidity.areaFrozen v L hL ρ key chart, shape⟩
  ρ := ρ
  s := s
  t := t
  radial := radial
  measured := measured
  active := active
  key_computed := computed
  key_law := law
  active_sorted := sorted
  frozen_le_half := half
  frozen_chart := chart
  frozen_computed := rfl
  feet := ⟨feet⟩
  cycle := cycle
  cycle_feasible := feasible
  cycle_least := least
  cycle_clock := clock
  cycle_contact := contact

end HearingTetrahedra.Wave.FirstArrival.PhysicalRowConstruction
