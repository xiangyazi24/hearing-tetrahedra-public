import HearingTetrahedra.FirstActive.ContactSet
import HearingTetrahedra.ActiveRow.Geometry
import HearingTetrahedra.Inverse.Feet
import HearingTetrahedra.FirstActive.Length
import HearingTetrahedra.ProblemStatement
import HearingTetrahedra.CumulativeOrders.ExcursionNormalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Geometric first-active rows of a tetrahedron

A physical row contains the active/mirror face partition, the two edge
parameters, its minimizing first-active contact triangle, and the feet of the common perpendicular of the two edges.  Its key is computed by
`Geometry.keyOfMark` after rescaling the period to two.  Its frozen number is
computed from the face areas and volume.  Repeated keys and repeated
owners remain separate occurrences; the integer `Slot.weight` supplies the
analytic multiplicity.
-/

noncomputable section

open OpenProblems.QEDM009
open HearingTetrahedra
open TetraGram
open CumulativeOrders
open ActiveRow
open FirstActive
open Matrix Real AreaNormals WithLp
open Classical

namespace HearingTetrahedra.Rigidity

/-- Scalar multiplication of all vertices by a positive real factor. -/
def dilate (c : ℝ) (v : Fin 4 → E3) : Fin 4 → E3 := fun i => c • v i

/-- Positive dilation preserves affine independence. -/
theorem affineIndependent_dilate {c : ℝ} (hc : 0 < c) {v : Fin 4 → E3}
    (hv : AffineIndependent ℝ v) : AffineIndependent ℝ (dilate c v) :=
  CumulativeOrders.dilate_independent hc hv

/-- The vertex coordinates in which the physical period is two. -/
def periodVertices (v : Fin 4 → E3) (L : ℝ) (_hL : 0 < L) : Fin 4 → E3 :=
  dilate (2 / L) v

/-- The period-normalized vertices are nondegenerate. -/
theorem affineIndependent_periodVertices {v : Fin 4 → E3} (hv : AffineIndependent ℝ v)
    (L : ℝ) (hL : 0 < L) : AffineIndependent ℝ (periodVertices v L hL) :=
  affineIndependent_dilate (div_pos (by norm_num) hL) hv

/-- Normalizing a dilated shape at its dilated period gives the same coordinates. -/
theorem periodVertices_dilate {c : ℝ} (hc : 0 < c) (v : Fin 4 → E3)
    (L : ℝ) (hL : 0 < L) :
    periodVertices (dilate c v) (c * L) (mul_pos hc hL) = periodVertices v L hL := by
  unfold periodVertices dilate
  funext i
  simp only [smul_smul]
  congr 1
  field_simp [hc.ne', hL.ne']

/-- The point with parameter `s` on the line through the two vertices opposite
the mirror faces.  It lies on both active faces `ρ 0` and `ρ 1`, so it is the
marked contact at the active opening. -/
def mirrorFoot (v : Fin 4 → E3) (ρ : Equiv.Perm (Fin 4)) (s : ℝ) : E3 :=
  v (ρ 2) + s • (v (ρ 3) - v (ρ 2))

/-- The point with parameter `t` on the line through the two vertices opposite
the active faces.  It lies on both mirror faces `ρ 2` and `ρ 3`. -/
def activeFoot (v : Fin 4 → E3) (ρ : Equiv.Perm (Fin 4)) (t : ℝ) : E3 :=
  v (ρ 0) + t • (v (ρ 1) - v (ρ 0))

/-- Choose the ordinary value or the simple-pole finite part according to the
denominator at the tangent-chart angle. -/
def frozenOfAngle (k : Key) (φ : ℝ) (chart : |φ| < Real.pi / 2) : Frozen k :=
  if h : k.den (Real.tan φ) = 0 then .pole φ chart h else .regular φ chart h

/-- The frozen angular assignment in common-period units.  The areas and
volume are evaluated on `periodVertices`, so the ratio contains the required
period factor. -/
def areaFrozenAngle (v : Fin 4 → E3) (L : ℝ) (hL : 0 < L)
    (ρ : Equiv.Perm (Fin 4)) (k : Key) : ℝ :=
  Real.arcsin ((faceArea (periodVertices v L hL) (ρ 0) -
    faceArea (periodVertices v L hL) (ρ 1) * Real.cos k.angle) /
    ((3 * volume (periodVertices v L hL)) * k.Q))

/-- The frozen number computed from the common-period tetrahedral area data. -/
def areaFrozen (v : Fin 4 → E3) (L : ℝ) (hL : 0 < L)
    (ρ : Equiv.Perm (Fin 4)) (k : Key)
    (chart : |areaFrozenAngle v L hL ρ k| < Real.pi / 2) : Frozen k :=
  frozenOfAngle k (areaFrozenAngle v L hL ρ k) chart

/-- The area product in the normalized coordinates. -/
def normalizedAreaProduct (v : Fin 4 → E3) : ℝ :=
  faceAreaProduct v / (3 * volume v) ^ 4

/-- The scale of the key: the square root of the discriminant over the product of the areas. -/
def normalizedKeyScale (v : Fin 4 → E3) : ℝ :=
  (1 / (6 * volume v)) / normalizedAreaProduct v

/-- The normalized key scale is the common heat scale. -/
theorem normalizedKeyScale_eq_heatScale (v : Fin 4 → E3) :
    normalizedKeyScale v = heatScale v := by
  unfold normalizedKeyScale normalizedAreaProduct heatScale
  rw [div_div_eq_mul_div]
  ring

/-- Positive dilation scales the normalized key scale by the same factor. -/
theorem normalizedKeyScale_dilate {c : ℝ} (hc : 0 < c) (v : Fin 4 → E3) :
    normalizedKeyScale (dilate c v) = c * normalizedKeyScale v := by
  rw [normalizedKeyScale_eq_heatScale, normalizedKeyScale_eq_heatScale]
  exact CumulativeOrders.heatScale_dilate hc

/-- Opposite-edge feet whose face permutation is fixed to the row's own `ρ`. -/
structure PhysicalRowFeet (w : Fin 4 → E3) (ρ : Equiv.Perm (Fin 4)) (r : ActiveRow.Row) where
  /-- Open two-mirror, HA, and tied rows have open feet at the same partition. -/
  openFeet : Inverse.OpenRowSlot r.owner → Inverse.OpenOppositeFeet w ρ

/-- One row of the list at the length `L`: a contact triangle of least perimeter `L` that marks an
active edge, with its key and its constant term. The word *physical* means that the row comes from a
contact triangle of the tetrahedron; `ActiveRow.Row` contains only the numbers. -/
structure PhysicalRow (v : Fin 4 → E3) (hv : AffineIndependent ℝ v)
    (L : ℝ) (hL : 0 < L) : Type where
  /-- The analytic row, including its ownership slot and multiplicity. -/
  row : ActiveRow.Row
  /-- Active pair first, mirror pair second. -/
  ρ : Equiv.Perm (Fin 4)
  /-- The parameter of the common foot on the edge where the active faces meet. -/
  s : ℝ
  /-- The parameter of the common foot on the edge where the mirror faces meet. -/
  t : ℝ
  /-- The foot displacement is radial in the common-period coordinates. -/
  radial : ∃ μ : ℝ, footDisplacement (periodVertices v L hL) ρ s t =
    μ • (Geometry.baryNormal (periodVertices v L hL) (ρ 2) +
      Geometry.baryNormal (periodVertices v L hL) (ρ 3))
  /-- The developed reflection chord has length two in common-period coordinates. -/
  measured : len (Geometry.mirrorChord
    (Geometry.unitVec (Geometry.baryNormal (periodVertices v L hL) (ρ 2)))
    (Geometry.unitVec (Geometry.baryNormal (periodVertices v L hL) (ρ 3)))
    (footDisplacement (periodVertices v L hL) ρ s t)) = 2
  /-- The active opening is not an image opening. -/
  active : ∀ z : ℤ, Real.pi / opening
    (Geometry.baryNormal (periodVertices v L hL) (ρ 0))
    (Geometry.baryNormal (periodVertices v L hL) (ρ 1)) ≠ (z : ℝ)
  /-- The analytic key is computed from the normalized vertices. -/
  key_computed : row.key = Geometry.keyOfMark (periodVertices v L hL)
    (affineIndependent_periodVertices hv L hL) ρ s t radial measured active
  /-- The product of the skew and the sine of the opening is the key scale times `2 / L`. -/
  key_law : row.key.skew * Real.sin row.key.angle = (2 / L) * normalizedKeyScale v
  /-- The active labels are sorted by their original face areas. -/
  active_sorted : faceArea v (ρ 0) ≤ faceArea v (ρ 1)
  /-- The sorted active assignment places the frozen angle in the first half
  of the opening, including at an obtuse opening. -/
  frozen_le_half : areaFrozenAngle v L hL ρ row.key ≤ row.key.angle / 2
  /-- The area-computed frozen angle lies in the tangent chart. -/
  frozen_chart : |areaFrozenAngle v L hL ρ row.key| < Real.pi / 2
  /-- The analytic frozen number is computed from the face areas. -/
  frozen_computed : row.fixed = areaFrozen v L hL ρ row.key frozen_chart
  /-- The opposite-edge feet certificate at the row's own face permutation. -/
  feet : PhysicalRowFeet (periodVertices v L hL) ρ row
  /-- The contact triangle of the row. -/
  cycle : Triple
  /-- The contact triangle meets all four closed faces and an active edge. -/
  cycle_feasible : FeasibleTriangle v cycle
  /-- Its perimeter is least among all such active contact triangles. -/
  cycle_least : ∀ q : Triple, FeasibleTriangle v q → trianglePerimeter cycle ≤ trianglePerimeter q
  /-- Its perimeter is the row's period. -/
  cycle_clock : trianglePerimeter cycle = L
  /-- The marked contact of the cycle is the common foot on the edge where the
  two active faces meet. -/
  cycle_contact : cycle.1 = mirrorFoot v ρ s

/-- The contact set of the row: the convex hull of its contact triangle. -/
def PhysicalRow.contact {v : Fin 4 → E3} {hv : AffineIndependent ℝ v}
    {L : ℝ} {hL : 0 < L} (p : PhysicalRow v hv L hL) : Set Point :=
  contactSet p.cycle

/-- The rows are in bijection with the convex hulls of the contact triangles of least perimeter that
mark an active edge. -/
def CompleteFirstActiveCensus (v : Fin 4 → E3) (hv : AffineIndependent ℝ v)
    (L : ℝ) (hL : 0 < L) {n : ℕ} (rows : Fin n → PhysicalRow v hv L hL) : Prop :=
  Set.BijOn (fun i => (rows i).contact) Set.univ {S | MinimizingContactSet v L S}

end HearingTetrahedra.Rigidity
