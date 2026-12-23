import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.FirstActive.MarkedFoot
import HearingTetrahedra.Wave.FirstArrival.ContactKinds
import Mathlib.Tactic

/-! # Building physical ordinary rows from their marked geometry -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ActiveRow.Geometry HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow
open HearingTetrahedra.AreaNormals (len opening)
open Real Matrix WithLp
open scoped BigOperators RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- The two geometric ordinary cases needed for strict ties and the two-touch
triangle. The label is an output of the geometric case, not an input row tag. -/
inductive OrdinaryContactKind
  | openMirrors
  | orthogonalRetrace

/-- The analytic owner produced by a geometric case. -/
def OrdinaryContactKind.slot : OrdinaryContactKind → Slot
  | .openMirrors => .c3
  | .orthogonalRetrace => .ordinaryHA

/-- Normalized feet force the radial displacement; it does not have to be
added as a new hypothesis to the open-foot geometric certificate. -/
theorem radial_of_normalizedFeet (w : Face → Point) (hw : AffineIndependent ℝ w)
    (ρ : Equiv.Perm Face) (f : Inverse.OpenOppositeFeet w ρ) :
    ∃ μ : ℝ, AreaNormals.footDisplacement w ρ f.s f.t =
      μ • (baryNormal w (ρ 2) + baryNormal w (ρ 3)) := by
  refine ⟨(Inverse.resultantSq w ρ)⁻¹, ?_⟩
  rw [Inverse.displacement_of_openFeet w hw ρ f, ← smul_neg,
    ← Inverse.mirror_axis_eq_neg]
  simp only [Inverse.mirrorAxis, Inverse.barycentricNormal_eq_baryNormal]

/-- The product of the physical normal lengths is exactly the normalized area
product, including the volume factor for all four faces. -/
theorem normalProduct_eq_normalizedAreaProduct (w : Face → Point)
    (hw : AffineIndependent ℝ w) (ρ : Equiv.Perm Face) :
    len (baryNormal w (ρ 0))*len (baryNormal w (ρ 1))*
      len (baryNormal w (ρ 2))*len (baryNormal w (ρ 3)) = Rigidity.normalizedAreaProduct w := by
  have hd : 3*volume w ≠ 0 := mul_ne_zero (by norm_num) (volume_pos w hw).ne'
  have he := Equiv.prod_comp ρ (faceArea w)
  simp only [Fin.prod_univ_four] at he
  unfold Rigidity.normalizedAreaProduct faceAreaProduct
  simp only [len_bary w hw, Fin.prod_univ_four]
  rw [← he]
  ring

/-- The key identity in original length units follows from the measured
normalized chord and the normalized determinant theorem. -/
theorem computedKey_law {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face)
    (f : Inverse.OpenOppositeFeet (Rigidity.periodVertices v L hL) ρ)
    (hm : len (mirrorChord (unitVec (baryNormal (Rigidity.periodVertices v L hL) (ρ 2)))
      (unitVec (baryNormal (Rigidity.periodVertices v L hL) (ρ 3)))
      (AreaNormals.footDisplacement (Rigidity.periodVertices v L hL) ρ f.s f.t)) = 2)
    (ha : ∀ z : ℤ, π / opening (baryNormal (Rigidity.periodVertices v L hL) (ρ 0))
      (baryNormal (Rigidity.periodVertices v L hL) (ρ 1)) ≠ (z : ℝ)) :
    let w := Rigidity.periodVertices v L hL
    let hw := Rigidity.affineIndependent_periodVertices hv L hL
    let k := keyOfMark w hw ρ f.s f.t (radial_of_normalizedFeet w hw ρ f) hm ha
    k.skew * sin k.angle = (2/L) * Rigidity.normalizedKeyScale v := by
  dsimp only
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  let hr := radial_of_normalizedFeet w hw ρ f
  have hk := (tetrahedron_key w hw ρ f.s f.t hr hm).2
  rw [normalProduct_eq_normalizedAreaProduct w hw ρ] at hk
  change _ = Rigidity.normalizedKeyScale w at hk
  change edgeSkew (baryNormal w (ρ 0)) (baryNormal w (ρ 1)) (baryNormal w (ρ 2))
      (baryNormal w (ρ 3)) * sin (opening (baryNormal w (ρ 0)) (baryNormal w (ρ 1))) =
    (2/L)*Rigidity.normalizedKeyScale v
  exact hk.trans (Rigidity.normalizedKeyScale_dilate (div_pos (by norm_num) hL) v)

/-- Assemble every field of an ordinary physical row. Inputs are a marked minimizing contact, measured chord and the scalar angular guards.
The fixed number, key, multiplicity and ownership are constructed here. -/
def ordinaryRowOfChord {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) (ρ : Equiv.Perm Face)
    (f : Inverse.OpenOppositeFeet (Rigidity.periodVertices v L hL) ρ)
    (hm : len (mirrorChord (unitVec (baryNormal (Rigidity.periodVertices v L hL) (ρ 2)))
      (unitVec (baryNormal (Rigidity.periodVertices v L hL) (ρ 3)))
      (AreaNormals.footDisplacement (Rigidity.periodVertices v L hL) ρ f.s f.t)) = 2)
    (ha : ∀ z : ℤ, π / opening (baryNormal (Rigidity.periodVertices v L hL) (ρ 0))
      (baryNormal (Rigidity.periodVertices v L hL) (ρ 1)) ≠ (z : ℝ))
    (kind : OrdinaryContactKind) (q : Triple)
    (hq : FeasibleTriangle v q) (hmin : ∀ u : Triple, FeasibleTriangle v u →
      trianglePerimeter q ≤ trianglePerimeter u)
    (hc : trianglePerimeter q = L) (hcontact : q.1 = Rigidity.mirrorFoot v ρ f.s)
    (hsort : faceArea v (ρ 0) ≤ faceArea v (ρ 1))
    (hangle : let w := Rigidity.periodVertices v L hL
      let hw := Rigidity.affineIndependent_periodVertices hv L hL
      let k := keyOfMark w hw ρ f.s f.t (radial_of_normalizedFeet w hw ρ f) hm ha
      Rigidity.areaFrozenAngle v L hL ρ k ≤ k.angle/2 ∧
        |Rigidity.areaFrozenAngle v L hL ρ k| < π/2)
    (hshape : let w := Rigidity.periodVertices v L hL
      let hw := Rigidity.affineIndependent_periodVertices hv L hL
      let k := keyOfMark w hw ρ f.s f.t (radial_of_normalizedFeet w hw ρ f) hm ha
      match kind with
      | .openMirrors => k.Q < 1
      | .orthogonalRetrace => k.Q = 1 ∧ π/3 < k.angle ∧ k.angle < π/2 ∧
          k.den (tan (Rigidity.areaFrozenAngle v L hL ρ k)) ≠ 0) :
    Rigidity.PhysicalRow v hv L hL := by
  let w := Rigidity.periodVertices v L hL
  have hw := Rigidity.affineIndependent_periodVertices hv L hL
  let hr := radial_of_normalizedFeet w hw ρ f
  let k := keyOfMark w hw ρ f.s f.t hr hm ha
  let fr := Rigidity.areaFrozen v L hL ρ k hangle.2
  have hs : match kind.slot with
      | .c3 => k.Q < 1
      | .ordinaryPlanar | .capPlanar => k.Q < 1 ∧ k.skew = 1 ∧ fr.isZeroAngle
      | .ordinaryHA => k.Q = 1 ∧ π/3 < k.angle ∧ k.angle < π/2 ∧ fr.isRegular
      | .apex => k.Q < 1 ∧ k.skew = 1 ∧ π/3 < k.angle ∧ k.angle < π/2
      | .tieI | .tieK => k.Q = 1 ∧ π/3 < k.angle ∧ k.angle < π/2 ∧ fr.isPole := by
    cases kind with
    | openMirrors => exact hshape
    | orthogonalRetrace =>
      obtain ⟨hQ,hβ,hβ',hden⟩ := hshape
      refine ⟨hQ,hβ,hβ',?_⟩
      have hden' : k.den (tan (Rigidity.areaFrozenAngle v L hL ρ k)) ≠ 0 := hden
      simp only [fr, Rigidity.areaFrozen, Rigidity.frozenOfAngle, dif_neg hden', Frozen.isRegular]
  let r : Row := ⟨kind.slot,k,fr,hs⟩
  exact {
    row := r, ρ := ρ, s := f.s, t := f.t, radial := hr, measured := hm,
    active := ha, key_computed := rfl, key_law := computedKey_law hv hL ρ f hm ha,
    active_sorted := hsort, frozen_le_half := hangle.1, frozen_chart := hangle.2,
    frozen_computed := rfl, feet := ⟨fun _ => f⟩, cycle := q,
    cycle_feasible := hq, cycle_least := hmin, cycle_clock := hc, cycle_contact := hcontact }

/-- Abstractly enumerate given physical rows once per minimizing hull.
Repeated analytic keys never identify distinct hulls. -/
theorem complete_of_finite_hull_cover {v : Face → Point} (hv : AffineIndependent ℝ v)
    {L : ℝ} (hL : 0 < L) {n : ℕ} (_N : 0 < n)
    (hulls : Fin n → {S : Set Point // Rigidity.MinimizingContactSet v L S})
    (he : Function.Bijective hulls)
    (supply : ∀ i, ∃ r : Rigidity.PhysicalRow v hv L hL, r.contact = (hulls i).val) :
    ∃ rows : Fin n → Rigidity.PhysicalRow v hv L hL,
      Rigidity.CompleteFirstActiveCensus v hv L hL rows := by
  classical
  choose row hrow using supply
  refine ⟨row, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change Rigidity.MinimizingContactSet v L (row i).contact
    rw [hrow i]
    exact (hulls i).property
  · intro i hi j hj hjj
    apply he.1
    exact Subtype.ext ((hrow i).symm.trans (hjj.trans (hrow j)))
  · intro S hS
    obtain ⟨i,hi⟩ := he.2 ⟨S,hS⟩
    exact ⟨i,Set.mem_univ _,(hrow i).trans (congrArg Subtype.val hi)⟩

end HearingTetrahedra.Wave.FirstArrival
