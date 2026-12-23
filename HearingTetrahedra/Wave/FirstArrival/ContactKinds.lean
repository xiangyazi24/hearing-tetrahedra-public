import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.FirstActive.Uniform
import HearingTetrahedra.FirstActive.NonzeroPairClock
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Data.Fintype.EquivFin

/-!
# First-active contacts on ordered face charts

At a finite first-active time, the contact hulls, rather than face labels
or analytic keys, must be counted. We prove that every minimizing hull has a
representative on an ordered four-face chart. Reselecting corners can collapse
a leg; strict convexity enters exactly there. We also convert a finite covering
family of physical rows to a census without an assumed injectivity statement.
Distinct hulls with equal analytic keys remain distinct.

The finite list of rows follows from a family of rows that covers every marked minimizer. A finite number of
face orders does not imply that each order has finitely many minimizing hulls.
None of the results below assume a trace expansion.
-/

/-!
## Uniqueness of a minimizing hull on one ordered face chart

The following argument gives geometric uniqueness before analytic row
construction. Let both marked triples minimize the perimeter globally and
be feasible in the same chart (the same active pair and the same assignment
of the two remaining faces to the other corners). The chart is convex:
all of its spatial membership and named face incidences are affine side
constraints. The midpoint triple is feasible. By convexity of each of the
three edge norms its perimeter is at most the common minimum, so all three
edge triangle inequalities are equalities. Corresponding nonzero directed
edge vectors therefore have the same oriented direction.

If one triple is noncollinear, the linear dependence among its three
directed sides has one-dimensional space of coefficients. Thus the three
nonnegative scale factors for the other triple must be equal. Equality of
perimeters makes that factor one, so the second triple is a translate.
The two triples meet each of their assigned faces at the corresponding
vertices, hence the translation annihilates all four barycentric gradients.
The barycentric coordinate functions separate points of a nondegenerate
tetrahedron, so the translation is zero.

Otherwise both triples are collinear. Each has at least two nonzero
directed sides (the minimum is positive), so there is a corresponding
nonzero side and the two supporting lines are parallel. Fix an orientation
of their common direction. The hulls are equal-length segments (the
perimeter is twice the length), so their oriented endpoints translate by
one vector. Both hulls lie in each closed face half-space and meet its
plane. Along the fixed direction the sign of that face's barycentric
slope tells which endpoint minimizes that coordinate on *both* hulls; if
the slope is zero, both endpoints attain the minimum. Thus one corresponding
endpoint lies on the plane for each face in both hulls. The translation
annihilates the four gradients as above and the two hulls coincide.

After chart coverage, this gives at most one distinct minimizing hull per
unordered active edge, since the complementary mirror labels can be
exchanged by exchanging the two other corners. In particular the geometric
hulls number at most six. It also
does not supply a physical row (open feet, ownership, and the frozen value
are separate statements) or distinguish which charts attain the first clock.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.WedgeBounds HearingTetrahedra.FirstActive

namespace HearingTetrahedra.Wave.FirstArrival

/-- If reselecting two old corners keeps a positive perimeter, it keeps the
whole closed contact hull. This includes coincident selected corners. -/
theorem contactSet_reselect {a b c y z : Point}
    (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c)
    (hp : 0 < trianglePerimeter (a, b, c))
    (he : trianglePerimeter (a, y, z) = trianglePerimeter (a, b, c)) :
    Rigidity.contactSet (a, y, z) = Rigidity.contactSet (a, b, c) := by
  have viaAB (hl : dist a b + dist b a = trianglePerimeter (a, b, c)) :
      Rigidity.contactSet (a, b, c) = segment ℝ a b := by
    refine (Rigidity.contactSet_retraced (X := a) (P := b) (M := c) ?_).1
    apply mem_segment_iff_wbtw.mpr
    apply dist_add_dist_eq_iff.mp
    dsimp only [trianglePerimeter] at hl
    linarith only [hl, dist_comm a c, dist_comm b a, dist_comm b c]
  have viaAC (hl : dist a c + dist c a = trianglePerimeter (a, b, c)) :
      Rigidity.contactSet (a, b, c) = segment ℝ a c := by
    refine (Rigidity.contactSet_retraced (X := a) (P := c) (M := b) ?_).2
    apply mem_segment_iff_wbtw.mpr
    apply dist_add_dist_eq_iff.mp
    dsimp only [trianglePerimeter] at hl
    linarith only [hl]
  have dupLeft (x : Point) := Rigidity.contactSet_retraced (X := a) (P := x) (M := a)
    (left_mem_segment ℝ a x)
  have dupRight (x : Point) := Rigidity.contactSet_retraced (X := a) (P := x) (M := x)
    (right_mem_segment ℝ a x)
  rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;> subst y <;> subst z
  · have hzero : trianglePerimeter (a, b, c) = 0 := by
      simpa [trianglePerimeter] using he.symm
    exact False.elim (hp.ne' hzero)
  · exact (dupLeft b).2.trans (viaAB (by simpa [trianglePerimeter] using he)).symm
  · exact (dupLeft c).2.trans (viaAC (by simpa [trianglePerimeter] using he)).symm
  · exact (dupLeft b).1.trans (viaAB (by simpa [trianglePerimeter] using he)).symm
  · exact (dupRight b).1.trans (viaAB (by simpa [trianglePerimeter] using he)).symm
  · rfl
  · exact (dupLeft c).1.trans (viaAC (by simpa [trianglePerimeter] using he)).symm
  · exact (Rigidity.SameContactCycle.flip (a, b, c)).contactSet_eq.symm
  · exact (dupRight c).1.trans (viaAC (by simpa [trianglePerimeter] using he)).symm

/-- The ordered, fully marked representatives give exactly the minimizing
hulls. The marked corner is held fixed; the other two may be reselected, and
equality of perimeters is what prevents loss of the original hull. -/
theorem minimizingContactSet_iff_marked {v : Face → Point} {L : ℝ} {S : Set Point} :
    Rigidity.MinimizingContactSet v L S ↔
      ∃ (a b c d : Face) (x y z : Point), ActiveEdge v a b ∧
        MarkedTriangle v a b c d x y z ∧ Rigidity.contactSet (x, y, z) = S ∧
        trianglePerimeter (x, y, z) = L ∧
        ∀ u : Triple, FeasibleTriangle v u → L ≤ trianglePerimeter u := by
  constructor
  · rintro ⟨t, hS, ht, hp, hm⟩
    obtain ⟨hx, hy, hz, ⟨a, b, hab, hxa, hxb⟩, hall⟩ := ht
    obtain ⟨c, d, hcd, hcompl⟩ := opposite_pair hab.1
    have hf := four_of_compl_pair hab.1 hcd hcompl
    have pick (i : Face) : ∃ p : Point,
        (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧ Inside v p ∧ i ∈ faces v p := by
      rcases hall i with h | h | h
      · exact ⟨_, Or.inl rfl, hx, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), hy, h⟩
      · exact ⟨_, Or.inr (Or.inr rfl), hz, h⟩
    obtain ⟨y, hY, hyI, hyc⟩ := pick c
    obtain ⟨z, hZ, hzI, hzd⟩ := pick d
    have ha := feasible_of_faces hf t.1 y z hab hx hyI hzI hxa hxb hyc hzd
    have he := le_antisymm (ProductEndpoint.trianglePerimeter_reselect_le t hY hZ) (hm _ ha)
    have hpos : 0 < trianglePerimeter t :=
      trianglePerimeter_pos (v := v) ⟨hx, hy, hz, ⟨a, b, hab, hxa, hxb⟩, hall⟩
    refine ⟨a, b, c, d, t.1, y, z, hab, ⟨hf, hx, hyI, hzI, hxa, hxb, hyc, hzd⟩,
      (contactSet_reselect hY hZ hpos he).trans hS, he.trans hp, ?_⟩
    intro u hu
    exact hp.symm.le.trans (hm u hu)
  · rintro ⟨a, b, c, d, x, y, z, hab, hmark, hS, hp, hm⟩
    exact ⟨(x, y, z), hS, feasible_of_faces hmark.four x y z hab hmark.insideX
      hmark.insideY hmark.insideZ hmark.xa hmark.xb hmark.yc hmark.zd, hp,
      fun u hu => hp.le.trans (hm u hu)⟩

end HearingTetrahedra.Wave.FirstArrival
