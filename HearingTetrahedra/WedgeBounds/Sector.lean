import HearingTetrahedra.WedgeBounds.CrossSection

/-!
# The angle bound from the altitude inequalities

In the section normal to one edge, the opposite edge must be strictly longer than either side
from the apex. Only the two altitudes at the vertices opposite the axis are needed for each
angle.
-/

noncomputable section

namespace HearingTetrahedra.WedgeBounds

open InnerProductGeometry Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interior dihedral at the axis through `i,k`, measured in a normal section. -/
def edgeOpening (i k h j : E) : ℝ :=
  angle (transverse (k - i) (h - i)) (transverse (k - i) (j - i))

end HearingTetrahedra.WedgeBounds
