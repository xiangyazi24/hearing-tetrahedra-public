import HearingTetrahedra.AreaNormals.CrelleRelation
import HearingTetrahedra.HeatTrace.Readings
import HearingTetrahedra.StrictTie.OutwardGram
import HearingTetrahedra.ContactTypes.Certificates

/-!
# Leading heat coefficients and the Crelle relation

The thirteen comparisons of types that are settled by the equality of the products `q P²`.  A `FourContactRow` is a four-contact return
chart of a tetrahedron.  Its Crelle equation is proved from the equidistant sphere data, rather
than added as an analytic hypothesis.  The other hypotheses are exactly the common volume,
common attained radius, and the zero or nonzero numerator appropriate to the geometric type.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes WithLp
open StrictTie

/-- A return chart whose four cumulative vertices lie on one sphere. -/
structure FourContactRow (v : Face → Point) where
  /-- The order of the four area steps. -/
  order : Equiv.Perm Face
  /-- The common circumcenter of the four cumulative vertices. -/
  center : Point
  /-- The first barycentric coordinate of the center. -/
  weight₀ : ℝ
  /-- The second barycentric coordinate of the center. -/
  weight₁ : ℝ
  /-- The third barycentric coordinate of the center. -/
  weight₂ : ℝ
  /-- The common circumradius in area-normal units. -/
  radius : ℝ
  /-- The center is the stated affine combination of the three nonzero vertices. -/
  center_eq : center = weight₀ • steps v (order 0) +
    weight₁ • (steps v (order 0) + steps v (order 1)) +
    weight₂ • (-steps v (order 2))
  /-- The initial cumulative vertex is on the sphere. -/
  center_norm : ‖center‖ = radius
  /-- The first nonzero cumulative vertex is on the sphere. -/
  first_contact : ‖steps v (order 0) - center‖ = radius
  /-- The second nonzero cumulative vertex is on the sphere. -/
  second_contact : ‖steps v (order 0) + steps v (order 1) - center‖ = radius
  /-- The third nonzero cumulative vertex is on the sphere. -/
  third_contact : ‖-steps v (order 2) - center‖ = radius

/-- The signed Crelle numerator of an ordered physical return chart. -/
def signedCrelleNumerator (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  ‖Z‖ ^ 2 * ‖X - Y‖ ^ 2 - ‖X‖ ^ 2 * ‖Y - Z‖ ^ 2 -
    ‖Y‖ ^ 2 * ‖Z - X‖ ^ 2

/-- The four area steps sum to zero after any face permutation. -/
theorem steps_balance (v : Face → Point) (σ : Equiv.Perm Face) :
    steps v (σ 0) + steps v (σ 1) + steps v (σ 2) + steps v (σ 3) = 0 := by
  have h := congrArg (toLp 2) (AreaNormals.outward_balance v σ)
  simpa only [steps, toLp_add, toLp_zero] using h

/-- The consecutive lengths in a physical return chart are the four face areas. -/
theorem return_length_product (v : Face → Point) (σ : Equiv.Perm Face) :
    let X := steps v (σ 0)
    let Z := X + steps v (σ 1)
    let Y := -steps v (σ 2)
    ‖X‖ * ‖Z - X‖ * ‖Y - Z‖ * ‖Y‖ = faceAreaProduct v := by
  dsimp only
  have hb := steps_balance v σ
  have hlast : steps v (σ 3) =
      -(steps v (σ 0) + steps v (σ 1) + steps v (σ 2)) :=
    eq_neg_of_add_eq_zero_right hb
  have hYZ : -steps v (σ 2) - (steps v (σ 0) + steps v (σ 1)) =
      steps v (σ 3) := by
    calc
      _ = -(steps v (σ 0) + steps v (σ 1) + steps v (σ 2)) := by abel
      _ = steps v (σ 3) := hlast.symm
  rw [hYZ]
  simp only [add_sub_cancel_left]
  calc
    _ = ∏ i, ‖steps v (σ i)‖ := by simp only [Fin.prod_univ_four, norm_neg]; ring
    _ = ∏ i, faceArea v (σ i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact Outward.outward_norm v (σ i)
    _ = faceAreaProduct v := by
      simpa only [faceAreaProduct] using Equiv.prod_comp σ (faceArea v)

/-- Every four-contact row satisfies the Crelle equation for the face-area
product, the squared area-vector determinant, and its own signed numerator. -/
theorem FourContactRow.crelle {v : Face → Point} (r : FourContactRow v) :
    CrelleEquation (faceAreaProduct v) ((9 * volume v ^ 2 / 2) ^ 2)
      r.radius (signedCrelleNumerator v r.order) := by
  have h := AreaNormals.CrelleRelation.physical_row v r.order r.center
    r.weight₀ r.weight₁ r.weight₂ r.radius r.center_eq r.center_norm
    r.first_contact r.second_contact r.third_contact
  have hp := return_length_product v r.order
  simp only [steps] at hp
  rw [hp] at h
  exact h

end HearingTetrahedra.HeatPairs
