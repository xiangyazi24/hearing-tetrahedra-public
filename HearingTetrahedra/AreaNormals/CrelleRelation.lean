import HearingTetrahedra.StrictTie.HeatDefects
import HearingTetrahedra.AreaNormals.OpenFeet
import Mathlib.Tactic.LinearCombination
/-! The Crelle relation on the physical cumulative row (0,X,Z,Y). -/
noncomputable section
namespace HearingTetrahedra.AreaNormals.CrelleRelation
open TetraGram AreaNormals Matrix WithLp StrictTie
open scoped RealInnerProductSpace

/-- Gram determinant of the three nonzero cumulative points. -/
def minors (x z y u v m : ℝ) : ℝ :=
  x*z*y + 2*u*v*m - x*m^2 - z*v^2 - y*u^2

/-- Signed squared-diagonal product less the two squared opposite-edge products. -/
def signedSum (x z y u v m : ℝ) : ℝ :=
  z*(x+y-2*v) - x*(z+y-2*m) - y*(x+z-2*u)

/-- The adjugate certificate, evaluated on the three circumcenter equations. -/
theorem center_identity (x z y u v m i j k r : ℝ)
    (hx : x = 2*(i*x+j*u+k*v)) (hz : z = 2*(i*u+j*z+k*m))
    (hy : y = 2*(i*v+j*m+k*y)) (hr : 2*r^2 = i*x+j*z+k*y) :
    4 * minors x z y u v m * r^2 =
      x*(x+z-2*u)*(z+y-2*m)*y - (signedSum x z y u v m)^2/4 := by
  unfold minors signedSum
  linear_combination
    2*(x*z*y+2*u*v*m-x*m^2-z*v^2-y*u^2)*hr -
    ((z*y-m^2)*x+(v*m-u*y)*z+(u*m-v*z)*y)*hx -
    ((v*m-u*y)*x+(x*y-v^2)*z+(u*v-x*m)*y)*hz -
    ((u*m-v*z)*x+(u*v-x*m)*z+(x*z-u^2)*y)*hy

/-- A four-contact row gives the scalar Crelle equation, including
when some of its barycentric weights vanish. -/
theorem four_contact (X Z Y O : Point) (i j k r : ℝ)
    (hO : O = i • X + j • Z + k • Y) (h₀ : ‖O‖ = r)
    (hX : ‖X-O‖ = r) (hZ : ‖Z-O‖ = r) (hY : ‖Y-O‖ = r) :
    CrelleEquation (‖X‖ * ‖Z-X‖ * ‖Y-Z‖ * ‖Y‖)
      (minors (‖X‖^2) (‖Z‖^2) (‖Y‖^2) ⟪X, Z⟫ ⟪X, Y⟫ ⟪Z, Y⟫) r
      (‖Z‖^2*‖X-Y‖^2 - ‖X‖^2*‖Y-Z‖^2 - ‖Y‖^2*‖Z-X‖^2) := by
  have contact (p : Point) (hp : ‖p-O‖ = r) : ‖p‖^2 = 2*⟪p, O⟫ := by
    have h := norm_sub_sq_real p O
    rw [hp,h₀] at h
    linarith
  have expand (p : Point) :
      ⟪p, O⟫ = i*⟪p, X⟫+j*⟪p, Z⟫+k*⟪p, Y⟫ := by
    conv_lhs => rw [hO]
    simp only [inner_add_right,real_inner_smul_right]
  have hxx := contact X hX
  have hzz := contact Z hZ
  have hyy := contact Y hY
  have hx : ‖X‖^2 = 2*(i*‖X‖^2+j*⟪X, Z⟫+k*⟪X, Y⟫) := by
    simpa only [expand X,real_inner_self_eq_norm_sq] using hxx
  have hz : ‖Z‖^2 = 2*(i*⟪X, Z⟫+j*‖Z‖^2+k*⟪Z, Y⟫) := by
    simpa only [expand Z,real_inner_self_eq_norm_sq,real_inner_comm Z X] using hzz
  have hy : ‖Y‖^2 = 2*(i*⟪X, Y⟫+j*⟪Z, Y⟫+k*‖Y‖^2) := by
    simpa only [expand Y,real_inner_self_eq_norm_sq,real_inner_comm Y X,
      real_inner_comm Y Z] using hyy
  have hh := expand O
  rw [real_inner_self_eq_norm_sq,h₀] at hh
  have hOX : ⟪O, X⟫ = ⟪X, O⟫ := real_inner_comm _ _
  have hOZ : ⟪O, Z⟫ = ⟪Z, O⟫ := real_inner_comm _ _
  have hOY : ⟪O, Y⟫ = ⟪Y, O⟫ := real_inner_comm _ _
  rw [hOX,hOZ,hOY] at hh
  have hr : 2*r^2 = i*‖X‖^2+j*‖Z‖^2+k*‖Y‖^2 := by
    linear_combination 2*hh-i*hxx-j*hzz-k*hyy
  have h := center_identity _ _ _ _ _ _ i j k r hx hz hy hr
  unfold CrelleEquation
  rw [mul_pow,mul_pow,mul_pow,norm_sub_sq_real Z X,norm_sub_sq_real Y Z,norm_sub_sq_real X Y,
    show ⟪Z, X⟫ = ⟪X, Z⟫ from real_inner_comm _ _,
    show ⟪Y, Z⟫ = ⟪Z, Y⟫ from real_inner_comm _ _]
  unfold signedSum at h
  linear_combination h

/-- The Euclidean dot Gram determinant is the squared physical triple product. -/
theorem minors_dot (a b c : Fin 3 → ℝ) :
    minors (a⬝ᵥa) (b⬝ᵥb) (c⬝ᵥc) (a⬝ᵥb) (a⬝ᵥc) (b⬝ᵥc) =
      (a ⬝ᵥ (b ⨯₃ c))^2 := by
  simp [minors,cross_apply,dotProduct,Fin.sum_univ_three]
  ring

/-- In the physical row X=a, Z=a+b, Y=−c, the determinant is fixed by V
whatever the order; the orientation of the whole quadruple does not matter. -/
theorem physical_det (w : Face → Point) (σ : Equiv.Perm Face) :
    let a := outwardAreaVector w (σ 0)
    let b := outwardAreaVector w (σ 1)
    let c := outwardAreaVector w (σ 2)
    (a ⬝ᵥ ((a+b) ⨯₃ (-c)))^2 = (9 * volume w ^ 2 / 2)^2 := by
  dsimp only
  simp only [LinearMap.map_add₂,map_neg,dotProduct_add,dotProduct_neg,dot_self_cross,zero_add]
  have hd := areaVector_det w (i := σ 0) (j := σ 1) (k := σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))
  rw [←hd,←abs_pow,abs_sq]
  by_cases hs : 0 < signedContent w
  · simp [outwardAreaVector, if_pos hs]
  · simp only [outwardAreaVector,if_neg hs]
    ring

/-- A Euclidean Gram minor in the area chart is the squared coordinate triple. -/
theorem point_minors (X Z Y : Point) :
    minors (‖X‖^2) (‖Z‖^2) (‖Y‖^2) ⟪X, Z⟫ ⟪X, Y⟫ ⟪Z, Y⟫ =
      (ofLp X ⬝ᵥ (ofLp Z ⨯₃ ofLp Y))^2 := by
  rw [←real_inner_self_eq_norm_sq X,←real_inner_self_eq_norm_sq Z,
    ←real_inner_self_eq_norm_sq Y]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  simpa only [dotProduct_comm] using minors_dot (ofLp X) (ofLp Z) (ofLp Y)

/-- Crelle on the area-normal return frame, with the fixed determinant
of the original tetrahedron. Its four named lengths are consecutive physical
area-vector lengths in order σ0,σ1,σ3,σ2. -/
theorem physical_row (w : Face → Point) (σ : Equiv.Perm Face)
    (O : Point) (i j k r : ℝ) :
    let X := toLp 2 (outwardAreaVector w (σ 0))
    let Z := X + toLp 2 (outwardAreaVector w (σ 1))
    let Y := -toLp 2 (outwardAreaVector w (σ 2))
    O = i • X + j • Z + k • Y → ‖O‖ = r →
    ‖X-O‖ = r → ‖Z-O‖ = r → ‖Y-O‖ = r →
    CrelleEquation (‖X‖*‖Z-X‖*‖Y-Z‖*‖Y‖) ((9*volume w^2/2)^2) r
      (‖Z‖^2*‖X-Y‖^2 - ‖X‖^2*‖Y-Z‖^2 - ‖Y‖^2*‖Z-X‖^2) := by
  dsimp only
  intro hO h₀ hX hZ hY
  have h := four_contact _ _ _ O i j k r hO h₀ hX hZ hY
  rw [point_minors] at h
  simpa only [ofLp_add,ofLp_neg,ofLp_toLp,physical_det] using h

/-- The contact contribution to the triangle numerator is signed and already
in physical units. The companion's excess over the radius squared is 2(y−m). -/
theorem triangle_slack (x z y u v m i j : ℝ)
    (hz : z = 2*(i*u+j*z)) (hy : y = 2*(i*v+j*m)) :
    i * signedSum x z y u v m = 2*(z*j+x*i)*(m-y) := by
  unfold signedSum
  linear_combination -y*hz+z*hy

/-- Strictly inside companion gives strictly positive numerator, with no
unit-radius normalization and regardless of the inactive third radius. -/
theorem triangle_single_pos (x z y u v m i j : ℝ)
    (hx : 0 < x) (hz₀ : 0 < z) (hi : 0 < i) (hj : 0 < j) (hin : y < m)
    (hz : z = 2*(i*u+j*z)) (hy : y = 2*(i*v+j*m)) :
    0 < signedSum x z y u v m := by
  have h := triangle_slack x z y u v m i j hz hy
  have hp : 0 < 2*(z*j+x*i)*(m-y) := by
    exact mul_pos (mul_pos (by norm_num) (add_pos (mul_pos hz₀ hj) (mul_pos hx hi)))
      (sub_pos.mpr hin)
  by_contra! hn
  have hn₁ := mul_nonpos_of_nonneg_of_nonpos hi.le hn
  linarith only [hn₁,h,hp]

end HearingTetrahedra.AreaNormals.CrelleRelation
