import HearingTetrahedra.GermFormula.BlockFourSections
import HearingTetrahedra.GermFormula.PlanarPolar

/-! # The two angular wall images are the usual reflected half-plane densities

All identifications use the signed inward distances on the optical
window. The cosine of the difference of two unsigned wall angles cannot
in general be used on opposite sides of a wall.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory InnerProductGeometry BridgeLaw
open scoped ENNReal InnerProductSpace

def wallDistance (e x : BlockPlane) : ℝ := ⟪e,x⟫_ℝ / ‖e‖

private lemma distance_one (D : PlanarBlock) {x : BlockPlane} (hx : 0<⟪D.a,x⟫_ℝ) :
    wallDistance D.a x = ‖x‖ * sin (angle D.wall x) := by
  rw [← (wallCoords_angle D x hx).1,wallCoords_zero]
  unfold wallDistance
  ring

private lemma distance_two (D : PlanarBlock) (U : OpticalWindows D) {x : BlockPlane}
    (hx : 0<⟪D.a,x⟫_ℝ) :
    wallDistance D.b x = ‖x‖ * sin (D.theta-angle D.wall x) := by
  obtain ⟨h₀,h₁⟩ := wallCoords_angle D x hx
  obtain ⟨hb₀,hb₁⟩ := second_normal_coords D U
  rw [wallDistance,wallCoords_dot D,h₀,h₁,hb₀,hb₁,sin_sub]
  field_simp [(norm_pos_iff.mpr (planar_b_ne D)).ne']; ring

private lemma wall_sub (c z p q : ℝ) :
    c*exp (z*cos (p-q))-c*exp (z*cos (p+q)) =
      (c*exp (z*cos (p-q)))*(1-exp (-(2*z*sin p*sin q))) := by
  rw [mul_sub,mul_one, mul_assoc,← exp_add]
  rw [Real.cos_sub,Real.cos_add]
  congr 3; ring

/-- Exact physical image factors at a window endpoint. In particular the
normal-displacement exponent has denominator time T, not 2T or 4T. -/
theorem optical_wall_distance_factors (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) {x y : BlockPlane} (hc : y ∈ localEndpoints D U n x) :
    physicalFirstWall D n x y = physicalFreeImage D n x y *
        (1-exp (-(wallDistance D.a x*wallDistance D.a y/(n:ℝ)))) ∧
    physicalSecondWall D n x y = physicalFreeImage D n x y *
        (1-exp (-(wallDistance D.b x*wallDistance D.b y/(n:ℝ)))) := by
  have hc' : crossingCut D U n x y := hc
  rcases hc' with ⟨_,_,_,_,hxa,_,hya,_,_,_⟩
  let p := angle D.wall x
  let q := angle D.wall y
  let z := ‖x‖*‖y‖/(2*(n:ℝ))
  let c := 1/(4*π*(n:ℝ))*exp (-(‖x‖^2+‖y‖^2)/(4*(n:ℝ)))
  constructor
  · rw [distance_one D hxa,distance_one D hya]
    change c*exp (z*cos (p-q))-c*exp (z*cos (p+q)) =
      (c*exp (z*cos (p-q)))*(1-exp (-((‖x‖*sin p)*(‖y‖*sin q)/(n:ℝ))))
    rw [wall_sub]
    dsimp only [z]
    congr 4; ring
  · rw [distance_two D U hxa,distance_two D U hya]
    let p' := D.theta-p
    let q' := D.theta-q
    have h1 : cos (p'-q')=cos (p-q) := by
      rw [show p'-q'= -(p-q) by dsimp [p',q']; ring,Real.cos_neg]
    have h2 : cos (p'+q')=cos (p+q-2*D.theta) := by
      rw [show p'+q'= -(p+q-2*D.theta) by dsimp [p',q']; ring,Real.cos_neg]
    change c*exp (z*cos (p-q))-c*exp (z*cos (p+q-2*D.theta)) =
      (c*exp (z*cos (p-q)))*(1-exp (-((‖x‖*sin p')*(‖y‖*sin q')/(n:ℝ))))
    rw [← h1,← h2,wall_sub]
    dsimp only [z]
    congr 4; ring

/-- Pointwise nonnegativity for all three non-wedge section
densities; no almost-everywhere modification or target law is needed. -/
theorem local_three_images_nonneg (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) (hn : 0<n) {x y : BlockPlane} (hc : y∈localEndpoints D U n x) :
    0≤physicalFreeImage D n x y ∧ 0≤physicalFirstWall D n x y ∧ 0≤physicalSecondWall D n x y := by
  have hF : 0≤physicalFreeImage D n x y := by unfold physicalFreeImage physicalAngularImage; positivity
  obtain ⟨ha,hb⟩ := optical_wall_distance_factors D U n hc
  have hc' : crossingCut D U n x y := hc
  rcases hc' with ⟨_,_,_,_,hxa,hxb,hya,hyb,_,_⟩
  have f (e : BlockPlane) (hx : 0<⟪e,x⟫_ℝ) (hy : 0<⟪e,y⟫_ℝ) :
      0 ≤ 1-exp (-(wallDistance e x*wallDistance e y/(n:ℝ))) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    unfold wallDistance
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (div_nonneg hx.le (norm_nonneg _))
      (div_nonneg hy.le (norm_nonneg _))) (Nat.cast_nonneg n))
  rw [ha,hb]
  exact ⟨hF,mul_nonneg hF (f D.a hxa hya),mul_nonneg hF (f D.b hxb hyb)⟩

end HearingTetrahedra.GermFormula.BlockAmplitude
