import HearingTetrahedra.Wave.RowEvaluation.FrontKernel
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-! # The direction measure before transverse matching
The variables are the common axial projection and one angular component from each
hemisphere. The map below sends them to the transverse difference and the positive circle
ordinate. Its absolute determinant is computed on the open physical box, not just at the
central point. -/
noncomputable section
open Function MeasureTheory Set
namespace HearingTetrahedra.Wave.RowEvaluation

/-- Three ordinates: common axial, first angular, second angular. -/
abbrev MirrorTriple := Fin 3 → ℝ

/-- Positive radial component in the hemisphere. -/
def mirrorRad (j : Fin 3) (v : MirrorTriple) := radialCosine (v 0) (v j)

/-- One developed coordinate of the ray. The coefficients are components of the axial,
angular, and radial unit vectors in the same frame. -/
def mirrorComponent (E G N : ℝ) (j : Fin 3) (v : MirrorTriple) : ℝ :=
  E * v 0 + G * v j + N * mirrorRad j v

/-- Developed transverse horizontal ordinate. -/
def mirrorH (a b c d : ℝ) (j : Fin 3) := mirrorComponent b (c/d) (-a*b/d) j

/-- Developed transverse vertical ordinate. -/
def mirrorU (a b c d : ℝ) (j : Fin 3) := mirrorComponent c (-b/d) (-a*c/d) j

/-- Developed longitudinal cosine. -/
def mirrorQ (a d : ℝ) (j : Fin 3) (v : MirrorTriple) := a * v 0 + d * mirrorRad j v

/-- Native-to-developed coordinates. The final ordinate is taken from the first ray. -/
def mirrorMatch (a b c d : ℝ) (v : MirrorTriple) : MirrorTriple :=
  ![mirrorH a b c d 1 v - mirrorH a (-b) c d 2 v,
    mirrorU a b c d 1 v - mirrorU a (-b) c d 2 v, mirrorU a b c d 1 v]

/-- The horizontal derivative of the common-edge difference in the two developed charts. -/
def mirrorSlope (a b c d : ℝ) (v : MirrorTriple) : ℝ :=
  (b - a*mirrorH a b c d 1 v/mirrorQ a d 1 v) -
    (-b - a*mirrorH a (-b) c d 2 v/mirrorQ a d 2 v)

private theorem mirrorComponent_diff (E G N : ℝ) (j : Fin 3) (v : MirrorTriple)
    (hr : 0 < 1 - v 0 ^ 2 - v j ^ 2) :
    ∃ A : MirrorTriple →L[ℝ] ℝ, HasFDerivAt (mirrorComponent E G N j) A v ∧
      ∀ t, A t = (E - N * v 0 / mirrorRad j v)*t 0 + (G - N * v j / mirrorRad j v)*t j := by
  have he := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) v
  have hg := hasFDerivAt_apply (𝕜 := ℝ) j v
  have hs := ((he.mul he).const_sub (1 : ℝ)).sub (hg.mul hg)
  have hpos : (1 - v 0 * v 0 - v j * v j) ≠ 0 := by simpa only [pow_two] using hr.ne'
  have hd := hs.sqrt hpos
  have h := ((he.const_mul E).add (hg.const_mul G)).add (hd.const_mul N)
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [mirrorComponent, mirrorRad, radialCosine, pow_two]), ?_⟩
  intro t
  have hroot := (Real.sqrt_pos.mpr hr).ne'
  simp [mirrorRad, radialCosine, smul_eq_mul, ← pow_two]
  field_simp [hroot]
  ring

private theorem mirror_pair_det (a b c d e g r : ℝ) (hd : d ≠ 0) (hr : r ≠ 0)
    (hd2 : d^2 = b^2 + c^2) :
    (b-(-a*b/d)*e/r)*(-b/d-(-a*c/d)*g/r) -
      (c/d-(-a*b/d)*g/r)*(c-(-a*c/d)*e/r) = -(a*e+d*r)/r := by
  calc
    _ = -((b^2+c^2)/d)*(1+a*e/(d*r)) := by
      field_simp [hd,hr]
      ring
    _ = _ := by
      rw [← hd2]
      field_simp [hd,hr]
      ring

private theorem mirror_vertical (a b c d e g r : ℝ) (hd : d ≠ 0) (hr : r ≠ 0)
    (hq : a*e+d*r ≠ 0) (had : a^2+d^2=1) :
    -b/d-(-a*c/d)*g/r = (-(a*e+d*r)/r)*
      (b - a*(b*e+(c/d)*g+(-a*b/d)*r)/(a*e+d*r)) := by
  have hbq : b*(a*e+d*r)-a*(b*e+(c/d)*g+(-a*b/d)*r)=(b*r-a*c*g)/d := by
    calc
      _ = ((a^2+d^2)*b*r-a*c*g)/d := by
        field_simp [hd]
        ring
      _ = _ := by rw [had]; ring
  calc
    _ = -((b*r-a*c*g)/d)/r := by
      field_simp [hd,hr]
      ring
    _ = _ := by
      rw [← hbq]
      field_simp [hr,hq]

/-- The determinant of the native-to-matched map off the closed slice. -/
theorem mirrorMatch_differential (a b c d : ℝ) (v : MirrorTriple) (hd : d ≠ 0)
    (hbc : d^2 = b^2+c^2) (had : a^2+d^2=1)
    (hp : 0 < 1-v 0^2-v 1^2) (hm : 0 < 1-v 0^2-v 2^2)
    (hqp : mirrorQ a d 1 v ≠ 0) (hqm : mirrorQ a d 2 v ≠ 0) :
    DifferentiableAt ℝ (mirrorMatch a b c d) v ∧
      (fderiv ℝ (mirrorMatch a b c d) v).det =
        -(mirrorQ a d 1 v * mirrorQ a d 2 v / (mirrorRad 1 v * mirrorRad 2 v)) *
          mirrorSlope a b c d v := by
  obtain ⟨H, hH, eH⟩ := mirrorComponent_diff b (c/d) (-a*b/d) 1 v hp
  obtain ⟨H', hH', eH'⟩ := mirrorComponent_diff (-b) (c/d) (-a*(-b)/d) 2 v hm
  obtain ⟨U, hU, eU⟩ := mirrorComponent_diff c (-b/d) (-a*c/d) 1 v hp
  obtain ⟨U', hU', eU'⟩ := mirrorComponent_diff c (-(-b)/d) (-a*c/d) 2 v hm
  let J : MirrorTriple →L[ℝ] MirrorTriple := ContinuousLinearMap.pi ![H-H', U-U', U]
  have hJ : HasFDerivAt (mirrorMatch a b c d) J v := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · exact hH.sub hH'
    · exact hU.sub hU'
    · simpa [J, mirrorMatch, mirrorU] using hU
  refine ⟨hJ.differentiableAt, ?_⟩
  rw [hJ.fderiv]
  let A (s : ℝ) (j : Fin 3) := s-(-a*s/d)*v 0/mirrorRad j v
  let B (s : ℝ) (j : Fin 3) := c/d-(-a*s/d)*v j/mirrorRad j v
  let C (j : Fin 3) := c-(-a*c/d)*v 0/mirrorRad j v
  let D (s : ℝ) (j : Fin 3) := -s/d-(-a*c/d)*v j/mirrorRad j v
  have hmat : LinearMap.toMatrix' J.toLinearMap =
      !![A b 1-A (-b) 2, B b 1, -B (-b) 2; C 1-C 2, D b 1, -D (-b) 2; C 1, D b 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, J, eH, eU, eH', eU', A, B, C, D]
  have hdet : J.toLinearMap.det = D (-b) 2 * (A b 1 * D b 1 - B b 1 * C 1) -
      D b 1 * (A (-b) 2 * D (-b) 2 - B (-b) 2 * C 2) := by
    rw [← LinearMap.det_toMatrix', hmat, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  have hrp : mirrorRad 1 v ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hrm : mirrorRad 2 v ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hbc' : d^2 = (-b)^2+c^2 := by simpa using hbc
  have hdp : A b 1 * D b 1 - B b 1 * C 1 = -(mirrorQ a d 1 v)/mirrorRad 1 v :=
    mirror_pair_det a b c d _ _ _ hd hrp hbc
  have hdm : A (-b) 2 * D (-b) 2 - B (-b) 2 * C 2 = -(mirrorQ a d 2 v)/mirrorRad 2 v :=
    mirror_pair_det a (-b) c d _ _ _ hd hrm hbc'
  have hvp : D b 1 = (-(mirrorQ a d 1 v)/mirrorRad 1 v)*
      (b-a*mirrorH a b c d 1 v/mirrorQ a d 1 v) :=
    mirror_vertical a b c d _ _ _ hd hrp hqp had
  have hvm : D (-b) 2 = (-(mirrorQ a d 2 v)/mirrorRad 2 v)*
      (-b-a*mirrorH a (-b) c d 2 v/mirrorQ a d 2 v) :=
    mirror_vertical a (-b) c d _ _ _ hd hrm hqm had
  change J.toLinearMap.det = _
  rw [hdet, hdp, hdm, hvp, hvm, mirrorSlope]
  field_simp [hrp,hrm,hqp,hqm]
  ring

end HearingTetrahedra.Wave.RowEvaluation
