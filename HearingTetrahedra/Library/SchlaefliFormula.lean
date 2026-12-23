import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The Euclidean Schläfli formula for a tetrahedron

For a differentiable motion of a nondegenerate tetrahedron, the edge lengths weighted
by the rates of the dihedral angles sum to zero. Differentiate the inner product of two unit face normals,
then multiply by the norms of the two area vectors. Each edge contributes
once to each incident face. The terms at each face cancel by the zero sum
of the four area vectors and the constancy of the unit normal's norm.
-/

noncomputable section

namespace HearingTetrahedra.TetraGram

open WithLp InnerProductGeometry NormedSpace
open scoped Matrix RealInnerProductSpace

variable {v : ℝ → Face → Point} {t : ℝ}

/-- Each oriented double-area vector is differentiable whenever the vertices are. -/
theorem differentiableAt_normal (hv : DifferentiableAt ℝ v t) (i : Face) :
    DifferentiableAt ℝ (fun s => normal (v s) i) t := by
  have hs (j : Face) (k : Fin 3) :
      DifferentiableAt ℝ (fun s => side (v s) j k) t :=
    differentiableAt_euclidean.mp
      ((differentiableAt_pi.mp hv j).sub (differentiableAt_pi.mp hv 0)) k
  have hc (j k : Face) :
      DifferentiableAt ℝ (fun s => (toLp 2 (side (v s) j ⨯₃ side (v s) k) : Point)) t := by
    apply differentiableAt_euclidean.mpr
    intro a
    fin_cases a
    · exact ((hs j 1).mul (hs k 2)).sub ((hs j 2).mul (hs k 1))
    · exact ((hs j 2).mul (hs k 0)).sub ((hs j 0).mul (hs k 2))
    · exact ((hs j 0).mul (hs k 1)).sub ((hs j 1).mul (hs k 0))
  fin_cases i
  · exact (((hc 2 3).add (hc 3 1)).add (hc 1 2)).neg
  · exact hc 2 3
  · exact hc 3 1
  · exact hc 1 2

/-- The unit normal to each face is differentiable at a nondegenerate configuration. -/
theorem differentiableAt_unitNormal (hv : DifferentiableAt ℝ v t)
    (ha : AffineIndependent ℝ (v t)) (i : Face) :
    DifferentiableAt ℝ (fun s => normalize (normal (v s) i)) t := by
  have hn := differentiableAt_normal hv i
  have hne := normal_ne_zero (v t) ha i
  exact ((hn.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hn

/-- The scalar product of normalized vectors is the argument of the angle's arccosine. -/
private theorem unit_inner (x y : Point) :
    ⟪normalize x, normalize y⟫ = ⟪x, y⟫ / (‖x‖ * ‖y‖) := by
  rw [NormedSpace.normalize, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- Every interior dihedral angle is differentiable at a nondegenerate configuration.
The strict angle bounds exclude both singular values of the arccosine derivative. -/
theorem differentiableAt_dihedral (hv : DifferentiableAt ℝ v t)
    (ha : AffineIndependent ℝ (v t)) (i j : Face) (hij : i ≠ j) :
    DifferentiableAt ℝ (fun s => dihedral (v s) i j) t := by
  let g (s : ℝ) := ⟪normalize (normal (v s) i), normalize (normal (v s) j)⟫
  have hg : DifferentiableAt ℝ g t :=
    (differentiableAt_unitNormal hv ha i).inner ℝ (differentiableAt_unitNormal hv ha j)
  have he (s : ℝ) : dihedral (v s) i j = Real.pi - Real.arccos (g s) := by
    dsimp only [g]
    rw [unit_inner]
    rfl
  obtain ⟨h₀, hπ⟩ := dihedral_mem_Ioo (v t) ha i j hij
  have hd : DifferentiableAt ℝ Real.arccos (g t) := by
    rw [Real.differentiableAt_arccos]
    constructor
    · intro h
      rw [he, h, Real.arccos_neg_one, sub_self] at h₀
      exact (lt_irrefl _) h₀
    · intro h
      rw [he, h, Real.arccos_one, sub_zero] at hπ
      exact (lt_irrefl _) hπ
  simp_rw [he]
  exact (hd.comp t hg).const_sub Real.pi

/-- Pairing a face with itself gives the constant supplementary angle π locally. -/
private theorem hasDerivAt_dihedral_self (hv : DifferentiableAt ℝ v t)
    (ha : AffineIndependent ℝ (v t)) (i : Face) :
    HasDerivAt (fun s => dihedral (v s) i i) 0 t := by
  apply (hasDerivAt_const t Real.pi).congr_of_eventuallyEq
  filter_upwards [(differentiableAt_normal hv i).continuousAt.eventually_ne
    (normal_ne_zero (v t) ha i)] with s hs
  rw [dihedral, angle_self hs, sub_zero]

/-- Restoring both normal lengths distributes the derivative of the scalar product
into one term for each face, paired with the other face's area vector. -/
private theorem weighted_inner (x y u w : Point) :
    ‖x‖ * ⟪u, y⟫ + ‖y‖ * ⟪w, x⟫ =
      ‖x‖ * ‖y‖ * (⟪normalize x, w⟫ + ⟪u, normalize y⟫) := by
  calc
    _ = ‖x‖ * ⟪u, ‖y‖ • normalize y⟫ + ‖y‖ * ⟪w, ‖x‖ • normalize x⟫ := by
      rw [norm_smul_normalize, norm_smul_normalize]
    _ = _ := by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm w (normalize x)]
      ring

/-- Differentiating the negative cosine of the interior angle gives the two
face contributions, including a zero contribution on the diagonal. -/
private theorem normal_variation {i j : Face} {u w : Point} {ω : ℝ}
    (hi : HasDerivAt (fun s => normalize (normal (v s) i)) u t)
    (hj : HasDerivAt (fun s => normalize (normal (v s) j)) w t)
    (hθ : HasDerivAt (fun s => dihedral (v s) i j) ω t) :
    ‖normal (v t) i‖ * ⟪u, normal (v t) j⟫ + ‖normal (v t) j‖ * ⟪w, normal (v t) i⟫ =
      ‖normal (v t) i‖ * ‖normal (v t) j‖ * (Real.sin (dihedral (v t) i j) * ω) := by
  have he (s : ℝ) : ⟪normalize (normal (v s) i), normalize (normal (v s) j)⟫ =
      -Real.cos (dihedral (v s) i j) := by
    rw [dihedral, Real.cos_pi_sub, neg_neg, cos_angle, unit_inner]
  have hd := hi.inner ℝ hj
  simp_rw [he] at hd
  have h := hd.unique hθ.cos.neg
  rw [neg_mul, neg_neg] at h
  rw [weighted_inner, h]

/-- The sine weight of the two area vectors is six times the tetrahedron's
volume times the length of the common edge. -/
private theorem weighted_sine (p : Face → Point) (i j : Face) (hij : i ≠ j) (ω : ℝ) :
    ‖normal p i‖ * ‖normal p j‖ * (Real.sin (dihedral p i j) * ω) =
      6 * volume p * (edgeLength p i j * ω) := by
  calc
    _ = 4 * (faceArea p i * faceArea p j * Real.sin (dihedral p i j)) * ω := by
      rw [faceArea, faceArea]
      ring
    _ = _ := by
      rw [faceArea_mul_sin p i j hij]
      ring

/-- Summing both face contributions over the six edges counts all off-diagonal
entries of a matrix once. Vanishing rows and diagonal therefore give zero. -/
private theorem sum_edges_of_rows {f g : Face → Face → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hr : ∀ i, ∑ j, f i j = 0) (hd : ∀ i, f i i + f i i = 0)
    (he : ∀ i j, i ≠ j → f i j + f j i = c * g i j) :
    (edges g).sum = 0 := by
  have hdiag (i : Face) : f i i = 0 := by linarith only [hd i]
  have hsum : ∑ i, ∑ j, f i j = 0 := Finset.sum_eq_zero (fun i _ => hr i)
  apply mul_left_cancel₀ hc
  rw [mul_zero, ← hsum]
  simp +decide only [edges, Multiset.sum_cons, Multiset.sum_zero, mul_add, mul_zero,
    ← he, Fin.sum_univ_four, hdiag]
  ring

/-- Schläfli's identity for prescribed vertex velocities and dihedral rates.
Only the tetrahedron at the differentiation point has to be nondegenerate. -/
theorem schlaefli_of_hasDerivAt {v' : Face → Point} {ω : Face → Face → ℝ}
    (hv : HasDerivAt v v' t) (ha : AffineIndependent ℝ (v t))
    (hθ : ∀ i j, i ≠ j → HasDerivAt (fun s => dihedral (v s) i j) (ω i j) t) :
    (edges fun i j => edgeLength (v t) i j * ω i j).sum = 0 := by
  let d (i : Face) := deriv (fun s => normalize (normal (v s) i)) t
  have hu (i : Face) : HasDerivAt (fun s => normalize (normal (v s) i)) (d i) t :=
    (differentiableAt_unitNormal hv.differentiableAt ha i).hasDerivAt
  refine sum_edges_of_rows
    (f := fun i j => ‖normal (v t) i‖ * ⟪d i, normal (v t) j⟫)
    (c := 6 * volume (v t)) (mul_ne_zero (by norm_num) (volume_pos (v t) ha).ne') ?_ ?_ ?_
  · intro i
    rw [← Finset.mul_sum, ← inner_sum, normal_sum, inner_zero_right, mul_zero]
  · intro i
    rw [normal_variation (hu i) (hu i) (hasDerivAt_dihedral_self hv.differentiableAt ha i),
      mul_zero, mul_zero]
  · intro i j hij
    exact (normal_variation (hu i) (hu j) (hθ i j hij)).trans
      (weighted_sine (v t) i j hij (ω i j))

/-- Along a differentiable motion, the sum of the six interior dihedral derivatives
weighted by the corresponding instantaneous edge lengths is zero. -/
theorem schlaefli_sum (hv : DifferentiableAt ℝ v t) (ha : AffineIndependent ℝ (v t)) :
    (edges fun i j => edgeLength (v t) i j *
      deriv (fun s => dihedral (v s) i j) t).sum = 0 :=
  schlaefli_of_hasDerivAt hv.hasDerivAt ha
    (fun i j hij => (differentiableAt_dihedral hv ha i j hij).hasDerivAt)

/-- Euclidean Schläfli formula for a C¹ curve of vertices. The lengths are held
at time `t` while each of the six interior angles varies with `s`. -/
theorem schlaefli (hv : ContDiffAt ℝ 1 v t) (ha : AffineIndependent ℝ (v t)) :
    HasDerivAt (fun s => (edges fun i j =>
      edgeLength (v t) i j * dihedral (v s) i j).sum) 0 t := by
  have h (i j : Face) (hij : i ≠ j) :=
    (differentiableAt_dihedral hv.differentiableAt_one ha i j hij).hasDerivAt.const_mul
      (edgeLength (v t) i j)
  have hs := schlaefli_sum hv.differentiableAt_one ha
  rw [← hs]
  simp only [edges, Multiset.sum_cons, Multiset.sum_zero, add_zero]
  exact (h 0 1 (by decide)).add <| (h 0 2 (by decide)).add <| (h 0 3 (by decide)).add <|
    (h 1 2 (by decide)).add <| (h 1 3 (by decide)).add (h 2 3 (by decide))

end HearingTetrahedra.TetraGram
