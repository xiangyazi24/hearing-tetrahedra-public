import HearingTetrahedra.FirstActive.NonzeroPairGeometry
import HearingTetrahedra.FirstActive.NonzeroPairNumbers

/-!
# Reflection half-lengths on the cross edges for the type `pair false`

A single Gram-determinant calculation identifies each sine-times-width reflection bound with the
square root of its reciprocal squared half-length.  The four cross edges are then instances of
this identity.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace NonzeroPairChart

variable {w : Face → Point} (C : NonzeroPairChart w)

/-- The active resultant is the negative of the complementary mirror resultant. -/
theorem active_resultant_eq {a b c d : Face} (hf : Four a b c d) :
    grad w a + grad w b = -(grad w c + grad w d) := by
  have hs := grad_sum w
  rw [sum_four_eq hf] at hs
  calc
    grad w a + grad w b =
        (grad w a + grad w b + grad w c + grad w d) - (grad w c + grad w d) := by abel
    _ = -(grad w c + grad w d) := by rw [hs]; abel

/-- The reflection half-length is determined by the mirror Gram entries. -/
theorem reflectionHalf_eq {a b c d : Face} (hf : Four a b c d)
    {A B T K : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hnA : ‖grad w c‖ ^ 2 = A) (hnB : ‖grad w d‖ ^ 2 = B)
    (hnT : ‖grad w c + grad w d‖ ^ 2 = T)
    (hdot : ⟪grad w c, grad w d⟫ = K)
    (hkey : A * B - K ^ 2 = A * B * T + C.D) :
    Real.sin (dihedral w c d) * pairWidth w a b = Real.sqrt (C.rhoSq (A * B * T)) := by
  have hnA' : ‖grad w c‖ = Real.sqrt A := by
    rw [← hnA, Real.sqrt_sq (norm_nonneg _)]
  have hnB' : ‖grad w d‖ = Real.sqrt B := by
    rw [← hnB, Real.sqrt_sq (norm_nonneg _)]
  have hnT' : ‖grad w c + grad w d‖ = Real.sqrt T := by
    rw [← hnT, Real.sqrt_sq (norm_nonneg _)]
  have hp : pairWidth w a b = (Real.sqrt T)⁻¹ := by
    rw [pairWidth, active_resultant_eq hf, norm_neg, hnT']
  have htrig := Real.sin_sq_add_cos_sq (dihedral w c d)
  rw [cos_dihedral_grad C.independent, hdot, hnA', hnB'] at htrig
  have hden : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  rw [div_pow, hden, neg_sq] at htrig
  have hAB : A * B ≠ 0 := (mul_pos hA hB).ne'
  field_simp [hAB] at htrig
  have hsquare : (Real.sin (dihedral w c d) * pairWidth w a b) ^ 2 =
      C.rhoSq (A * B * T) := by
    rw [hp, mul_pow, inv_pow, Real.sq_sqrt hT.le]
    dsimp only [rhoSq]
    field_simp [hAB, hT.ne']
    nlinarith only [htrig, hkey]
  have hnonneg : 0 ≤ Real.sin (dihedral w c d) * pairWidth w a b :=
    mul_nonneg (sin_dihedral_pos w C.independent c d hf.cd).le
      (pairWidth_pos w C.independent a b hf.ab).le
  rw [← hsquare, Real.sqrt_sq hnonneg]

/-- The active-`bc`, mirror-`ad` label scheme. -/
theorem four_bc : Four (C.σ 1) (C.σ 2) (C.σ 0) (C.σ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply C.σ.injective.ne <;> decide

/-- The active-`ad`, mirror-`bc` label scheme. -/
theorem four_ad : Four (C.σ 0) (C.σ 3) (C.σ 1) (C.σ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply C.σ.injective.ne <;> decide

/-- The reflection half-length with mirrors `a,c` is `rhoSq(xyU)`. -/
theorem reflectionHalf_ac :
    Real.sin (dihedral w (C.σ 0) (C.σ 2)) * pairWidth w (C.σ 1) (C.σ 3) =
      Real.sqrt (C.rhoSq (C.x * C.y * C.U)) := by
  apply C.reflectionHalf_eq C.four_bd C.hx0 C.hy0 C.U_pos
    C.norm_a C.norm_c C.resultant_ac C.dot_ac
  dsimp only [D, U, u, v]
  ring

/-- The reflection half-length with mirrors `b,d` is `rhoSq(uvU)`. -/
theorem reflectionHalf_bd :
    Real.sin (dihedral w (C.σ 1) (C.σ 3)) * pairWidth w (C.σ 0) (C.σ 2) =
      Real.sqrt (C.rhoSq (C.u * C.v * C.U)) := by
  apply C.reflectionHalf_eq C.four_ac C.uv_bounds.1 C.uv_bounds.2.2.1 C.U_pos
    C.norm_b C.norm_d C.resultant_bd C.dot_bd
  dsimp only [D, U, u, v]
  ring

/-- The reflection half-length with mirrors `a,d` is `rhoSq(xv(1-U))`. -/
theorem reflectionHalf_ad :
    Real.sin (dihedral w (C.σ 0) (C.σ 3)) * pairWidth w (C.σ 1) (C.σ 2) =
      Real.sqrt (C.rhoSq (C.x * C.v * (1 - C.U))) := by
  apply C.reflectionHalf_eq C.four_bc C.hx0 C.uv_bounds.2.2.1
    C.one_sub_U_pos C.norm_a C.norm_d C.resultant_ad C.dot_ad
  dsimp only [D, U, u, v]
  ring

/-- The reflection half-length with mirrors `b,c` is `rhoSq(uy(1-U))`. -/
theorem reflectionHalf_bc :
    Real.sin (dihedral w (C.σ 1) (C.σ 2)) * pairWidth w (C.σ 0) (C.σ 3) =
      Real.sqrt (C.rhoSq (C.u * C.y * (1 - C.U))) := by
  apply C.reflectionHalf_eq C.four_ad C.uv_bounds.1 C.hy0
    C.one_sub_U_pos C.norm_b C.norm_c C.resultant_bc C.dot_bc
  dsimp only [D, U, u, v]
  ring

/-- The off-hinge constructed triangle has perimeter `2*dOff`. -/
theorem offTriangle_dOff (hact : ActiveEdge w (C.σ 1) (C.σ 3)) :
    ∃ t : Triple, FeasibleTriangle w t ∧ trianglePerimeter t = 2 * C.dOff := by
  obtain ⟨t, ht, hp⟩ := C.offTriangle_exists hact
  refine ⟨t, ht, ?_⟩
  rw [hp]
  have hpw : pairWidth w (C.σ 1) (C.σ 3) = ‖grad w (C.σ 0) + grad w (C.σ 2)‖⁻¹ := by
    rw [pairWidth, active_resultant_eq C.four_bd, norm_neg]
  rw [← hpw, mul_assoc, C.reflectionHalf_ac]
  rfl

end NonzeroPairChart

end HearingTetrahedra.FirstActive
