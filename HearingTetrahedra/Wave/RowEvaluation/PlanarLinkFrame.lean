import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkGeometry
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkChart
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkRotation

/-!
# The frame of the section for a ray that runs in a face

The closed triangle of a planar row lies in a face, and the two mirror faces are orthogonal to
it. The frame of the section is the two-mirror frame with vanishing third constant: the face
normal is fixed by the motion of the closed path, and the motion, a product of two reflections,
rotates the face.
-/

noncomputable section

open Set WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The frame of the section for a ray in a face.** -/
theorem planarFrame_of_coords (e M : Point ≃ᵃⁱ[ℝ] Point) {Q a X Y : ℝ} {p₀ : Point}
    (hQ0 : 0 < Q) (ha : a ^ 2 + Q ^ 2 = 1) {w : ℝ → ℝ → ℝ → Point}
    (hw : ∀ ρ α z, e.linearIsometryEquiv (w ρ α z) = azimuthParts 0 ρ α z)
    (hbase : e p₀ = azimuthParts 0 (X * Q) 0 (-(X * a)))
    (himage : e (M p₀) = azimuthParts 0 (Y * Q) 0 (Y * a))
    (h0 : M.linearIsometryEquiv (w (-Q) 0 a) = w Q 0 a)
    (hn : M.linearIsometryEquiv (w 0 (-1) 0) = w 0 (-1) 0)
    (hdet : LinearMap.det (M.linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) = 1) :
    MirrorConstants a Q 0 Q ∧ ∃ o : OrthonormalBasis (Fin 3) ℝ Point,
      MirrorFrame e 0 0 a Q 0 Q X Y o p₀ M ∧ o 0 = w (-Q) 0 a := by
  have hc : MirrorConstants a Q 0 Q :=
    { b_pos := hQ0
      d_pos := hQ0
      split := by ring
      unit := ha }
  refine ⟨hc, ?_⟩
  have h1 := planar_perpendicular_image e M ha hw h0 hn hdet
  have h := mirrorFrame_of_coords e M (δ := 0) (θ := 0) (Q := Q) (σ := 1) (a := a) (b := Q)
    (c := 0) (d := Q) (X := X) (Y := Y) (p₀ := p₀) hc hQ0 one_pos (mul_one Q).symm
    (by linear_combination ha) (by norm_num) (by rw [Real.cos_zero, div_self hQ0.ne'])
    (by rw [Real.sin_zero]; simp) (w := w) hw
    (by simpa using hbase) (by simpa using himage)
    (by simpa using h0) (by simpa using h1) (by simpa using hn)
  simpa using h

/-- The motion of the closed path through two mirror faces is a rotation. -/
theorem det_mirrorMotion {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) (k l : Face) :
    LinearMap.det ((mirrorMotion v k l).linearIsometryEquiv.toLinearEquiv :
      Point →ₗ[ℝ] Point) = 1 := by
  have h (m : Face) : LinearMap.det ((faceTurn v m).toLinearEquiv : Point →ₗ[ℝ] Point) = -1 := by
    have h1 := Submodule.det_reflection (ℝ ∙ grad v m)ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (FirstActive.grad_ne_zero hv m)] at h1
    simpa [faceTurn] using h1
  have e : ((mirrorMotion v k l).linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) =
      ((faceTurn v k).toLinearEquiv : Point →ₗ[ℝ] Point) ∘ₗ
        ((faceTurn v l).toLinearEquiv : Point →ₗ[ℝ] Point) := rfl
  rw [e, LinearMap.det_comp, h, h]
  norm_num

/-- A vector along the normal of a face orthogonal to both mirrors is fixed by the motion. -/
theorem mirrorMotion_normal {v : Fin 4 → Point} {k l : Face} {n : Point}
    (hk : ⟪grad v k, n⟫ = 0) (hl : ⟪grad v l, n⟫ = 0) :
    (mirrorMotion v k l).linearIsometryEquiv n = n := by
  have h (m : Face) (hm : ⟪grad v m, n⟫ = 0) : faceTurn v m n = n := by
    rw [faceTurn_apply, hm, mul_zero, zero_div, zero_smul, sub_zero]
  change faceTurn v k (faceTurn v l n) = n
  rw [h l hl, h k hk]

end HearingTetrahedra.Wave.RowEvaluation
