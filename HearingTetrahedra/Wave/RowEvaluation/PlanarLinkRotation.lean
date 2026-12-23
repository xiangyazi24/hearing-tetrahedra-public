import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFrame

/-!
# The rotation of the face of a planar ray

A rotation that carries the incoming direction of a ray in a face to the outgoing one and fixes
the face normal carries the in-face perpendiculars to each other.
-/

noncomputable section

open Set WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A rotation that carries the incoming in-face direction to the outgoing one and fixes the face
normal carries the incoming perpendicular to the outgoing perpendicular. -/
theorem planar_perpendicular_image (e M : Point ≃ᵃⁱ[ℝ] Point) {Q a : ℝ}
    (ha : a ^ 2 + Q ^ 2 = 1) {w : ℝ → ℝ → ℝ → Point}
    (hw : ∀ ρ α z, e.linearIsometryEquiv (w ρ α z) = azimuthParts 0 ρ α z)
    (h0 : M.linearIsometryEquiv (w (-Q) 0 a) = w Q 0 a)
    (hn : M.linearIsometryEquiv (w 0 (-1) 0) = w 0 (-1) 0)
    (hdet : LinearMap.det (M.linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) = 1) :
    M.linearIsometryEquiv (w (-a) 0 (-Q)) = w (-a) 0 Q := by
  obtain ⟨u, hu⟩ : ∃ z, z = e.linearIsometryEquiv (M.linearIsometryEquiv (w (-a) 0 (-Q))) :=
    ⟨_, rfl⟩
  have hap (ρ α z : ℝ) : azimuthParts 0 ρ α z = !₂[ρ, α, z] := by
    ext i
    fin_cases i <;> simp [azimuthParts]
  have hin (ρ α z ρ' α' z' : ℝ) : ⟪w ρ α z, w ρ' α' z'⟫ = ρ * ρ' + α * α' + z * z' := by
    rw [← e.linearIsometryEquiv.inner_map_map, hw, hw, inner_azimuthParts]
  have huin (ρ α z : ℝ) (y : Point) (hy : M.linearIsometryEquiv (w ρ α z) = y) :
      ⟪u, e.linearIsometryEquiv y⟫ = -a * ρ + -Q * z := by
    rw [hu, ← hy, e.linearIsometryEquiv.inner_map_map, M.linearIsometryEquiv.inner_map_map, hin]
    ring
  have e1 : u 0 * Q + u 2 * a = 0 := by
    have h := huin (-Q) 0 a _ h0
    rw [hw, hap] at h
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val] at h
    linear_combination h
  have e2 : u 1 = 0 := by
    have h := huin 0 (-1) 0 _ hn
    rw [hw, hap] at h
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val] at h
    linear_combination -h
  -- the orientation
  let E := e.linearIsometryEquiv.toLinearEquiv
  let N : Point →ₗ[ℝ] Point := (E : Point →ₗ[ℝ] Point) ∘ₗ
    (M.linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) ∘ₗ (E.symm : Point →ₗ[ℝ] Point)
  have hN : LinearMap.det N = 1 := by
    rw [LinearMap.det_conj]
    exact hdet
  have hNw (ρ α z : ℝ) : N (!₂[ρ, α, z]) =
      e.linearIsometryEquiv (M.linearIsometryEquiv (w ρ α z)) := by
    have h : E.symm (!₂[ρ, α, z]) = w ρ α z := by
      rw [E.symm_apply_eq, ← hap]
      exact (hw ρ α z).symm
    change E (M.linearIsometryEquiv (E.symm _)) = _
    rw [h]
    rfl
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hB := B.det_comp N ![!₂[-Q, 0, a], !₂[0, -1, 0], !₂[-a, 0, -Q]]
  have himg : N ∘ ![!₂[-Q, 0, a], !₂[0, -1, 0], !₂[-a, 0, -Q]] =
      ![!₂[Q, 0, a], !₂[0, -1, 0], u] := by
    funext i
    fin_cases i
    · change N (!₂[-Q, 0, a]) = !₂[Q, 0, a]
      rw [hNw, h0, hw, hap]
    · change N (!₂[0, -1, 0]) = !₂[0, -1, 0]
      rw [hNw, hn, hw, hap]
    · change N (!₂[-a, 0, -Q]) = u
      rw [hNw, hu]
  have hdet3 (x y z : Point) : B.det ![x, y, z] =
      x 0 * y 1 * z 2 - x 0 * z 1 * y 2 - y 0 * x 1 * z 2 + y 0 * z 1 * x 2 +
        z 0 * x 1 * y 2 - z 0 * y 1 * x 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [B, Module.Basis.toMatrix_apply]
  rw [himg, hN, one_mul, hdet3, hdet3] at hB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB
  have e3 : a * u 0 - Q * u 2 = -1 := by linear_combination hB - ha
  have f0 : u 0 = -a := by
    linear_combination (-u 0) * ha + Q * e1 + a * e3
  have f2 : u 2 = Q := by
    linear_combination (-u 2) * ha + a * e1 - Q * e3
  apply e.linearIsometryEquiv.injective
  rw [← hu, hw, hap]
  ext i
  fin_cases i
  · exact f0
  · exact e2
  · exact f2

end HearingTetrahedra.Wave.RowEvaluation
