import HearingTetrahedra.Wave.PoleEnd.EndCoordinates
import HearingTetrahedra.Wave.RowEvaluation.PathInduction
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The opposite incoming directions of a two-mirror orbit

The phase of the closed path is affine in the later position. Its gradient is a unit vector
whose components in the frame of the orbit are the developed cosines of the incoming side, with
the opposite sign. The reflections of the frame across the band and in the normal of the band
act on the closed directions.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleEnd

/-- The gradient of the phase in the later position. -/
def closingDir (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (v : Dir) : Point :=
  e.linearIsometryEquiv.symm (rayIn s φ v)

/-- The part of the phase without a position. -/
def closingShift (G e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (ψ φ : ℝ) (v : Dir) : ℝ :=
  twoShift e s ψ φ (0, v) + ⟪edgeDir e s ψ v, G 0⟫

/-- The inner product with the gradient. -/
theorem inner_closingDir (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (v : Dir) (x : Point) :
    ⟪closingDir e s φ v, x⟫ = ⟪rayIn s φ v, e.linearIsometryEquiv x⟫ := by
  rw [closingDir, ← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- The second part of the phase is affine in the position. -/
theorem pullShift_two (G e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (ψ φ : ℝ) (z : Point) (v : Dir) :
    pullShift G (edgeDir e s ψ) (twoShift e s ψ φ) (z, v) =
      ⟪closingDir e s φ v, z⟫ + closingShift G e s ψ φ v := by
  have h1 : e z = e.linearIsometryEquiv z + e 0 := by simpa using e.map_vadd 0 z
  rw [inner_closingDir, pullShift, closingShift, twoShift, twoShift]
  simp only [h1, inner_add_right]
  ring

/-- The part of the phase without a position is smooth. -/
theorem contDiff_closingShift (G e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (ψ φ : ℝ) : ContDiff ℝ ∞ (closingShift G e s ψ φ) := by
  obtain ⟨h1, h2⟩ := contDiff_two e hs ψ φ
  exact (h2.comp (contDiff_const.prodMk contDiff_id)).add (h1.inner ℝ contDiff_const)

/-- The gradient is smooth. -/
theorem contDiff_closingDir (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (φ : ℝ) :
    ContDiff ℝ ∞ (closingDir e s φ) := by
  have hr : ContDiff ℝ ∞ fun d : Dir => s (d 0 ^ 2 + d 2 ^ 2) := hs.comp (by fun_prop)
  have h1 : ContDiff ℝ ∞ (rayIn s φ) := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact (hr.mul contDiff_const).sub (by fun_prop)
    · exact (hr.mul contDiff_const).add (by fun_prop)
    · change ContDiff ℝ ∞ fun d : Dir => -d 0
      fun_prop
  exact e.linearIsometryEquiv.symm.contDiff.comp h1

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ a b c d X Y T : ℝ}
  {o o' : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point}

/-- The components of the gradient in the frame of the orbit. -/
theorem closingDir_frame (h : MirrorFrame e ψ φ a b c d X Y o p₀ G) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) {v : Dir} (hv : v 0 ^ 2 + v 2 ^ 2 < T) :
    ⟪closingDir e s φ v, o 0⟫ = -mirrorQ a d 2 v ∧
      ⟪closingDir e s φ v, o 1⟫ = -mirrorH a (-b) c d 2 v ∧
      ⟪closingDir e s φ v, o 2⟫ = -mirrorU a (-b) c d 2 v := by
  have h2 : s (v 0 ^ 2 + v 2 ^ 2) = mirrorRad 2 v := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (by positivity)]), mirrorRad, radialCosine, sub_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_closingDir, inner_rayIn, h.first.1, h.first.2.1, h.first.2.2, h2, mirrorQ]
    ring
  · rw [inner_closingDir, inner_rayIn, h.second.1, h.second.2.1, h.second.2.2, h2, mirrorH,
      mirrorComponent]
    ring
  · rw [inner_closingDir, inner_rayIn, h.third.1, h.third.2.1, h.third.2.2, h2, mirrorU,
      mirrorComponent]
    ring

/-- The gradient in the frame of the orbit. -/
theorem closingDir_eq (h : MirrorFrame e ψ φ a b c d X Y o p₀ G) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) {v : Dir} (hv : v 0 ^ 2 + v 2 ^ 2 < T) :
    closingDir e s φ v = -(mirrorQ a d 2 v • o 0 + mirrorH a (-b) c d 2 v • o 1 +
      mirrorU a (-b) c d 2 v • o 2) := by
  obtain ⟨h1, h2, h3⟩ := closingDir_frame h hs hv
  rw [← o.sum_repr (closingDir e s φ v), Fin.sum_univ_three]
  simp only [o.repr_apply_apply, real_inner_comm (closingDir e s φ v), h1, h2, h3]
  module

/-- The gradient is a unit vector. -/
theorem norm_closingDir {s : ℝ → ℝ} (hs : SmoothCosineBelow s T) (hT1 : T < 1) {v : Dir}
    (hv : v 0 ^ 2 + v 2 ^ 2 < T) : ‖closingDir e s φ v‖ = 1 := by
  have h0 : 0 ≤ v 0 ^ 2 + v 2 ^ 2 := by positivity
  have h1 : s (v 0 ^ 2 + v 2 ^ 2) ^ 2 = 1 - (v 0 ^ 2 + v 2 ^ 2) := by
    rw [hs.2 _ (by rwa [abs_of_nonneg h0]), Real.sq_sqrt (by linarith)]
  rw [closingDir, LinearIsometryEquiv.norm_map]
  have h2 : ‖rayIn s φ v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [rayIn, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (s (v 0 ^ 2 + v 2 ^ 2) ^ 2 + v 2 ^ 2) * Real.sin_sq_add_cos_sq φ + h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- A point in the frame with the last two vectors exchanged. -/
theorem framePoint_exchange (h0 : o' 0 = o 0) (h1 : o' 1 = o 2) (h2 : o' 2 = o 1) (p₀ : Point)
    (y : Plane) (t : ℝ) : framePoint o' p₀ (y, t) = framePoint o p₀ (!₂[y 1, y 0], t) := by
  simp only [framePoint, h0, h1, h2]
  change p₀ + (t • o 0 + (y 0 • o 2 + y 1 • o 1)) = p₀ + (t • o 0 + (y 1 • o 1 + y 0 • o 2))
  rw [add_comm (y 0 • o 2)]

/-- The phase of the closed path at equal positions. -/
theorem closing_phase (h : MirrorFrame e ψ φ a b c d X Y o p₀ G) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) (h0 : o' 0 = o 0) (h1 : o' 1 = o 2) (h2 : o' 2 = o 1) (y : Plane)
    (t : ℝ) {v : Dir} (hv1 : v 0 ^ 2 + v 1 ^ 2 < T) (hv2 : v 0 ^ 2 + v 2 ^ 2 < T) :
    ⟪pullDir G (edgeDir e s ψ) v + closingDir e s φ v, framePoint o' p₀ (y, t)⟫ +
        closingShift G e s ψ φ v =
      y 0 * endCross a b c d v 0 + y 1 * endCross a b c d v 1 +
        t * (mirrorQ a d 1 v - mirrorQ a d 2 v) + (Y * mirrorQ a d 1 v + X * mirrorQ a d 2 v) := by
  have h3 := h.phase hs !₂[y 1, y 0] t hv1 hv2
  rw [← framePoint_exchange h0 h1 h2, dirPhase, pullShift_two] at h3
  rw [inner_add_left, add_assoc, h3]
  change y 1 * mirrorMatch a b c d v 0 + y 0 * mirrorMatch a b c d v 1 + _ + _ =
    y 0 * mirrorMatch a b c d v 1 + y 1 * mirrorMatch a b c d v 0 + _ + _
  ring

/-- The reflection of the space which reverses one vector of the frame. -/
def frameFlip (o : OrthonormalBasis (Fin 3) ℝ Point) (i : Fin 3) : Point ≃ₗᵢ[ℝ] Point :=
  (ℝ ∙ o i)ᗮ.reflection

/-- The reflection reverses its vector. -/
theorem frameFlip_self (o : OrthonormalBasis (Fin 3) ℝ Point) (i : Fin 3) :
    frameFlip o i (o i) = -o i :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg (o i)

/-- The other vectors of the frame do not move. -/
theorem frameFlip_other (o : OrthonormalBasis (Fin 3) ℝ Point) {i j : Fin 3} (h : j ≠ i) :
    frameFlip o i (o j) = o j :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (o.inner_eq_zero h.symm))

/-- The reflection is an involution. -/
theorem frameFlip_twice (o : OrthonormalBasis (Fin 3) ℝ Point) (i : Fin 3) (x : Point) :
    frameFlip o i (frameFlip o i x) = x := Submodule.reflection_reflection _ x

end HearingTetrahedra.Wave.PoleEnd
