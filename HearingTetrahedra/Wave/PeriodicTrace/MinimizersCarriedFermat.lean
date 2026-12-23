import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedGeometry
import HearingTetrahedra.Wave.OrbitCover.Perpendicular
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The reflection law at the corners of a least contact triangle

A corner of a least-perimeter feasible triangle may be moved along every direction tangent to
the faces through it without losing feasibility. The vanishing of the first variation is the
reflection law: the two legs have the same tangential direction. This covers corners inside
faces, on edges and at vertices.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- The unit direction from `p` to `q`, zero when the two points coincide. -/
def legDir (p q : Point) : Point := ‖q - p‖⁻¹ • (q - p)

/-- The direction of a leg with distinct ends is a unit vector. -/
theorem norm_legDir {p q : Point} (h : p ≠ q) : ‖legDir p q‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr h.symm)

/-- Running the length of a leg in its direction reaches its other end. -/
theorem dist_smul_legDir (p q : Point) : dist p q • legDir p q = q - p := by
  by_cases h : p = q
  · simp [h, legDir]
  · rw [dist_eq_norm', legDir, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))), one_smul]

/-- A small move along a tangent direction stays in the tetrahedron and keeps
every face incidence. -/
theorem eventually_inside_faces {v : Face → Point} {X w : Point} (hX : Inside v X)
    (hw : w ∈ tangent v X) :
    ∀ᶠ ε : ℝ in 𝓝 0, Inside v (X + ε • w) ∧ faces v X ⊆ faces v (X + ε • w) := by
  have step : ∀ (i : Face) (ε : ℝ), bary v i (X + ε • w) = bary v i X + ε * ⟪grad v i, w⟫ := by
    intro i ε
    have h := bary_sub v i (X + ε • w) X
    rw [add_sub_cancel_left, real_inner_smul_right] at h
    linarith
  have zero : ∀ i ∈ faces v X, ∀ ε : ℝ, bary v i (X + ε • w) = 0 := by
    intro i hi ε
    rw [step, mem_faces.mp hi, hw i hi, mul_zero, add_zero]
  have each : ∀ i : Face, ∀ᶠ ε : ℝ in 𝓝 0, 0 ≤ bary v i (X + ε • w) := by
    intro i
    by_cases hi : i ∈ faces v X
    · exact Eventually.of_forall fun ε => (zero i hi ε).ge
    · have hpos : 0 < bary v i X := lt_of_le_of_ne (hX i) fun h => hi (mem_faces.mpr h.symm)
      have hc : Tendsto (fun ε : ℝ => bary v i X + ε * ⟪grad v i, w⟫) (𝓝 0) (𝓝 (bary v i X)) := by
        have : Continuous fun ε : ℝ => bary v i X + ε * ⟪grad v i, w⟫ := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hc.eventually_const_lt hpos] with ε hε
      rw [step]
      exact hε.le
  filter_upwards [eventually_all.mpr each] with ε hε
  exact ⟨hε, fun i hi => mem_faces.mpr (zero i hi ε)⟩

/-- First variation of the distance to a fixed point. -/
theorem hasDerivAt_dist_line {p X : Point} (h : p ≠ X) (w : Point) :
    HasDerivAt (fun ε : ℝ => dist p (X + ε • w)) ⟪w, legDir p X⟫ 0 := by
  have hline : HasDerivAt (fun ε : ℝ => X + ε • w - p) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add X).sub_const p
  have hne : ‖X + (0 : ℝ) • w - p‖ ^ 2 ≠ 0 := by
    rw [zero_smul, add_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))
  have hs := hline.norm_sq.sqrt hne
  have hf : (fun ε : ℝ => dist p (X + ε • w)) = fun ε : ℝ => √(‖X + ε • w - p‖ ^ 2) := by
    funext ε
    rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm']
  rw [hf]
  refine hs.congr_deriv ?_
  rw [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), legDir, real_inner_smul_right,
    real_inner_comm w]
  ring

/-- A corner `X` of a shortest way from `p` to `q` among tangential moves obeys
the reflection law. -/
theorem reflection_of_eventually_le {p q X w : Point} (hp : p ≠ X) (hq : X ≠ q)
    (h : ∀ᶠ ε : ℝ in 𝓝 0, dist p X + dist X q ≤ dist p (X + ε • w) + dist (X + ε • w) q) :
    ⟪w, legDir p X⟫ = ⟪w, legDir X q⟫ := by
  have hd := (hasDerivAt_dist_line hp w).add (hasDerivAt_dist_line hq.symm w)
  have hmin : IsLocalMin (fun ε : ℝ => dist p (X + ε • w) + dist q (X + ε • w)) 0 := by
    filter_upwards [h] with ε hε
    simpa only [zero_smul, add_zero, dist_comm q] using hε
  have h0 := hmin.hasDerivAt_eq_zero hd
  have hneg : legDir q X = -legDir X q := by
    rw [legDir, legDir, norm_sub_rev, ← neg_sub q X, smul_neg]
  rw [hneg, inner_neg_right] at h0
  linarith

end HearingTetrahedra.Wave.PeriodicTrace
