import HearingTetrahedra.Wave.OrbitCover.OpticalBandFill
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover

/-!
# Straight families around an unfolded ray

The rays displaced along a vector fixed by the linear holonomy of an unfolded ray are parallel
translates of it during a time window in the interior, and every periodic ray near such a ray
is, after a time shift, one of the translates.
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {y : Path} {L : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- Every unfolded path has a time window in which the paths with the same data and a nearby
start run straight in the interior. -/
theorem exists_straight_window (hv : AffineIndependent ℝ v) (h : Unfolding v y L n τ d M c) :
    ∃ r > 0, ∃ δ > 0, ∀ z : ℝ → Point, Unfolding v z L n τ d M c → dist (z 0) (y 0) < r →
      ∀ t ∈ Icc (-δ) δ, z t = z 0 + t • d 0 ∧ z t ∈ tetrahedronInterior v := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr h.count
  have hopen : IsOpen {x : Point | ∀ k, 0 < bary v k x} := by
    have h1 : {x : Point | ∀ k, 0 < bary v k x} = ⋂ k, {x | 0 < bary v k x} := by
      ext x
      simp
    rw [h1]
    refine isOpen_iInter_of_finite fun k => isOpen_lt continuous_const ?_
    unfold bary
    fun_prop
  have h0 : y 0 ∈ {x : Point | ∀ k, 0 < bary v k x} := fun k => by
    have := h.inside 0 k
    rwa [h.zero] at this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen _ h0
  have hτ1 : 0 < τ 1 := by
    have := h.mono 0
    rwa [h.zero] at this
  have hτm : τ m < L := by
    have h1 := h.time_period 0
    rw [zero_add, h.zero, zero_add, hm] at h1
    rw [← h1]
    exact h.mono m
  refine ⟨r / 2, half_pos hr, min (min (τ 1) (L - τ m)) (r / 2),
    lt_min (lt_min hτ1 (sub_pos.mpr hτm)) (half_pos hr), fun z hz hz0 t ht => ?_⟩
  have htabs : |t| ≤ min (min (τ 1) (L - τ m)) (r / 2) := abs_le.mpr ht
  have inside : ∀ k, 0 < bary v k (z 0 + t • d 0) := by
    refine hball ?_
    rw [Metric.mem_ball]
    have h1 : dist (z 0 + t • d 0) (z 0) = |t| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h.norm, mul_one, Real.norm_eq_abs]
    have h2 := dist_triangle (z 0 + t • d 0) (z 0) (y 0)
    have h3 := htabs.trans (min_le_right _ _)
    linarith
  have straight : z t = z 0 + t • d 0 := by
    refine unfolding_straight hv hz hm ?_ ?_ inside
    · exact htabs.trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact htabs.trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨straight, (mem_tetrahedronInterior_iff_bary hv _).mpr ?_⟩
  rw [straight]
  exact inside

end HearingTetrahedra.Wave.OrbitCover
