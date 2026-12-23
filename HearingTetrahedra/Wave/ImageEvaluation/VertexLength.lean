import HearingTetrahedra.Wave.ImageEvaluation.PrimitivePeriod

/-!
# Periodic rays through a vertex

A periodic ray through a vertex must travel to the opposite face and back within one period.
Unit speed therefore bounds its period below by twice the altitude. At a period no greater than
the first active time, the first-active comparison forces the product-vertex alternative, while
the least-altitude upper bound forces equality.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point}

/-- A periodic ray through vertex `j` has period at least twice the altitude at `j`. -/
theorem two_mul_altitude_le_period_of_vertex (hv : AffineIndependent ℝ v) {L : ℝ} (hL : 0 < L)
    {y : Path} (hy : PeriodicRay v L y) {j : Fin 4} (hj : ∃ t : ℝ, y t = v j) :
    2 * altitude v j ≤ L := by
  obtain ⟨t, ht⟩ := hj
  obtain ⟨s₀, hs₀⟩ := exists_mem_faces_of_periodicRay hv hL hy j
  obtain ⟨s, hs, he⟩ := (PeriodicRay.periodic hy).exists_mem_Ico hL s₀ t
  rw [he] at hs₀
  have hdist (a b : ℝ) : dist (y a) (y b) ≤ |a - b| := by
    have h := (lipschitz_of_periodicRay hy).dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h
  have hmin : altitude v j ≤ dist (v j) (y s) :=
    (altitude_isLeast v hv j).2 ⟨y s, mem_faces.mp hs₀, rfl⟩
  have hforward : dist (v j) (y s) ≤ s - t := by
    rw [← ht, dist_comm]
    exact (hdist s t).trans_eq (abs_of_nonneg (by linarith [hs.1]))
  have hreturn : dist (v j) (y s) ≤ t + L - s := by
    rw [← ht, ← PeriodicRay.periodic hy t]
    exact (hdist (t + L) s).trans_eq (abs_of_nonneg (by linarith [hs.2]))
  linarith

/-- Up to the first active time, a periodic ray through a vertex occurs only at a product vertex,
and its period is exactly twice the altitude there. -/
theorem productVertex_and_period_eq_of_le_firstActive (hv : AffineIndependent ℝ v)
    (hs : WaveShape v) {L : ℝ} (hL : 0 < L) (hle : (L : WithTop ℝ) ≤ firstActive v)
    {y : Path} (hy : PeriodicRay v L y) {j : Fin 4} (hj : ∃ t : ℝ, y t = v j) :
    ProductVertex v j ∧ L = 2 * altitude v j := by
  have hlen := two_mul_altitude_le_period_of_vertex hv hL hy hj
  have hmin : minAltitude v ≤ altitude v j := Finset.inf'_le _ (Finset.mem_univ j)
  have hfa : firstActive v ≤ ((2 * altitude v j : ℝ) : WithTop ℝ) :=
    (firstActive_le_two_mul_minAltitude hv hs).trans (WithTop.coe_le_coe.mpr (by linarith))
  have hupper : L ≤ 2 * altitude v j := WithTop.coe_le_coe.mp (hle.trans hfa)
  refine ⟨?_, le_antisymm hupper hlen⟩
  rcases firstActive_lt_altitude hv hs j with hlt | hp
  · exact absurd (hle.trans_lt hlt) (not_lt_of_ge (WithTop.coe_le_coe.mpr hlen))
  · exact hp

end HearingTetrahedra.Wave.ImageEvaluation
