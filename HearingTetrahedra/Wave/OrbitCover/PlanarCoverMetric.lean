import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! # Saturation of the three-leg length budget

This part depends on the spatial Lipschitz estimate only. In particular, it
does not choose lifts of nearby paths or assume that they stay in the face.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

private theorem dist_path_le {E : Type*} [PseudoMetricSpace E] {y : ℝ → E}
    (hy : LipschitzWith 1 y) {a b : ℝ} (hab : a ≤ b) :
    dist (y a) (y b) ≤ b - a := by
  have h := hy.dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)] at h
  linarith

/-- The sum of the three gaps is the period, so all three distance
inequalities are equalities, including the return through the time seam. -/
theorem cyclic_distances_eq {E : Type*} [PseudoMetricSpace E] {y : ℝ → E}
    {a b c L : ℝ} (hy : LipschitzWith 1 y) (hp : Function.Periodic y L)
    (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a + L)
    (perimeter : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L) :
    dist (y a) (y b) = b - a ∧ dist (y b) (y c) = c - b ∧
      dist (y c) (y (a + L)) = a + L - c := by
  have e₁ := dist_path_le hy hab
  have e₂ := dist_path_le hy hbc
  have e₃ := dist_path_le hy hca
  rw [hp a] at e₃ ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Both shorter gaps in a saturated leg themselves attain the Lipschitz bound. -/
theorem saturated_subdistances {E : Type*} [PseudoMetricSpace E] {y : ℝ → E}
    (hy : LipschitzWith 1 y) {a b t : ℝ} (ht : t ∈ Icc a b)
    (h : dist (y a) (y b) = b - a) :
    dist (y a) (y t) = t - a ∧ dist (y t) (y b) = b - t := by
  have e₁ := dist_path_le hy ht.1
  have e₂ := dist_path_le hy ht.2
  have e := dist_triangle (y a) (y t) (y b)
  exact ⟨by linarith, by linarith⟩

/-- A saturated leg in a real strictly convex space is precisely a
unit-speed straight chord in its given time parameter. -/
theorem saturated_leg_eq_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {y : ℝ → E} (hy : LipschitzWith 1 y) {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (h : dist (y a) (y b) = b - a) :
    y t = AffineMap.lineMap (y a) (y b) ((t - a) / (b - a)) := by
  obtain ⟨d₁, d₂⟩ := saturated_subdistances hy ht h
  have eqn : dist (y a) (y t) + dist (y t) (y b) = dist (y a) (y b) := by linarith
  obtain ⟨r, hr, he⟩ := dist_add_dist_eq_iff.mp eqn
  rw [dist_comm, ← he, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hr.1, h] at d₁
  have dr : r = (t - a) / (b - a) := (eq_div_iff (sub_ne_zero.mpr hab.ne')).2 d₁
  rw [← dr]
  exact he.symm

/-- A saturated leg stays in its closed chord, including at its endpoints. -/
theorem saturated_leg_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {y : ℝ → E} (hy : LipschitzWith 1 y) {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (h : dist (y a) (y b) = b - a) :
    y t ∈ segment ℝ (y a) (y b) := by
  rw [← affineSegment_eq_segment]
  refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).2 (by linarith [ht.2])⟩, ?_⟩
  exact (saturated_leg_eq_lineMap hy hab ht h).symm

/-- The starting vertex of a three-leg polygon occurs only once in a
half-open period. The opposite-side exclusion is geometric and makes no
assertion about nearby periodic rays. -/
theorem first_vertex_unique {y : Path} {a b c L : ℝ} (hy : LipschitzWith 1 y)
    (per : Function.Periodic y L) (hab : a < b) (hbc : b < c) (hca : c < a + L)
    (length : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L)
    (opp : y a ∉ segment ℝ (y b) (y c)) {t : ℝ} (ht : t ∈ Ico a (a + L))
    (hv : y t = y a) : t = a := by
  obtain ⟨e₁, e₂, e₃⟩ := cyclic_distances_eq hy per hab.le hbc.le hca.le length
  by_cases htb : t ≤ b
  · have e := (saturated_subdistances hy ⟨ht.1, htb⟩ e₁).1
    rw [hv, dist_self] at e
    linarith
  · by_cases htc : t ≤ c
    · have hmem := saturated_leg_mem_segment hy hbc
        (t := t) ⟨(not_le.mp htb).le, htc⟩ e₂
      rw [hv] at hmem
      exact False.elim (opp hmem)
    · have e := (saturated_subdistances hy ⟨(not_le.mp htc).le, ht.2.le⟩ e₃).2
      rw [per a, hv, dist_self] at e
      exfalso
      linarith [ht.2]

/-- There is no period strictly between zero and the period of the triangle. -/
theorem no_shorter_shift_of_triangle {v : Fin 4 → Point} {y : Path} {a b c L : ℝ}
    (hy : PeriodicRay v L y) (hab : a < b) (hbc : b < c) (hca : c < a + L)
    (length : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L)
    (opp : y a ∉ segment ℝ (y b) (y c)) {u : ℝ} (hu : u ∈ Ioo 0 L) :
    timeShift y u ≠ y := by
  intro eqn
  have he : y (a + u) = y a := DFunLike.congr_fun eqn a
  have uniq := first_vertex_unique (lipschitz_of_periodicRay hy) hy.periodic
    hab hbc hca length opp (t := a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ he
  linarith [hu.1]

end HearingTetrahedra.Wave.OrbitCover
