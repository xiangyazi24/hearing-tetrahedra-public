import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPolygon
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedContacts
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-!
# Least contact triangles are traced by periodic rays

Every least-perimeter feasible triangle, run at unit speed, is a normalized periodic ray. The
reflection law at its corners follows from minimality. A collapsed first or third leg is moved
to the middle by rotating the corners.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.CompressedRays
open HearingTetrahedra.Rigidity
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- A least feasible triangle with first and third legs not collapsed is visited
by a periodic ray. -/
theorem exists_ray_of_least {v : Face → Point} {L : ℝ} {P₀ P₁ P₂ : Point}
    (hf : FeasibleTriangle v (P₀, P₁, P₂)) (hp : trianglePerimeter (P₀, P₁, P₂) = L)
    (hmin : ∀ u : Triple, FeasibleTriangle v u →
      trianglePerimeter (P₀, P₁, P₂) ≤ trianglePerimeter u)
    (h01 : P₀ ≠ P₁) (h20 : P₂ ≠ P₀) :
    ∃ y : Path, PeriodicRay v L y ∧ OrderedVisits y L (P₀, P₁, P₂) := by
  obtain ⟨in₀, in₁, in₂, ⟨i, j, hij, hi, hj⟩, hall⟩ := hf
  have r₀ : ∀ w ∈ tangent v P₀, ⟪w, legDir P₂ P₀⟫ = ⟪w, legDir P₀ P₁⟫ := by
    intro w hw
    refine reflection_of_eventually_le h20 h01 ?_
    filter_upwards [eventually_inside_faces in₀ hw] with ε hε
    have h := hmin (P₀ + ε • w, P₁, P₂) ⟨hε.1, in₁, in₂, ⟨i, j, hij, hε.2 hi, hε.2 hj⟩,
      fun k => (hall k).imp_left fun h => hε.2 h⟩
    simp only [trianglePerimeter] at h
    linarith
  have r₁ : P₁ ≠ P₂ → ∀ w ∈ tangent v P₁, ⟪w, legDir P₀ P₁⟫ = ⟪w, legDir P₁ P₂⟫ := by
    intro h12 w hw
    refine reflection_of_eventually_le h01 h12 ?_
    filter_upwards [eventually_inside_faces in₁ hw] with ε hε
    have h := hmin (P₀, P₁ + ε • w, P₂) ⟨in₀, hε.1, in₂, ⟨i, j, hij, hi, hj⟩,
      fun k => (hall k).imp_right (Or.imp_left fun h => hε.2 h)⟩
    simp only [trianglePerimeter] at h
    linarith
  have r₂ : P₁ ≠ P₂ → ∀ w ∈ tangent v P₂, ⟪w, legDir P₁ P₂⟫ = ⟪w, legDir P₂ P₀⟫ := by
    intro h12 w hw
    refine reflection_of_eventually_le h12 h20 ?_
    filter_upwards [eventually_inside_faces in₂ hw] with ε hε
    have h := hmin (P₀, P₁, P₂ + ε • w) ⟨in₀, in₁, hε.1, ⟨i, j, hij, hi, hj⟩,
      fun k => (hall k).imp_right (Or.imp_right fun h => hε.2 h)⟩
    simp only [trianglePerimeter] at h
    linarith
  have r : P₁ = P₂ → ∀ w ∈ tangent v P₁, ⟪w, legDir P₀ P₁⟫ = ⟪w, legDir P₂ P₀⟫ := by
    intro h12 w hw
    subst h12
    refine reflection_of_eventually_le h01 h20 ?_
    filter_upwards [eventually_inside_faces in₁ hw] with ε hε
    have h := hmin (P₀, P₁ + ε • w, P₁ + ε • w) ⟨in₀, hε.1, hε.1, ⟨i, j, hij, hi, hj⟩,
      fun k => (hall k).imp_right (Or.imp (fun h => hε.2 h) fun h => hε.2 h)⟩
    simp only [trianglePerimeter, dist_self] at h
    linarith
  exact exists_ray_of_reflection hp in₀ in₁ in₂ h01 h20 r₀ r₁ r₂ r

/-- A segment whose ends are both shortest among tangential moves is visited
back and forth by a periodic ray. -/
theorem exists_ray_of_retrace {v : Face → Point} {L : ℝ} {X Y : Point} (hXY : X ≠ Y)
    (inX : Inside v X) (inY : Inside v Y) (hL : 2 * dist X Y = L)
    (atX : ∀ w ∈ tangent v X, ∀ᶠ ε : ℝ in 𝓝 0,
      dist Y X + dist X Y ≤ dist Y (X + ε • w) + dist (X + ε • w) Y)
    (atY : ∀ w ∈ tangent v Y, ∀ᶠ ε : ℝ in 𝓝 0,
      dist X Y + dist Y X ≤ dist X (Y + ε • w) + dist (Y + ε • w) X) :
    ∃ y : Path, PeriodicRay v L y ∧ OrderedVisits y L (Y, X, X) := by
  refine exists_ray_of_reflection ?_ inY inX inX hXY.symm hXY
    (fun w hw => reflection_of_eventually_le hXY hXY.symm (atY w hw))
    (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun _ w hw => reflection_of_eventually_le hXY.symm hXY (atX w hw))
  rw [dist_self, dist_comm Y X]
  linarith

/-- Every least-perimeter feasible triangle is traversed at metric speed by a
normalized periodic ray. -/
theorem minimizingMetricRays : MinimizingMetricRays := by
  intro v L q hf hp hmin
  have visits : ∃ y : Path, PeriodicRay v L y ∧ OrderedVisits y L q := by
    obtain ⟨P₀, P₁, P₂⟩ := q
    have hpos := trianglePerimeter_pos hf
    obtain ⟨in₀, in₁, in₂, ⟨i, j, hij, hi, hj⟩, hall⟩ := hf
    by_cases h01 : P₀ = P₁
    · subst h01
      have h02 : P₀ ≠ P₂ := by
        rintro rfl
        simp [trianglePerimeter] at hpos
      have hlen : 2 * dist P₀ P₂ = L := by
        simp only [trianglePerimeter, dist_self, dist_comm P₂ P₀] at hp
        linarith
      obtain ⟨y, hy, hv⟩ := exists_ray_of_retrace h02 in₀ in₂ hlen
        (fun w hw => by
          filter_upwards [eventually_inside_faces in₀ hw] with ε hε
          have h := hmin (P₀ + ε • w, P₀ + ε • w, P₂) ⟨hε.1, hε.1, in₂,
            ⟨i, j, hij, hε.2 hi, hε.2 hj⟩,
            fun k => (hall k).imp (fun h => hε.2 h) (Or.imp_left fun h => hε.2 h)⟩
          simp only [trianglePerimeter, dist_self] at h
          linarith [dist_comm P₀ P₂, dist_comm (P₀ + ε • w) P₂])
        (fun w hw => by
          filter_upwards [eventually_inside_faces in₂ hw] with ε hε
          have h := hmin (P₀, P₀, P₂ + ε • w) ⟨in₀, in₀, hε.1, ⟨i, j, hij, hi, hj⟩,
            fun k => (hall k).imp_right (Or.imp_right fun h => hε.2 h)⟩
          simp only [trianglePerimeter, dist_self] at h
          linarith)
      exact ⟨y, hy, orderedVisits_rotate12 (PeriodicRay.periodic hy) hv⟩
    by_cases h20 : P₂ = P₀
    · subst h20
      have hlen : 2 * dist P₂ P₁ = L := by
        simp only [trianglePerimeter, dist_self, dist_comm P₁ P₂] at hp
        linarith
      obtain ⟨y, hy, hv⟩ := exists_ray_of_retrace h01 in₀ in₁ hlen
        (fun w hw => by
          filter_upwards [eventually_inside_faces in₀ hw] with ε hε
          have h := hmin (P₂ + ε • w, P₁, P₂ + ε • w) ⟨hε.1, in₁, hε.1,
            ⟨i, j, hij, hε.2 hi, hε.2 hj⟩,
            fun k => (hall k).imp (fun h => hε.2 h) (Or.imp_right fun h => hε.2 h)⟩
          simp only [trianglePerimeter, dist_self] at h
          linarith [dist_comm P₁ P₂, dist_comm P₁ (P₂ + ε • w)])
        (fun w hw => by
          filter_upwards [eventually_inside_faces in₁ hw] with ε hε
          have h := hmin (P₂, P₁ + ε • w, P₂) ⟨in₀, hε.1, in₂, ⟨i, j, hij, hi, hj⟩,
            fun k => (hall k).imp_right (Or.imp_left fun h => hε.2 h)⟩
          simp only [trianglePerimeter, dist_self] at h
          linarith)
      exact ⟨y, hy, orderedVisits_rotate23 (PeriodicRay.periodic hy) hv⟩
    exact exists_ray_of_least ⟨in₀, in₁, in₂, ⟨i, j, hij, hi, hj⟩, hall⟩ hp hmin h01 h20
  obtain ⟨y, hy, hv⟩ := visits
  exact ⟨y, hy, metricTrianglePath_of_lipschitz (PeriodicRay.periodic hy)
    (OrbitCover.lipschitz_of_periodicRay hy) hv hp⟩

end HearingTetrahedra.Wave.PeriodicTrace
