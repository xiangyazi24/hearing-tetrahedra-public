import HearingTetrahedra.HeatTrace.Readings
import HearingTetrahedra.Dirichlet.HeatTrace
import HearingTetrahedra.Dirichlet.MinMax.Attainment
import HearingTetrahedra.Dirichlet.MinMax.CourantFischer

/-!
# The min-max eigenvalues are the Friedrichs eigenvalues

The Courant–Fischer numbers over real compactly supported tests are the ordered eigenvalues of
the Friedrichs Dirichlet eigenbasis. The heat series of a nondegenerate tetrahedron therefore
converges for positive time to the trace of the Dirichlet heat semigroup, and the min-max
eigenvalues inherit the polynomial growth of the eigenbasis values.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter
open OpenProblems.QEDM009

/-- On a bounded open set, the `k`-th number given by the Courant–Fischer formula over real smooth
test functions of compact support is the `k`-th eigenvalue of an orthonormal basis of eigenfunctions
of the Dirichlet Laplacian. -/
theorem dirichletEigenvalue_eq_value {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (B : DirichletEigenbasis U) {k : ℕ} (hk : 0 < k) :
    dirichletEigenvalue (U : Set Point) k = B.value (k - 1) := by
  have hlow : B.value (k - 1) ∈ lowerBounds {r : ℝ | ∃ φ : Fin k → E3 → ℝ,
      (∀ i, IsTestFn (U : Set Point) (φ i)) ∧ LinearIndependent ℝ φ ∧ r = maxRayleigh φ} := by
    rintro r ⟨φ, hφ, hli, rfl⟩
    exact le_maxRayleigh hU B hk φ hφ hli
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨φ, hφ, hli, hle⟩ := exists_maxRayleigh_le hU B hk hε
    exact (csInf_le ⟨_, hlow⟩ ⟨φ, hφ, hli, rfl⟩).trans hle
  · obtain ⟨φ, hφ, hli, -⟩ := exists_maxRayleigh_le hU B hk one_pos
    exact le_csInf ⟨_, φ, hφ, hli, rfl⟩ hlow

/-- The min-max sequence, started at its first term, is the eigenbasis value sequence. -/
theorem dirichletEigenvalue_succ {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (B : DirichletEigenbasis U) (n : ℕ) :
    dirichletEigenvalue (U : Set Point) (n + 1) = B.value n :=
  dirichletEigenvalue_eq_value hU B n.succ_pos

/-- The interior of a tetrahedron is bounded. -/
theorem isBounded_tetrahedronInterior (v : Fin 4 → E3) :
    Bornology.IsBounded (tetrahedronInterior v : Set Point) :=
  ((Set.finite_range v).isCompact_convexHull ℝ).isBounded.subset interior_subset

/-- The heat series of the min-max eigenvalues of a tetrahedron sums to the heat trace of every
Dirichlet eigenbasis, for every positive time. -/
theorem hasSum_heat_dirichletEigenvalue (v : Fin 4 → E3)
    (B : DirichletEigenbasis (tetrahedronInterior v)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-t * dirichletEigenvalue (interior (tetra v)) (n + 1)))
      (heatTrace B t) := by
  have hU := isBounded_tetrahedronInterior v
  obtain ⟨R, hR, hsub⟩ := hU.subset_closedBall_lt 0 0
  have h := heatTrace_hasSum hU hR hsub B ht
  have he : (fun n : ℕ => Real.exp (-t * dirichletEigenvalue (interior (tetra v)) (n + 1))) =
      fun n => Real.exp (-t * B.value n) :=
    funext fun n => congrArg (fun r => Real.exp (-t * r)) (dirichletEigenvalue_succ hU B n)
  rw [he]
  exact h

/-- The heat series of a nondegenerate tetrahedron converges for every positive time. -/
theorem summable_heat {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => Real.exp (-t * dirichletEigenvalue (interior (tetra v)) (n + 1)) := by
  obtain ⟨B⟩ := exists_dirichletEigenbasis (isBounded_tetrahedronInterior v) (interior_nonempty hv)
  exact (hasSum_heat_dirichletEigenvalue v B ht).summable

/-- The heat function read from the min-max eigenvalues is the trace of the Dirichlet heat
semigroup. -/
theorem heat_eq_heatTrace (v : Fin 4 → E3) (B : DirichletEigenbasis (tetrahedronInterior v))
    {t : ℝ} (ht : 0 < t) : HeatReadings.heat v t = heatTrace B t :=
  (hasSum_heat_dirichletEigenvalue v B ht).tsum_eq

/-- Tetrahedra with equal min-max spectra have equal Dirichlet heat traces at every time. -/
theorem heatTrace_eq_of_dirichletEigenvalue_eq {v w : Fin 4 → E3}
    (B : DirichletEigenbasis (tetrahedronInterior v))
    (D : DirichletEigenbasis (tetrahedronInterior w))
    (hs : ∀ k : ℕ, 1 ≤ k → dirichletEigenvalue (interior (tetra v)) k =
      dirichletEigenvalue (interior (tetra w)) k) (t : ℝ) : heatTrace B t = heatTrace D t := by
  apply heatTrace_eq_of_value_eq
  intro n
  exact (dirichletEigenvalue_succ (isBounded_tetrahedronInterior v) B n).symm.trans
    ((hs (n + 1) n.succ_pos).trans
      (dirichletEigenvalue_succ (isBounded_tetrahedronInterior w) D n))

/-- Every natural number lies between consecutive cubes. -/
private theorem exists_cube_bracket (n : ℕ) : ∃ m : ℕ, m ^ 3 ≤ n ∧ n < (m + 1) ^ 3 := by
  induction n with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨m, h1, h2⟩ := ih
    by_cases h : n + 1 < (m + 1) ^ 3
    · exact ⟨m, by omega, h⟩
    · have h3 : (m + 1) ^ 3 < (m + 1 + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      exact ⟨m + 1, not_lt.mp h, by omega⟩

/-- The index of a Dirichlet eigenvalue is at most a constant times the cube of its value. -/
theorem natCast_le_mul_value_cube {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U) (n : ℕ) :
    (n : ℝ) ≤ (2 * cellGrowthConstant U R) ^ 3 * B.value n ^ 3 := by
  have hK := cellGrowthConstant_pos hU hR hsub B
  have hv := B.value_pos n
  obtain ⟨m, h1, h2⟩ := exists_cube_bracket n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : n = 0 := by omega
    have hz : (n : ℝ) = 0 := by rw [h0, Nat.cast_zero]
    rw [hz]
    positivity
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hρ := (resolventValue_antitone B h1).trans
      (resolventValue_le_cellConstant_mul_inclusionNorm hU hR hsub hm B)
    rw [cellConstant_mul_inclusionNorm_eq U R hm, resolventValue, inv_eq_one_div,
      div_le_div_iff₀ hv hm', one_mul] at hρ
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    calc
      (n : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by exact_mod_cast h2.le
      _ ≤ (2 * (cellGrowthConstant U R * B.value n)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by ring

/-- Polynomial growth of the min-max eigenvalues of a nondegenerate tetrahedron: the index is at
most a constant times the cube of the eigenvalue. -/
theorem exists_natCast_le_mul_dirichletEigenvalue_cube {v : Fin 4 → E3}
    (hv : AffineIndependent ℝ v) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      0 < dirichletEigenvalue (interior (tetra v)) (n + 1) ∧
        (n : ℝ) ≤ C * dirichletEigenvalue (interior (tetra v)) (n + 1) ^ 3 := by
  have hU := isBounded_tetrahedronInterior v
  obtain ⟨B⟩ := exists_dirichletEigenbasis hU (interior_nonempty hv)
  obtain ⟨R, hR, hsub⟩ := hU.subset_closedBall_lt 0 0
  have hK := cellGrowthConstant_pos hU hR hsub B
  refine ⟨(2 * cellGrowthConstant (tetrahedronInterior v) R) ^ 3, by positivity, fun n => ?_⟩
  have he : dirichletEigenvalue (interior (tetra v)) (n + 1) = B.value n :=
    dirichletEigenvalue_succ hU B n
  rw [he]
  exact ⟨B.value_pos n, natCast_le_mul_value_cube hU hR hsub B n⟩

end HearingTetrahedra.Dirichlet
