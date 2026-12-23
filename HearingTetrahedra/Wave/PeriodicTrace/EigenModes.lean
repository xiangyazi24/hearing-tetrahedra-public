import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.Wave.PeriodicTrace.CyclicTrace
import HearingTetrahedra.Wave.ForbiddenArc.CompactTrace

/-!
# The Dirichlet modes of a tetrahedron

The members of a Dirichlet eigenbasis are orthonormal square-integrable functions that vanish
almost everywhere off the open tetrahedron, and their frequencies have cubic growth.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate Distributions
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet OpenProblems.QEDM009

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- The modes of an eigenbasis as functions on space. -/
def eigenModes {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) : Point → ℂ :=
  ((B.basis n : Physical U) : Ambient ℂ)

/-- The frequencies of an eigenbasis. -/
def eigenFrequency {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) : ℝ :=
  Real.sqrt (B.value n)

/-- The modes of an eigenbasis are orthonormal and square integrable. -/
theorem orthonormal_eigenModes {U : Opens Point} (B : DirichletEigenbasis U) :
    OrthonormalModes (eigenModes B) := by
  refine ⟨fun n => Lp.memLp _, fun a b => ?_⟩
  have h : inner ℂ (B.basis b) (B.basis a) = if b = a then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp B.basis.orthonormal b a
  rw [Submodule.coe_inner, L2.inner_def] at h
  simp only [eq_comm (a := a), ← h, eigenModes, RCLike.inner_apply]

/-- Every physical function vanishes almost everywhere off the open set. -/
theorem physical_ae_zero {U : Opens Point} (g : Physical U) :
    ∀ᵐ x : Point, x ∉ (U : Set Point) → ((g : Ambient ℂ) : Point → ℂ) x = 0 := by
  let T := LpToLpRestrictCLM Point ℂ ℂ (MeasureTheory.volume : Measure Point) 2 (U : Set Point)ᶜ
  have hT (f : Ambient ℂ) : T f =ᵐ[MeasureTheory.volume.restrict (U : Set Point)ᶜ] f :=
    LpToLpRestrictCLM_coeFn ℂ (U : Set Point)ᶜ f
  have hle : (testLp (V := ℂ) U).range.topologicalClosure ≤ LinearMap.ker T.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      apply Lp.ext
      have h1 : (testLp U f : Point → ℂ) =ᵐ[MeasureTheory.volume] (f : Point → ℂ) :=
        MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
      filter_upwards [hT (testLp U f), ae_restrict_of_ae h1,
        ae_restrict_mem U.isOpen.isClosed_compl.measurableSet,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := MeasureTheory.volume.restrict (U : Set Point)ᶜ)] with x h2 h3 h4 h5
      change T (testLp U f) x = _
      rw [h2, h3, h5]
      exact image_eq_zero_of_notMem_tsupport fun hx => h4 (f.tsupport_subset hx)
    · exact T.isClosed_ker
  have h0 : T (g : Ambient ℂ) = 0 := LinearMap.mem_ker.mp (hle g.property)
  have h1 := hT (g : Ambient ℂ)
  rw [h0] at h1
  have h2 : ∀ᵐ x ∂(MeasureTheory.volume.restrict (U : Set Point)ᶜ),
      ((g : Ambient ℂ) : Point → ℂ) x = 0 := by
    filter_upwards [h1, Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := MeasureTheory.volume.restrict (U : Set Point)ᶜ)] with x h3 h4
    rw [← h3, h4]
    rfl
  exact (ae_restrict_iff' U.isOpen.isClosed_compl.measurableSet).mp h2

/-- The eigenvalue sequence of the tetrahedron is the one of every eigenbasis. -/
theorem eigenvalueSequence_eq {v : Fin 4 → Point}
    (B : DirichletEigenbasis (tetrahedronInterior v)) (n : ℕ) :
    Rigidity.eigenvalueSequence v n = B.value n :=
  dirichletEigenvalue_succ (isBounded_tetrahedronInterior v) B n

/-- The frequencies of a nondegenerate tetrahedron have cubic growth. -/
theorem cubicGrowth_eigenFrequency {v : Fin 4 → Point}
    (B : DirichletEigenbasis (tetrahedronInterior v)) : CubicGrowth (eigenFrequency B) := by
  obtain ⟨R, hR, hsub⟩ := (isBounded_tetrahedronInterior v).subset_closedBall_lt 0 0
  exact ⟨(12 * R) ^ 3, by positivity, fun n => ⟨Real.sqrt_nonneg _,
    Wave.ForbiddenArc.cubicFrequencyCount (isBounded_tetrahedronInterior v) hR hsub B n⟩⟩

end HearingTetrahedra.Wave.PeriodicTrace
