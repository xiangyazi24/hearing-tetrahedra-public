import HearingTetrahedra.Wave.RowEvaluation.OpticalEndCore
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndPlace
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndTriangle

/-!
# The reading of the end sections of an optical band

At each end of an optical band and in each direction, every tight end section at a small time
before the active edge gives minus its transverse mass over `4 π` times the glide profile and
half of the circle of the row. There is no multiple of the pure oscillation.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The reading of the end sections of an optical band** follows from the integral at the base
point. -/
theorem opticalEndReading (value : OpticalBaseValue) (comparison : LocalComparison)
    (regular : ModelsRegular) (forbidden : ForbiddenTrace) (front : WedgeFrontPole) :
    OpticalEndReading := by
  intro v hv shape B L hL clock n rows _ _ K _ carried x width endRow data α nv tA ξ₀ window ξ₁ hξ₁
  obtain ⟨k, l, A, B', P, Q, P', Q', κ, hkl, T, T23, hopt, hy, hvis⟩ := data.exists_endTriangle α
  obtain ⟨foot, lim, mem, move⟩ := data.endMember_limit α window T hy hvis
  obtain ⟨hiso, hcomp⟩ := isolatedPeriod_and_isCompact_rays hv shape hL clock
  obtain ⟨e, x₀, hx₀, wedge⟩ := exists_opticalWedge_at (rows (endRow α.2)) (data.optical α.2) hkl T
    T23 hopt hy hvis foot window.pos window.line window.unit lim mem move
  have hξ : 0 < min x₀ (min ξ₀ ξ₁) := lt_min hx₀ (lt_min window.pos hξ₁)
  refine ⟨min x₀ (min ξ₀ ξ₁), hξ, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun r₀ hr₀ => ?_⟩
  obtain ⟨r, W, O, η, a, b, c, d, h, hpath, hnv⟩ := wedge _ hξ (min_le_left _ _)
  obtain ⟨r₁, size, hr₁, hsize, read⟩ := h.reads_ends (data.optical α.2) value comparison regular
    forbidden front hiso hcomp B hnv r₀ hr₀
  rw [hpath] at read
  refine ⟨r₁, size, hr₁, hsize, fun X P inner outer η₀ hη₀ E => ?_⟩
  obtain ⟨δ, ε, η, hδ, hε, hη, sum⟩ := read X P inner outer η₀ hη₀ E
  refine ⟨δ, ε, η, hδ, hε, hη, fun χ hχ ρ hρ m θ hθ w hw => ⟨0, ?_⟩⟩
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr (sum χ hχ ρ hρ m θ hθ w hw)
  rw [Polynomial.eval_zero, zero_mul, sub_zero]

end HearingTetrahedra.Wave.RowEvaluation
