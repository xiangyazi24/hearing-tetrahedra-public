import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndRead
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndEvaluation

/-!
# The integral at the base point at a tied end of an altitude band

At a tied end the frame of two mirrors has the constants `(0, σ, c, 1)`, and the integral at the
base point is the common one.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The integral at the base point of a tied end section** follows from the common one. -/
theorem tiedBaseValue (value : MirrorBaseValue) : TiedBaseValue := by
  intro v L σ c x r W e _ hc fits₀ hedge hsign hslope hpar hx hxL ⟨o, hf, h0, h1, h2⟩ s T hs hT0 hT
  rw [← hedge] at hf
  obtain ⟨ε, hε, value⟩ := W.baseValue value fits₀ hc hf (hx.trans hxL) (by ring) h0 h1 h2 hsign
    hslope hpar hs hT (by simpa using hT0)
  exact ⟨ε, hε, fun bc n _ hbs hb1 hnum fits => value bc n hbs hb1 hnum fits⟩

/-- **The integral at the base point of a tied end section.** -/
theorem tied_baseValue : TiedBaseValue := tiedBaseValue mirror_baseValue

end HearingTetrahedra.Wave.RowEvaluation
