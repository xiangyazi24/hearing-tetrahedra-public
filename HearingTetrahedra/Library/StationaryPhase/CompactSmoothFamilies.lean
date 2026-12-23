import HearingTetrahedra.Library.StationaryPhase.SchwartzFamilies
import HearingTetrahedra.Library.StationaryPhase.SpatialDerivatives

/-!
# Joint-smooth compactly supported Schwartz families

Joint smoothness and a common compact support give continuity in the Schwartz topology. The
partial iterated derivatives are jointly continuous by the spatial inclusion formula. This is
the amplitude-regularization statement.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff SchwartzMap

namespace HearingTetrahedra.StationaryPhase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A joint-smooth family with one compact support is continuous as a family of
Schwartz functions. -/
theorem continuous_toSchwartzMap_of_joint {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set E} (hK : IsCompact K) (F : P → E → ℂ)
    (hF : ContDiff ℝ ∞ (uncurry F)) (hs : ∀ p, tsupport (F p) ⊆ K) :
    let hFs : ∀ p, ContDiff ℝ ∞ (F p) := fun _ =>
      hF.comp (contDiff_const.prodMk contDiff_id)
    let hc : ∀ p, HasCompactSupport (F p) := fun p =>
      hK.of_isClosed_subset (isClosed_tsupport _) (hs p)
    Continuous (fun p => (hc p).toSchwartzMap (hFs p)) := by
  let hFs : ∀ p, ContDiff ℝ ∞ (F p) := fun _ =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  let hc : ∀ p, HasCompactSupport (F p) := fun p =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hs p)
  have hd : ∀ n : ℕ, Continuous (fun z : P × E => iteratedFDeriv ℝ n (F z.1) z.2) :=
    fun n => continuous_iteratedFDeriv_spatial hF n
  have h := continuous_toSchwartzMap_of_compact hK F hFs hs hd
  exact h

end HearingTetrahedra.StationaryPhase
