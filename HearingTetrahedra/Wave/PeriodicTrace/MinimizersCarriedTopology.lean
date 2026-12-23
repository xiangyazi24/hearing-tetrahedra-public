import HearingTetrahedra.Wave.PeriodicTrace.Carriers

/-!
# Time shifts and reversal of periodic-ray carriers

The carrier of a periodic ray is unchanged by a continuous time shift within the ray space or by
reversing the direction of traversal. The proof uses the compact-open topology on spatial paths.
-/
noncomputable section

open Filter Set
open scoped Topology
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Translate the time origin of a continuous spatial path. -/
def shiftPath (y : Path) (c : ℝ) : Path :=
  ⟨fun u => y (u+c), y.continuous.comp (continuous_id.add_const c)⟩

/-- Translation by zero fixes a path. -/
@[simp] theorem shiftPath_zero (y : Path) : shiftPath y 0 = y := by
  apply ContinuousMap.ext
  intro u
  simp [shiftPath]

/-- Successive time translations add. -/
theorem shiftPath_add (y : Path) (c d : ℝ) :
    shiftPath (shiftPath y c) d = shiftPath y (c+d) := by
  apply ContinuousMap.ext
  intro u
  simp only [shiftPath, ContinuousMap.coe_mk]
  congr 1
  ring

/-- Reversal after a time shift is the opposite shift of the reversed path. -/
theorem reversePath_shiftPath (y : Path) (c : ℝ) :
    reversePath (shiftPath y c) = shiftPath (reversePath y) (-c) := by
  apply ContinuousMap.ext
  intro u
  simp only [reversePath, shiftPath, ContinuousMap.coe_mk]
  congr 1
  ring

/-- Reversing a path twice returns the original path. -/
@[simp] theorem reversePath_reverse (y : Path) : reversePath (reversePath y) = y := by
  apply ContinuousMap.ext
  intro u
  simp [reversePath]

/-- The time shift depends continuously on its origin in the compact-open
topology. -/
theorem continuous_shiftPath (y : Path) : Continuous (shiftPath y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact y.continuous.comp (continuous_snd.add continuous_fst)

/-- A continuous interval of time shifts lies in the same connected component
of periodic-ray space. -/
theorem mem_connectedComponentIn_shift {v : Fin 4 → Point} {L : ℝ}
    {y : Path} (hshift : ∀ c, shiftPath y c ∈ rays v L) (c : ℝ) :
    shiftPath y c ∈ connectedComponentIn (rays v L) y := by
  let S := shiftPath y '' uIcc (0:ℝ) c
  have hS : IsPreconnected S :=
    isPreconnected_uIcc.image _ (continuous_shiftPath y).continuousOn
  have hyS : y ∈ S := ⟨0, left_mem_uIcc, by simp⟩
  have hSF : S ⊆ rays v L := by
    rintro _ ⟨d, _, rfl⟩
    exact hshift d
  apply hS.subset_connectedComponentIn hyS hSF
  exact ⟨c, right_mem_uIcc, rfl⟩

/-- Reversal depends continuously on the path in the compact-open topology. -/
theorem continuous_reversePath : Continuous (reversePath : Path → Path) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk continuous_snd.neg)

/-- A fixed time shift depends continuously on the path. -/
theorem continuous_shiftPath_apply (c : ℝ) : Continuous (fun y : Path => shiftPath y c) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk (continuous_snd.add_const c))

/-- Reversal maps a reversal-closed ray space onto itself. -/
theorem reverse_image_rays {v : Fin 4 → Point} {L : ℝ}
    (hrev : ∀ z ∈ rays v L, reversePath z ∈ rays v L) :
    reversePath '' rays v L = rays v L := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hrev z hz
  · intro z hz
    exact ⟨reversePath z, hrev z hz, reversePath_reverse z⟩

/-- Reversal sends the component of a ray to the component of its reverse. -/
theorem reverse_mem_connectedComponentIn {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L)
    (hz : z ∈ connectedComponentIn (rays v L) y) :
    reversePath z ∈ connectedComponentIn (rays v L) (reversePath y) := by
  have hi := continuous_reversePath.continuousOn.image_connectedComponentIn_subset
    (s := rays v L) (a := y) hy
  rw [reverse_image_rays hrev] at hi
  exact hi ⟨z, hz, rfl⟩

/-- A time shift within periodic-ray space preserves the whole carrier,
including the component of the reversed path. -/
theorem carrierOf_shift {v : Fin 4 → Point} {L : ℝ}
    {y : Path} (hshift : ∀ c, shiftPath y c ∈ rays v L)
    (hshiftRev : ∀ c, shiftPath (reversePath y) c ∈ rays v L) (c : ℝ) :
    carrierOf v L (shiftPath y c) = carrierOf v L y := by
  have hcomp := connectedComponentIn_eq (mem_connectedComponentIn_shift hshift c)
  have hrev := connectedComponentIn_eq
    (mem_connectedComponentIn_shift hshiftRev (-c))
  unfold carrierOf
  rw [reversePath_shiftPath, ← hcomp, ← hrev]

/-- Every member of a reversal-closed carrier has that same carrier. -/
theorem carrierOf_eq_of_mem {v : Fin 4 → Point} {L : ℝ}
    {y z : Path} (hy : y ∈ rays v L)
    (hrev : ∀ w ∈ rays v L, reversePath w ∈ rays v L)
    (hz : z ∈ carrierOf v L y) : carrierOf v L z = carrierOf v L y := by
  rcases hz with hz | hz
  · have hc := connectedComponentIn_eq hz
    have hr := connectedComponentIn_eq (reverse_mem_connectedComponentIn hy hrev hz)
    unfold carrierOf
    rw [← hc,← hr]
  · have hc := connectedComponentIn_eq hz
    have hr0 := reverse_mem_connectedComponentIn (y := reversePath y) (hrev _ hy) hrev hz
    have hr : connectedComponentIn (rays v L) y =
        connectedComponentIn (rays v L) (reversePath z) := by
      simpa only [reversePath_reverse] using connectedComponentIn_eq hr0
    unfold carrierOf
    rw [← hc,← hr]
    exact union_comm _ _

end HearingTetrahedra.Wave.PeriodicTrace
