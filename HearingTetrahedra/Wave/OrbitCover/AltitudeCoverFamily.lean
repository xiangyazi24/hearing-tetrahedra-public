import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit
import Mathlib.Topology.Connected.Clopen

/-!
# Compact shift families of product-altitude rays

A signed interval of base-phase representatives determines a single carrier if
the local classified family is open relative to all periodic rays. Time
reversal does not enlarge the carrier when the representatives retrace.
-/

noncomputable section

open Set Function
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

/-- The three possible parameter spaces at the product altitude. -/
inductive AltitudeBandKind where
  | isolated
  | halfBand
  | signedBand

/-- Zero is the apex parameter. In the signed interval its two signs label the
two different tied ends. -/
def AltitudeBandKind.parameters : AltitudeBandKind → Set ℝ
  | .isolated => Icc 0 0
  | .halfBand => Icc 0 1
  | .signedBand => Icc (-1) 1

/-- Compact phase lifts of a parameterized family, including both copies
of the period endpoint. -/
def altitudePhaseFamily (b : AltitudeBandKind) (L : ℝ) (Y : ℝ → Path) : Set Path :=
  (fun p : ℝ × ℝ => timeShift (Y p.1) p.2) '' (b.parameters ×ˢ Icc 0 L)

/-- Shift-phase dependence is jointly continuous in the compact-open topology. -/
theorem continuous_altitudePhaseFamily {Y : ℝ → Path} (hY : Continuous Y) :
    Continuous (fun p : ℝ × ℝ => timeShift (Y p.1) p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × ℝ) × ℝ => Y p.1.1 (p.2 + p.1.2))
  exact continuous_eval.comp ((hY.comp continuous_fst.fst).prodMk
    (continuous_snd.add continuous_fst.snd))

/-- The phase family is compact without a compactness assumption on all
periodic rays. -/
theorem isCompact_altitudePhaseFamily (b : AltitudeBandKind) (L : ℝ) {Y : ℝ → Path}
    (hY : Continuous Y) : IsCompact (altitudePhaseFamily b L Y) := by
  have hb : IsCompact b.parameters := by
    cases b <;> exact isCompact_Icc
  exact (hb.prod isCompact_Icc).image (continuous_altitudePhaseFamily hY)

/-- The phase family is connected for a nonnegative period bound. -/
theorem isConnected_altitudePhaseFamily (b : AltitudeBandKind) {L : ℝ} (hL : 0 ≤ L)
    {Y : ℝ → Path} (hY : Continuous Y) : IsConnected (altitudePhaseFamily b L Y) := by
  have hb : IsConnected b.parameters := by
    cases b <;> apply isConnected_Icc <;> norm_num
  exact (hb.prod (isConnected_Icc hL)).image _ (continuous_altitudePhaseFamily hY).continuousOn

/-- Reverse phase on an even representative is just the opposite shift. -/
theorem reverse_timeShift_of_retrace {y : Path} (hy : ∀ t, y (-t) = y t) (c : ℝ) :
    reversePath (timeShift y c) = timeShift y (-c) := by
  refine ContinuousMap.ext fun t => ?_
  change y (-t + c) = y (t + -c)
  rw [show -t + c = -(t + -c) by ring, hy]

/-- Reduce an arbitrary phase to the conventional compact period interval. -/
theorem timeShift_eq_compact_phase {y : Path} {L : ℝ} (hL : 0 < L) (hy : Periodic y L)
    (c : ℝ) : ∃ c' ∈ Icc 0 L, timeShift y c' = timeShift y c := by
  let d := toIcoMod hL 0 c
  have hd : d ∈ Ico 0 L := by
    have h := toIcoMod_mem_Ico hL 0 c
    simpa only [zero_add] using h
  refine ⟨d, ⟨hd.1, hd.2.le⟩, ?_⟩
  refine ContinuousMap.ext fun t => ?_
  have he : t + d = t + c - (toIcoDiv hL 0 c) • L := by
    simp only [d, toIcoMod]
    ring
  change y (t + d) = y (t + c)
  rw [he, hy.sub_zsmul_eq]

/-- The image is stable under time reversal when each base representative
retraces and has the asserted period. -/
theorem reverse_mem_altitudePhaseFamily (b : AltitudeBandKind) {L : ℝ} (hL : 0 < L)
    {Y : ℝ → Path} (hper : ∀ p ∈ b.parameters, Periodic (Y p) L)
    (hret : ∀ p ∈ b.parameters, ∀ t, Y p (-t) = Y p t) {y : Path}
    (hy : y ∈ altitudePhaseFamily b L Y) : reversePath y ∈ altitudePhaseFamily b L Y := by
  rcases hy with ⟨⟨p, c⟩, ⟨hp, hc⟩, rfl⟩
  obtain ⟨c', hc', he⟩ := timeShift_eq_compact_phase hL (hper p hp) (-c)
  exact ⟨(p, c'), ⟨hp, hc'⟩, he.trans (reverse_timeShift_of_retrace (hret p hp) c).symm⟩

/-- The connected component of a displayed member is exactly the compact
continuous family if the local exhaustion makes that family relatively open. -/
theorem connectedComponentIn_eq_altitudePhaseFamily {R : Set Path} (b : AltitudeBandKind)
    {L : ℝ} (hL : 0 ≤ L) {Y : ℝ → Path} (hY : Continuous Y)
    (hsub : altitudePhaseFamily b L Y ⊆ R)
    (hopen : IsOpen ((Subtype.val : R → Path) ⁻¹' altitudePhaseFamily b L Y))
    {y : Path} (hy : y ∈ altitudePhaseFamily b L Y) :
    connectedComponentIn R y = altitudePhaseFamily b L Y := by
  have hC := isConnected_altitudePhaseFamily b hL hY
  have hcl : IsClopen ((Subtype.val : R → Path) ⁻¹' altitudePhaseFamily b L Y) :=
    ⟨(isCompact_altitudePhaseFamily b L hY).isClosed.preimage continuous_subtype_val, hopen⟩
  apply Subset.antisymm
  · rw [connectedComponentIn_eq_image (hsub hy)]
    rintro _ ⟨q, hq, rfl⟩
    exact hcl.connectedComponent_subset (show (⟨y, hsub hy⟩ : R) ∈
      (Subtype.val : R → Path) ⁻¹' altitudePhaseFamily b L Y from hy) hq
  · exact hC.isPreconnected.subset_connectedComponentIn hy hsub

/-- The geometric construction for the product-altitude orbit cover. The family includes the
local exhaustion, rather than imposing that every close ray still touches the triggering
active edge. -/
structure AltitudeOrbitData (v : Fin 4 → Point) (L : ℝ) where
  /-- The ties in the product chart fix the parameter interval. -/
  kind : AltitudeBandKind
  /-- Base-phase representatives of the classified paths. -/
  path : ℝ → Path
  /-- Continuity in the parameter. -/
  continuous_path : Continuous path
  /-- Each displayed phase gives a periodic ray. -/
  periodicRays : altitudePhaseFamily kind L path ⊆ rays v L
  /-- The same displaced path is traversed after reversal. -/
  retraces : ∀ p ∈ kind.parameters, ∀ t, path p (-t) = path p t
  /-- Local exhaustion by the displayed family, inside the period class. -/
  locally_exhausts :
    IsOpen ((Subtype.val : rays v L → Path) ⁻¹' altitudePhaseFamily kind L path)

/-- If the geometric family covers a representative then it is its entire
carrier; adjoining the reverse component adds nothing. -/
theorem AltitudeOrbitData.carrier_eq {v : Fin 4 → Point} {L : ℝ} (hL : 0 < L)
    (C : AltitudeOrbitData v L) {y : Path} (hy : y ∈ altitudePhaseFamily C.kind L C.path) :
    carrierOf v L y = altitudePhaseFamily C.kind L C.path := by
  have hper (p : ℝ) (hp : p ∈ C.kind.parameters) : Periodic (C.path p) L := by
    have hm : C.path p ∈ altitudePhaseFamily C.kind L C.path := by
      refine ⟨(p, 0), ⟨hp, le_rfl, hL.le⟩, ?_⟩
      ext t
      simp [timeShift_apply]
    exact (C.periodicRays hm).periodic
  have hrev := reverse_mem_altitudePhaseFamily C.kind hL hper C.retraces hy
  unfold carrierOf
  rw [connectedComponentIn_eq_altitudePhaseFamily C.kind hL.le C.continuous_path
      C.periodicRays C.locally_exhausts hy,
    connectedComponentIn_eq_altitudePhaseFamily C.kind hL.le C.continuous_path
      C.periodicRays C.locally_exhausts hrev, union_self]

end HearingTetrahedra.Wave.OrbitCover
