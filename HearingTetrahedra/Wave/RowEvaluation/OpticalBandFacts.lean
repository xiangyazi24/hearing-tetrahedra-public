import HearingTetrahedra.Wave.OrbitCover.OpticalBandParity
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctMembers
import HearingTetrahedra.Wave.RowEvaluation.BandRemainderPieces
import HearingTetrahedra.Wave.RowEvaluation.OpticalDirectedBand
import HearingTetrahedra.Wave.RowEvaluation.RemainderGlue

/-!
# The members of the two directed families of an optical band

The data of an optical band make the family and its reverse a directed band, and the interior
members of both visit no vertex and no active edge and have charts.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L} {n : ℕ}
  {rows : Fin n → PhysicalRow v hv L hL} {K : Set Path} {carried : Finset (Fin n)}
  {x : ℝ → Path} {width : ℝ} {endRow : Bool → Fin n}

private theorem reverse_reverse (y : Path) : reversePath (reversePath y) = y :=
  ContinuousMap.ext fun u => congrArg y (neg_neg u)

/-- Reversal keeps the carried contact sets. -/
theorem carries_orbit_reverse {y : Path} (hy : y ∈ rays v L) {S : Set Point}
    (h : PeriodicTrace.Carries v L (range (timeShift (reversePath y))) S) :
    PeriodicTrace.Carries v L (range (timeShift y)) S := by
  obtain ⟨q, hS, hf, hp, _, ⟨c, rfl⟩, t₀, t₁, t₂, h01, h12, h20, e0, e1, e2⟩ := h
  have hper := PeriodicRay.periodic hy
  have hself : y ∈ range (timeShift y) :=
    ⟨0, ContinuousMap.ext fun u => congrArg y (add_zero u)⟩
  refine ⟨(q.1, q.2.2, q.2.1), ?_, ?_, ?_, y, hself, -(t₀ + c), -(t₂ + c) + L,
    -(t₁ + c) + L, by linarith, by linarith, by linarith, e0, ?_, ?_⟩
  · rw [← hS]
    change convexHull ℝ {q.1, q.2.2, q.2.1} = convexHull ℝ {q.1, q.2.1, q.2.2}
    rw [pair_comm]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    refine ⟨h1, h3, h2, h4, fun i => ?_⟩
    rcases h5 i with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  · rw [← hp]
    simp only [trianglePerimeter, dist_comm]
    ring
  · exact (hper _).trans e2
  · exact (hper _).trans e1

/-- The reverse of a member of a component of rays is in the component of the reverse. -/
private theorem mem_component_reverse {y₀ y : Path}
    (h : y ∈ connectedComponentIn (rays v L) y₀) :
    reversePath y ∈ connectedComponentIn (rays v L) (reversePath y₀) := by
  have h0 : y₀ ∈ rays v L := by
    by_contra h0
    rw [connectedComponentIn_eq_empty h0] at h
    exact h
  have hc : Continuous reversePath :=
    ContinuousMap.continuous_precomp (⟨fun u => -u, continuous_neg⟩ : C(ℝ, ℝ))
  refine (isPreconnected_connectedComponentIn.image _ hc.continuousOn).subset_connectedComponentIn
    ⟨y₀, mem_connectedComponentIn h0, rfl⟩ ?_ ⟨y, h, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact periodicRay_reversePath (connectedComponentIn_subset (rays v L) y₀ hz)

/-- What the interior members of both directed families satisfy. -/
structure OpticalMemberFacts (v : Fin 4 → Point) (L : ℝ) (y : Path) : Prop where
  /-- The image law. -/
  law : FollowsImageLaw v y
  /-- No active edge is visited. -/
  inactive : ∀ t, ¬ ActiveContact v (y t)
  /-- At most two faces are met at a time. -/
  card : ∀ t, (contactFaces v (y t)).card ≤ 2
  /-- There is a chart at every time. -/
  chart : ∀ t, HasChart v (y t)
  /-- The contacts do not fill an interval. -/
  transversal : Transversal v y
  /-- The composite motion over a period reverses the orientation. -/
  odd : ∀ (θ : ℝ) (m : ℕ) (τ : ℕ → ℝ) (e : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point)
    (c : ℕ → Point), Unfolding v (timeShift y θ) L m τ e M c →
      LinearMap.det ((holonomy M m).linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) = -1

/-- The interior members of an optical band, in both directions. -/
theorem OpticalBandData.memberFacts (data : OpticalBandData rows K carried x width endRow)
    (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    (d : Fin 2) {s : ℝ} (hsw : s ∈ Ioo 0 width) :
    OpticalMemberFacts v L (directedFamily x d s) := by
  have hsI := Ioo_subset_Icc_self hsw
  have h0I : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, data.band.width_pos.le⟩
  have hrays : ∀ s ∈ Icc 0 width, x s ∈ rays v L := fun s h =>
    connectedComponentIn_subset (rays v L) (x 0) (data.component s h)
  have hcar : PeriodicTrace.Carries v L (range (timeShift (x 0))) (rows (endRow false)).contact :=
    data.carries false
  have hi := data.optical false
  have hC := data.component s hsI
  have hno := data.interior s hsw
  obtain ⟨law, act, -, card, chart, tr⟩ :=
    opticalMember hs clock census proper hi (hrays 0 h0I) hcar hC hno
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · rw [show directedFamily x 0 s = x s from if_pos rfl]
    exact ⟨law, act, card, chart, tr, (orientation_and_period_of_no_row hs clock census proper hi
      (hrays 0 h0I) hcar data.optical_component hC hno).1⟩
  rw [show directedFamily x 1 s = reversePath (x s) from if_neg one_ne_zero]
  have hr0 : reversePath (x 0) ∈ rays v L := periodicRay_reversePath (hrays 0 h0I)
  have hcar' : PeriodicTrace.Carries v L (range (timeShift (reversePath (x 0))))
      (rows (endRow false)).contact := by
    refine carries_orbit_reverse hr0 ?_
    rwa [reverse_reverse]
  have hopt' : ∀ y ∈ connectedComponentIn (rays v L) (reversePath (x 0)), ∀ j,
      PeriodicTrace.Carries v L (range (timeShift y)) (rows j).contact → OpticalTwoMirror (rows j).row := by
    intro y hy j hj
    have h1 := mem_component_reverse hy
    rw [reverse_reverse] at h1
    have h2 : y ∈ rays v L := connectedComponentIn_subset (rays v L) (reversePath (x 0)) hy
    refine data.optical_component _ h1 j (carries_orbit_reverse
      (periodicRay_reversePath h2) ?_)
    rwa [reverse_reverse]
  have hno' : ∀ j, ¬ PeriodicTrace.Carries v L (range (timeShift (reversePath (x s)))) (rows j).contact :=
    fun j hj => hno j (carries_orbit_reverse (hrays s hsI) hj)
  exact ⟨followsImageLaw_reversePath law, fun t => act (-t), fun t => card (-t),
    fun t => chart (-t), transversal_reversePath tr,
    (orientation_and_period_of_no_row hs clock census proper hi hr0 hcar' hopt'
      (mem_component_reverse hC) hno').1⟩

/-- **The directed band of the data of an optical band.** -/
theorem OpticalBandData.directedBand (data : OpticalBandData rows K carried x width endRow)
    (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i)) :
    DirectedBand v L width (fun d => directedFamily x d) := by
  have facts := fun d s (h : s ∈ Ioo 0 width) =>
    data.memberFacts hs clock census proper d (s := s) h
  have h0 (s : ℝ) : directedFamily x 0 s = x s := if_pos rfl
  refine directedBand_optical data.band.width_pos data.continuous
    (fun s h => connectedComponentIn_subset (rays v L) (x 0) (data.component s h))
    (fun s h => h0 s ▸ (facts 0 s h).law) (fun s h => h0 s ▸ (facts 0 s h).transversal)
    data.full data.injective data.disjoint data.primitive
    (fun d s h => (facts d s h).odd)

end HearingTetrahedra.Wave.RowEvaluation
