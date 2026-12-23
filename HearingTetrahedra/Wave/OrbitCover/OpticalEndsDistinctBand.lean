import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinct
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctMembers

/-!
# The two ends of an optical band trace different rows

Let the component of a ray that traces a two-mirror row with an optical frozen angle consist of the
orbits of an arc of rays that starts at this ray, different parameters giving different orbits. Then
the arc and the arc of the reversed rays have no orbit in common, and a row traced at the other end
of the arc is a different row.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L} {n : ℕ}
  {rows : Fin n → PhysicalRow v hv L hL}

private theorem shift_symm {y z : Path} (h : z ∈ range (timeShift y)) :
    y ∈ range (timeShift z) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨-a, ContinuousMap.ext fun u => ?_⟩
  change y (u + -a + a) = y u
  rw [neg_add_cancel_right]

private theorem shift_trans {x y z : Path} (h : z ∈ range (timeShift y))
    (h' : y ∈ range (timeShift x)) : z ∈ range (timeShift x) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, ContinuousMap.ext fun u => congrArg x (add_assoc u a b).symm⟩

private theorem carries_subset {K K' : Set Path} {S : Set Point} (h : K ⊆ K')
    (hc : Carries v L K S) : Carries v L K' S := by
  obtain ⟨q, h1, h2, h3, y, hy, h4⟩ := hc
  exact ⟨q, h1, h2, h3, y, h hy, h4⟩

/-- A ray of an optical carrier that traces a row and is a time shift of its reverse traces a
retraced or planar row, and the carrier consists of its time shifts. -/
theorem carrier_eq_of_selfReverse (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i j : Fin n} (hi : OpticalTwoMirror (rows i).row) {K : Set Path} (hK : K ∈ carriers v L)
    (hcar : Carries v L K (rows i).contact) {y : Path} (hy : y ∈ K)
    (hjK : Carries v L K (rows j).contact)
    (hj : Carries v L (range (timeShift y)) (rows j).contact)
    (hrev : reversePath y ∈ range (timeShift y)) : K ⊆ range (timeShift y) := by
  have hray := carrier_subset hK hy
  have hsub : range (timeShift (reversePath y)) ⊆ range (timeShift y) := by
    intro z hz
    exact shift_trans hz hrev
  have hc3 (h : (rows j).row.owner = .c3) : False := by
    obtain ⟨P, Q, κ, T⟩ := leastTriangle_of_row (rows j) h
    exact T.reverse_notMem_orbit (mem_visitors_of_carries (rows j) T hray hj) hrev
  rcases row_kind (rows j).row with h | h | h | h | h
  · exact (hc3 h.1).elim
  · exact (hc3 h.1).elim
  · exact (retracedOrbitCover v hv hs L hL clock n rows census j h K hK hjK y hy).subset
  · exact (RowEvaluation.planarOrbitCover v hv hs L hL clock n rows census j h K hK hjK y hy).subset.trans
      (union_subset Subset.rfl hsub)
  · obtain ⟨A, G, hA, hKG, -⟩ := altitude_carrier hv hs hL clock (rows j) (proper j) h hK hjK
    exact absurd hcar (not_optical_of_altitudeFamily hA hKG (rows i) hi)

/-- **An optical band and its reverse are disjoint, and its ends trace different rows.** Let the
component of the ray `x 0`, which traces the two-mirror row `i` with an optical frozen angle,
consist of the orbits of the rays `x s` with `0 ≤ s ≤ w`, all different. Then no reversed ray of the
band is a time shift of a ray of the band, and the row `i` is not traced by the ray `x w`. -/
theorem opticalBand_disjoint_reverse (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i : Fin n} (hi : OpticalTwoMirror (rows i).row) {w : ℝ} (hw : 0 < w) {x : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 w)) (hrays : ∀ s ∈ Icc 0 w, x s ∈ rays v L)
    (hinj : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t)
    (hcomp : ∀ z ∈ connectedComponentIn (rays v L) (x 0), ∃ t ∈ Icc 0 w,
      z ∈ range (timeShift (x t)))
    (hcar : Carries v L (range (timeShift (x 0))) (rows i).contact) :
    (∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, reversePath (x s) ∉ range (timeShift (x t))) ∧
      ∀ j, Carries v L (range (timeShift (x w))) (rows j).contact → j ≠ i := by
  have h0I : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have hwI : w ∈ Icc 0 w := ⟨hw.le, le_rfl⟩
  have hK : carrierOf v L (x 0) ∈ carriers v L := ⟨x 0, hrays 0 h0I, rfl⟩
  have hxC : ∀ s ∈ Icc 0 w, x s ∈ connectedComponentIn (rays v L) (x 0) := fun s hs =>
    (isPreconnected_Icc.image x hx).subset_connectedComponentIn ⟨0, h0I, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hrays u hu) ⟨s, hs, rfl⟩
  have horbit : ∀ s ∈ Icc 0 w, range (timeShift (x s)) ⊆ carrierOf v L (x 0) := by
    rintro s hs _ ⟨c, rfl⟩
    refine Or.inl ?_
    rw [connectedComponentIn_eq (hxC s hs)]
    exact mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath (hrays s hs) d) c
  have hKcar := carries_subset (horbit 0 h0I) hcar
  obtain ⟨P, Q, κ, T⟩ := leastTriangle_of_row (rows i) hi.1
  have hV := mem_visitors_of_carries (rows i) T (hrays 0 h0I) hcar
  have hdis : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, reversePath (x s) ∉ range (timeShift (x t)) := by
    refine reverse_not_mem_band hv hs hL clock.ge hw hx hrays hinj hcomp (fun s hsw hrev => ?_)
      (T.reverse_notMem_orbit hV)
    have hsI := Ioo_subset_Icc_self hsw
    obtain ⟨h1, h2, -, h3, -, h4⟩ := opticalMember hs clock census proper hi (hrays 0 h0I) hcar
      (hxC s hsI) fun j hj => by
        have h1 := carrier_eq_of_selfReverse hs clock census proper hi hK hKcar
          (Or.inl (hxC s hsI)) (carries_subset (horbit s hsI) hj) hj hrev
        exact hsw.1.ne' (hinj s hsI 0 h0I (h1 (Or.inl (hxC 0 h0I))))
    obtain ⟨t, -, ht⟩ := h4 0 1 one_pos
    exact ⟨h1, h2, h3, t, ht⟩
  refine ⟨hdis, ?_⟩
  intro j hj hji
  rw [hji] at hj
  have hVw := mem_visitors_of_carries (rows i) T (hrays w hwI) hj
  rw [T.visitors_eq hV] at hVw
  rcases hVw with h | h
  · exact hw.ne (hinj 0 h0I w hwI h)
  · exact hdis 0 h0I w hwI (shift_symm h)

/-- **The rows and the orbits of an optical carrier.** A carrier that traces the two-mirror row `i`
with an optical frozen angle traces exactly one more row `j`, of the same kind. The carrier consists
of the orbits of an arc of rays, from a ray that traces `i` to a ray that traces `j`, and of the
orbits of the reversed rays; all these orbits are different. -/
theorem opticalCensus (cover : RowEvaluation.OpticalBandCover) (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {K : Set Path} (hK : K ∈ carriers v L) (carried : Finset (Fin n))
    (hcarried : ∀ i, i ∈ carried ↔ Carries v L K (rows i).contact) {i : Fin n}
    (hi : OpticalTwoMirror (rows i).row) (hmem : i ∈ carried) :
    ∃ (j : Fin n) (w : ℝ) (x : ℝ → Path), j ≠ i ∧ carried = {i, j} ∧
      OpticalTwoMirror (rows j).row ∧ 0 < w ∧ ContinuousOn x (Icc 0 w) ∧
      (∀ s ∈ Icc 0 w, x s ∈ rays v L) ∧
      K = (⋃ s ∈ Icc 0 w, range (timeShift (x s)) ∪ range (timeShift (reversePath (x s)))) ∧
      (∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t) ∧
      (∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, reversePath (x s) ∉ range (timeShift (x t))) ∧
      Carries v L (range (timeShift (x 0))) (rows i).contact ∧
      Carries v L (range (timeShift (x w))) (rows j).contact := by
  obtain ⟨w, x, hw, hx, hKeq, hinj, hcomp, h0, hall, j, hj, hwj⟩ :=
    cover v hv hs L hL clock n rows census proper i hi K hK ((hcarried i).mp hmem)
  have hsubK : ∀ s ∈ Icc 0 w, range (timeShift (x s)) ⊆ K := by
    intro s hsI z hz
    rw [hKeq]
    exact mem_iUnion₂.mpr ⟨s, hsI, Or.inl hz⟩
  have hrays : ∀ s ∈ Icc 0 w, x s ∈ rays v L := fun s hsI =>
    carrier_subset hK (hsubK s hsI ⟨0, ContinuousMap.ext fun u => congrArg (x s) (add_zero u)⟩)
  have hwI : w ∈ Icc 0 w := ⟨hw.le, le_rfl⟩
  obtain ⟨hdis, hne⟩ := opticalBand_disjoint_reverse hs clock census proper hi hw hx hrays hinj
    hcomp h0
  refine ⟨j, w, x, hne j hwj, ?_, hj, hw, hx, hrays, hKeq, hinj, hdis, h0, hwj⟩
  ext k
  rw [hcarried, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    rcases hall k hk with h | ⟨-, h⟩
    · exact Or.inl h
    · right
      exact census.injOn (mem_univ k) (mem_univ j)
        (contact_eq_of_carries (rows j) hj.1 (hrays w hwI) hwj h)
  · rintro (rfl | rfl)
    · exact (hcarried _).mp hmem
    · exact carries_subset (hsubK w hwI) hwj

end HearingTetrahedra.Wave.OrbitCover
