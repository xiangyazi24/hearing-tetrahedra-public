import HearingTetrahedra.Wave.OrbitCover.OpticalBandCharts
import HearingTetrahedra.Wave.OrbitCover.KindCensus
import HearingTetrahedra.Wave.OrbitCover.AltitudeCensus
import HearingTetrahedra.Wave.OrbitCover.RetracedCover
import HearingTetrahedra.Wave.RowEvaluation.RetracedCarrier

/-! # The rows on an optical carrier are optical

A carrier which traces an optical two-mirror row traces no row of another kind: the censuses of
the regular two-mirror, planar, altitude and retraced carriers exclude an optical row. -/

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ} {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ}
  {rows : Fin n → PhysicalRow v hv L hL}

private theorem not_regular_of_optical {r : Row} (h : OpticalTwoMirror r)
    (h' : RegularTwoMirror r) : False := by
  obtain ⟨o, k, f, hs⟩ := r
  cases f <;> simp [OpticalTwoMirror, RegularTwoMirror, Frozen.isRegular, Frozen.isPole] at h h'

private theorem carries_mono {K K' : Set Path} {S : Set Point} (h : K ⊆ K')
    (hc : Carries v L K S) : Carries v L K' S := by
  obtain ⟨q, h1, h2, h3, y, hy, h4⟩ := hc
  exact ⟨q, h1, h2, h3, y, h hy, h4⟩

/-- **The rows on an optical carrier are optical.** -/
theorem optical_of_carried_on_carrier (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {K : Set Path} (hK : K ∈ carriers v L) {i j : Fin n} (hi : OpticalTwoMirror (rows i).row)
    (hKi : Carries v L K (rows i).contact) (hKj : Carries v L K (rows j).contact) :
    OpticalTwoMirror (rows j).row := by
  classical
  set carried : Finset (Fin n) :=
    Finset.univ.filter fun k => Carries v L K (rows k).contact with hc
  have hcarried (k : Fin n) : k ∈ carried ↔ Carries v L K (rows k).contact := by simp [hc]
  have hmi := (hcarried i).mpr hKi
  have hmj := (hcarried j).mpr hKj
  rcases row_kind (rows j).row with hj | hj | hj | hj | hj
  · obtain ⟨a, ha, hreg, -⟩ :=
      regularCensus hv hs hL clock rows census hK carried hcarried ⟨j, hmj, hj⟩
    rw [ha, Finset.mem_singleton] at hmi
    subst hmi
    exact (not_regular_of_optical hi hreg).elim
  · exact hj
  · obtain ⟨d, e, e', φ, c, ε, F⟩ := exists_retracedFeet (rows j) hj
    have hP := F.perpendicular
    have hseg := hP.contactSet_eq (rows j).cycle_contact (rows j).cycle_feasible
      (rows j).cycle_clock
    have hsub := carrier_subset hK
    have hcover := retracedOrbitCover v hv hs L hL clock n rows census j hj K hK hKj
    obtain ⟨y, hyK, hy, hrange⟩ := F.exists_runs hsub hcover (hseg ▸ hKj) 0
    have h1 := F.carries_unique hsub hy hrange hyK hKi
    have h2 : i = j :=
      census.injOn (mem_univ i) (mem_univ j) (h1.trans hseg.symm)
    subst h2
    have h3 : (rows i).row.fixed.isPole := hi.2
    have h4 : (rows i).row.fixed.isRegular := hj.2
    revert h3 h4
    cases (rows i).row.fixed <;> simp [Frozen.isRegular, Frozen.isPole]
  · obtain ⟨a, ha, hpl, -⟩ :=
      planarCensus hv hs hL clock rows census hK carried hcarried ⟨j, hmj, hj⟩
    rw [ha, Finset.mem_singleton] at hmi
    subst hmi
    exact (hpl.2.1 hi.1).elim
  · obtain ⟨C, -, h⟩ :=
      altitudeCensus hv hs hL clock rows census proper hK carried hcarried ⟨j, hmj, hj⟩
    have apex {a : Fin n} (ha : (rows a).row.owner = .apex) (e : i = a) : False := by
      have h1 := hi.1
      rw [e, ha] at h1
      cases h1
    have tied {a : Fin n} (ha : TiedPerpendicular (rows a).row) (e : i = a) : False := by
      have h1 := hi.1
      rw [e] at h1
      rcases ha.1 with h2 | h2 <;> rw [h2] at h1 <;> cases h1
    refine False.elim ?_
    rcases h with ⟨-, a, ha, h1⟩ | ⟨-, a, t, -, ha, h1, h2⟩ |
      ⟨-, ⟨a, t, u, -, -, -, ha, h1, h2, h3⟩ | ⟨t, u, -, ha, h2, h3⟩⟩
    · rw [ha, Finset.mem_singleton] at hmi
      exact apex h1 hmi
    · rw [ha, Finset.mem_insert, Finset.mem_singleton] at hmi
      exact hmi.elim (apex h1) (tied h2)
    · rw [ha, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmi
      rcases hmi with h | h | h
      exacts [apex h1 h, tied h2 h, tied h3 h]
    · rw [ha, Finset.mem_insert, Finset.mem_singleton] at hmi
      exact hmi.elim (tied h2) (tied h3)

/-- The facts on the members which carry no row: the holonomy reverses orientation and the
period is primitive. -/
def OpticalInteriorFacts : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ i, OpticalTwoMirror (rows i).row →
          ∀ y₀ ∈ rays v L, Carries v L (range (timeShift y₀)) (rows i).contact →
            ∀ y ∈ connectedComponentIn (rays v L) y₀,
              (∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact) →
                (∀ (s : ℝ) (m : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point)
                  (c : ℕ → Point), Unfolding v (timeShift y s) L m τ d M c →
                  LinearMap.det ((holonomy M m).linearIsometryEquiv.toLinearEquiv :
                    Point →ₗ[ℝ] Point) = -1) ∧
                ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L

/-- A row traced by a member of the component of a ray on an optical row is optical. -/
theorem optical_of_member (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i j : Fin n} (hi : OpticalTwoMirror (rows i).row) {y₀ : Path} (hy₀ : y₀ ∈ rays v L)
    (hcar : Carries v L (range (timeShift y₀)) (rows i).contact) {y : Path}
    (hy : y ∈ connectedComponentIn (rays v L) y₀)
    (hj : Carries v L (range (timeShift y)) (rows j).contact) :
    OpticalTwoMirror (rows j).row := by
  have hK : carrierOf v L y₀ ∈ carriers v L := ⟨y₀, hy₀, rfl⟩
  refine optical_of_carried_on_carrier hs clock census proper hK hi (carries_mono ?_ hcar)
    (carries_mono ?_ hj)
  · rintro _ ⟨c, rfl⟩
    exact Or.inl (mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath hy₀ d) c)
  · rintro _ ⟨c, rfl⟩
    have hray : PeriodicRay v L y := connectedComponentIn_subset (rays v L) y₀ hy
    refine Or.inl ?_
    rw [connectedComponentIn_eq hy]
    exact mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath hray d) c

theorem opticalMemberFacts_of_interiorFacts (h : OpticalInteriorFacts) : OpticalMemberFacts := by
  intro v hv hs L hL clock n rows census proper i hi y₀ hy₀ hcar y hy
  exact ⟨fun j hj => optical_of_member hs clock census proper hi hy₀ hcar hy hj,
    h v hv hs L hL clock n rows census proper i hi y₀ hy₀ hcar y hy⟩

theorem opticalLocalCharts_of_interiorFacts (h : OpticalInteriorFacts) : OpticalLocalCharts :=
  opticalLocalCharts_of_memberFacts (opticalMemberFacts_of_interiorFacts h)

end HearingTetrahedra.Wave.OrbitCover
