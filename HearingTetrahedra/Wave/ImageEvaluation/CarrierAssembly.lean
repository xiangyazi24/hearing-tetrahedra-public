import HearingTetrahedra.Wave.ImageEvaluation.CarrierSplit
import HearingTetrahedra.Wave.ImageEvaluation.ChartExistence
import HearingTetrahedra.Wave.ImageEvaluation.IsolatedCarrier
import HearingTetrahedra.Wave.ImageEvaluation.OrbitIsolation
import HearingTetrahedra.Wave.ImageEvaluation.PrimitivePeriod
import HearingTetrahedra.Wave.ImageEvaluation.SilentCarriers

/-!
# The evaluation of the carriers that trace no least contact set

Such a carrier splits into the rays that follow the image law and the other rays. The rays of the
first kind form finitely many isolated orbits. The rays of the second kind form a compact set with
rapidly decaying trace. Four statements about the rays of these carriers are hypotheses: rays with
the image law are off the faces at a dense set of times, no ray runs along an edge, image orbits
are isolated axes, and the image law is an open condition.
-/

noncomputable section

open Filter Set
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- The image law is a closed condition: near a ray that has charts at all points and does not
follow the image law no ray of the period follows it. -/
def ImageLawClosed : Prop :=
  ∀ (v : Fin 4 → Point) (L : ℝ), ∀ y ∈ rays v L, (∀ t, HasChart v (y t)) →
    ¬ FollowsImageLaw v y → ∃ V : Set Path, IsOpen V ∧ y ∈ V ∧
      ∀ y' ∈ rays v L ∩ V, ¬ FollowsImageLaw v y'

/-- The trace localized near a compact set of rays that do not follow the image law decays
rapidly. -/
def RapidWithoutImages : Prop :=
  ∀ (v : Fin 4 → Point) (L : ℝ) (K : Set Path), AffineIndependent ℝ v → 0 < L →
    ∀ B : DirichletEigenbasis (tetrahedronInterior v),
      (∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) → IsCompact K → K ⊆ rays v L →
      IsCompact (rays v L \ K) → (∀ y ∈ K, ∀ c, timeShift y c ∈ K) →
      (∀ y ∈ K, ∀ t, HasChart v (y t)) → (∀ y ∈ K, OffEdges v y) →
      (∀ y ∈ K, ¬ FollowsImageLaw v y) → ∀ {n : ℕ} (rows : Fin n → Row),
        CarrierEvaluation B L K rows ∅

variable {v : Fin 4 → Point} {L : ℝ} {K : Set Path}

namespace SilentCarrier

/-- The rays of a silent carrier have reflection groups at all points. -/
theorem hasChart (h : SilentCarrier v L K) {y : Path} (hy : y ∈ K) (t : ℝ) : HasChart v (y t) :=
  hasChart_of_not_carries h.independent h.shape h.pos h.le h.carrier h.silent hy t

/-- Time shifts of the rays of a carrier lie in the carrier. -/
theorem shift_mem (h : SilentCarrier v L K) {y : Path} (hy : y ∈ K) (c : ℝ) :
    timeShift y c ∈ K := by
  have hr : ∀ w ∈ rays v L, reversePath w ∈ rays v L := fun w hw =>
    (periodicRayTimeSymmetry v L w hw).2
  obtain ⟨y₀, hy₀, hK⟩ := h.carrier
  have hyr : y ∈ rays v L := carrier_subset h.carrier hy
  have h1 : carrierOf v L y = K := by
    rw [← hK] at hy ⊢
    exact carrierOf_eq_of_mem hy₀ hr hy
  have h2 := carrierOf_shift (y := y) (periodicRayTimeSymmetry v L y hyr).1
    (periodicRayTimeSymmetry v L _ (hr y hyr)).1 c
  rw [← h1, ← h2]
  exact Or.inl (mem_connectedComponentIn ((periodicRayTimeSymmetry v L y hyr).1 c))

/-- **Orbits of image rays.** Every ray of a silent carrier with the image law has a time shift
that is a directed orbit with an isolated itinerary. -/
theorem exists_orbit (h : SilentCarrier v L K) (htrans : ImageRaysTransversal)
    (hband : SilentCarriersWithoutBands) {y : Path} (hy : y ∈ K) (hlaw : FollowsImageLaw v y) :
    ∃ (O : DirectedOrbit v L) (c : ℝ), O.path = timeShift y c ∧
      ∃ (q : ℕ) (a : Fin q → ℝ) (τ : ℕ → ℝ), PlaceData v O.path L a τ ∧
        ∃ I : ImageItinerary O a, I.Adapted ∧ I.Isolated := by
  obtain ⟨c, -, hc⟩ := htrans v L K h y hy hlaw 0 1 one_pos
  have hO := h.shift_mem hy c
  have hOr : PeriodicRay v L (timeShift y c) := carrier_subset h.carrier hO
  have hin : ∀ k, 0 < bary v k (timeShift y c 0) := by
    simpa only [timeShift_apply, zero_add] using hc
  obtain ⟨ρ, d, hρ, hd, hstraight⟩ := exists_straight hOr hin
  let O : DirectedOrbit v L :=
    { path := timeShift y c
      dir := d
      radius := ρ
      mem := hOr
      norm_dir := hd
      radius_pos := hρ
      straight := fun u hu => by simpa only [zero_add] using hstraight u hu
      least := fun u hu => primitive_of_periodicRay h.independent h.shape h.pos h.le hOr hu }
  obtain ⟨q, a, τ, hτ⟩ := exists_placeData hOr (htrans v L K h _ hO (hlaw.timeShift c)) h.pos
    hin
  obtain ⟨I, hI⟩ := PlaceData.exists_itinerary (O := O) hτ h.independent
    (fun t => h.hasChart hO t) (hlaw.timeShift c)
  exact ⟨O, c, rfl, q, a, τ, hτ, I, hI, hband v L K h O hO (hlaw.timeShift c) q a τ hτ I hI⟩

end SilentCarrier

private theorem range_timeShift (y : Path) (c : ℝ) :
    range (timeShift (timeShift y c)) = range (timeShift y) := by
  ext z
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d + c, (timeShift_timeShift y c d).symm⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d - c, by rw [timeShift_timeShift, sub_add_cancel]⟩

private theorem mem_range_of_shift {y y' : Path} {c : ℝ}
    (h : timeShift y' c ∈ range (timeShift y)) : y' ∈ range (timeShift y) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d - c, ?_⟩
  have h1 := congrArg (fun z => timeShift z (-c)) hd
  simp only [timeShift_timeShift, neg_add_cancel] at h1
  rw [sub_eq_neg_add, h1]
  exact ContinuousMap.ext fun u => by rw [timeShift_apply, add_zero]

/-- The rays of a silent carrier that follow the image law form a compact set. -/
theorem SilentCarrier.isCompact_image (closed : ImageLawClosed) (h : SilentCarrier v L K)
    (hK : IsCompact K) :
    IsCompact {y ∈ K | FollowsImageLaw v y} := by
  refine hK.of_isClosed_subset ?_ (sep_subset _ _)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  by_cases hyK : y ∈ K
  · obtain ⟨V, hV, hyV, hno⟩ := closed v L y (carrier_subset h.carrier hyK)
      (h.hasChart hyK) fun hlaw => hy ⟨hyK, hlaw⟩
    exact mem_of_superset (hV.mem_nhds hyV) fun y' hy' hA =>
      hno y' ⟨carrier_subset h.carrier hA.1, hy'⟩ hA.2
  · exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hyK) fun y' hy' hA => hy' hA.1

/-- **The image rays of a silent carrier.** They form finitely many isolated orbits. -/
private theorem exists_image_orbits (closed : ImageLawClosed) (h : SilentCarrier v L K)
    (hK : IsCompact K)
    (htrans : ImageRaysTransversal) (hband : SilentCarriersWithoutBands) :
    ∃ (S : Finset (Set Path)) (O : S → DirectedOrbit v L),
      (∀ α, range (timeShift (O α).path) = α.1) ∧
      {y ∈ K | FollowsImageLaw v y} = ⋃ α, range (timeShift (O α).path) ∧
      ∀ α, ∃ (q : ℕ) (a : Fin q → ℝ) (τ : ℕ → ℝ), PlaceData v (O α).path L a τ ∧
        ∃ I : ImageItinerary (O α) a, I.Isolated := by
  classical
  let A : Set Path := {y ∈ K | FollowsImageLaw v y}
  have hopen (y) (hy : y ∈ A) : {y' | y' ∈ A → y' ∈ range (timeShift y)} ∈ 𝓝 y := by
    obtain ⟨O, c, hO, q, a, τ, hτ, I, hI, hiso⟩ := h.exists_orbit htrans hband hy.1 hy.2
    have h1 := eventually_mem_shifts h.pos hτ I hI hiso
    have h2 : Tendsto (fun y' => timeShift y' c) (𝓝 y) (𝓝 O.path) := by
      rw [hO]
      exact (ContinuousMap.continuous_precomp (⟨fun u : ℝ => u + c, by fun_prop⟩ :
        C(ℝ, ℝ))).tendsto y
    filter_upwards [h2.eventually h1] with y' h3 hy'
    have h4 := h3 (carrier_subset h.carrier (h.shift_mem hy'.1 c)) (hy'.2.timeShift c)
    rw [hO, range_timeShift] at h4
    exact mem_range_of_shift h4
  obtain ⟨t, htA, hcov⟩ := (h.isCompact_image closed hK).elim_nhds_subcover _ hopen
  let S : Finset (Set Path) := t.image fun y => range (timeShift y)
  have hS (α : S) : ∃ y ∈ A, range (timeShift y) = α.1 := by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp α.2
    exact ⟨y, htA y hy, he⟩
  choose y hyA hy using hS
  choose O c hO q a τ hτ I _ hiso using fun α =>
    h.exists_orbit htrans hband (hyA α).1 (hyA α).2
  have hrange (α) : range (timeShift (O α).path) = α.1 := by
    rw [hO, range_timeShift, hy]
  refine ⟨S, O, hrange, ?_, fun α => ⟨q α, a α, τ α, hτ α, I α, hiso α⟩⟩
  refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun α => ?_)
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcov hz)
    refine mem_iUnion.mpr ⟨⟨range (timeShift x), Finset.mem_image_of_mem _ hx⟩, ?_⟩
    rw [hrange]
    exact hzx hz
  · rw [hrange, ← hy]
    rintro _ ⟨d, rfl⟩
    exact ⟨h.shift_mem (hyA α).1 d, (hyA α).2.timeShift d⟩

/-- **The evaluation of the silent carriers.** The trace localized near a carrier that traces no
least contact set has no circle integral, if in these carriers the rays with the image law are
transversal, no ray runs along an edge, there are no bands, and the image law is an open and closed
condition, and if rays without the image law have rapidly decaying traces. -/
theorem imageEvaluation_of_silent (htrans : ImageRaysTransversal) (hedge : SilentRaysOffEdges)
    (hband : SilentCarriersWithoutBands) (hopen : ImageLawOpen) (closed : ImageLawClosed)
    (rapid : RapidWithoutImages) (carriersFinite : FiniteCarriers)
    (forbidden : ForbiddenTrace) (isolation : PeriodIsolation) : ImageEvaluation := by
  intro v hv hs B L hL hle K hK hnot
  have h : SilentCarrier v L K := ⟨hv, hs, hL, hle, hK, hnot⟩
  obtain ⟨hfin, hdis, hcomp⟩ := carriersFinite v hv hs L hL hle
  have hKc := hcomp K hK
  have hKr : K ⊆ rays v L := carrier_subset hK
  have hiso := isolation v hv hs L hL hle
  let A : Set Path := {y ∈ K | FollowsImageLaw v y}
  let N : Set Path := {y ∈ K | ¬ FollowsImageLaw v y}
  have hA : IsCompact A := h.isCompact_image closed hKc
  have hN : IsCompact N := by
    refine hKc.of_isClosed_subset ?_ (sep_subset _ _)
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases hyK : y ∈ K
    · have h1 : FollowsImageLaw v y := by
        by_contra hno
        exact hy ⟨hyK, hno⟩
      filter_upwards [hopen v L K h y hyK h1] with y' h2 h3
      exact h3.2 (h2 h3.1)
    · exact mem_of_superset (hKc.isClosed.isOpen_compl.mem_nhds hyK) fun y' hy' h2 => hy' h2.1
  have hrest : IsCompact (rays v L \ K) := by
    have h1 : rays v L \ K = ⋃ K' ∈ carriers v L \ {K}, K' := by
      ext y
      simp only [Set.mem_sdiff, mem_iUnion, mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨hy, hyK⟩
        obtain ⟨K', hK', hyK'⟩ := exists_carrier hy
        exact ⟨K', ⟨hK', fun he => hyK (he ▸ hyK')⟩, hyK'⟩
      · rintro ⟨K', ⟨hK', hne⟩, hyK'⟩
        exact ⟨carrier_subset hK' hyK', disjoint_left.mp (hdis hK' hK hne) hyK'⟩
    rw [h1]
    exact (hfin.subset sdiff_subset).isCompact_biUnion fun K' hK' => hcomp K' hK'.1
  have hunion : A ∪ N = K := by
    ext y
    exact ⟨fun hy => hy.elim (fun h1 => h1.1) fun h1 => h1.1, fun hy =>
      (em (FollowsImageLaw v y)).imp (fun h1 => ⟨hy, h1⟩) fun h1 => ⟨hy, h1⟩⟩
  have hrA : IsCompact (rays v L \ A) := by
    have h1 : rays v L \ A = (rays v L \ K) ∪ N := by
      ext y
      constructor
      · rintro ⟨hy, h2⟩
        by_cases hyK : y ∈ K
        · exact Or.inr ⟨hyK, fun h3 => h2 ⟨hyK, h3⟩⟩
        · exact Or.inl ⟨hy, hyK⟩
      · rintro (⟨hy, h2⟩ | ⟨hy, h2⟩)
        · exact ⟨hy, fun h3 => h2 h3.1⟩
        · exact ⟨hKr hy, fun h3 => h2 h3.2⟩
    rw [h1]
    exact hrest.union hN
  have hrN : IsCompact (rays v L \ N) := by
    have h1 : rays v L \ N = (rays v L \ K) ∪ A := by
      ext y
      constructor
      · rintro ⟨hy, h2⟩
        by_cases hyK : y ∈ K
        · exact Or.inr ⟨hyK, by_contra fun h3 => h2 ⟨hyK, h3⟩⟩
        · exact Or.inl ⟨hy, hyK⟩
      · rintro (⟨hy, h2⟩ | ⟨hy, h2⟩)
        · exact ⟨hy, fun h3 => h2 h3.1⟩
        · exact ⟨hKr hy, fun h3 => h3.2 h2⟩
    rw [h1]
    exact hrest.union hA
  have e₂ : CarrierEvaluation B L N (fun i : Fin 0 => i.elim0) ∅ := by
    refine rapid v L N hv hL B hiso hN
      ((sep_subset _ _).trans hKr) hrN (fun y hy c => ⟨h.shift_mem hy.1 c, fun h1 => ?_⟩)
      (fun y hy => h.hasChart hy.1) (fun y hy => hedge v L K h y hy.1) (fun y hy => hy.2) _
    have h2 := h1.timeShift (-c)
    rw [timeShift_timeShift, neg_add_cancel, show timeShift y 0 = y from
      ContinuousMap.ext fun u => by rw [timeShift_apply, add_zero]] at h2
    exact hy.2 h2
  have e₁ : CarrierEvaluation B L A (fun i : Fin 0 => i.elim0) ∅ := by
    obtain ⟨S, O, hrange, hcov, hdata⟩ := exists_image_orbits closed h hKc htrans hband
    choose q a τ hτ I hI using hdata
    have hO : OrbitCover A O :=
      { eq := hcov
        disjoint := fun α β hne c he => hne (Subtype.ext (by
          rw [← hrange α, ← hrange β, ← he, range_timeShift]))
        rest := hrA
        shift := fun y hy c => (periodicRayTimeSymmetry v L y hy).1 c }
    exact carrierEvaluation_of_itineraries hO forbidden hv B hL hiso (fun α => (hτ α).pos)
      (fun α => (hτ α).sum_lt)
      (fun α y hy h0 hl => (hτ α).eq_of_places (O α).mem hL hy h0 hl)
      (fun α => Or.inl ⟨I α, hI α⟩) _
  rw [← hunion]
  exact carrierEvaluation_union hL B hA hN ((sep_subset _ _).trans hKr)
    ((sep_subset _ _).trans hKr) (disjoint_left.mpr fun y h1 h2 => h2.2 h1.2) e₁ e₂

end HearingTetrahedra.Wave.ImageEvaluation
