import HearingTetrahedra.Wave.ImageEvaluation.ImageLawTurns
import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyCells
import HearingTetrahedra.Wave.OrbitCover.AltitudeCensus
import HearingTetrahedra.Wave.OrbitCover.KindCensus
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctInterior
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctRow
import HearingTetrahedra.Wave.OrbitCover.RetracedCover

/-!
# The members of an optical carrier

Let a carrier trace a two-mirror row with an optical frozen angle. No ray of the carrier visits a
vertex, since the carrier of a ray through a vertex is the family of a product altitude, whose rows
are apex rows and tied perpendiculars. In the component of a ray that traces the row, the rays that
follow the image law or meet an active edge form an open and closed set. Hence every ray of the
component that traces no row follows the image law, meets no active edge and no vertex, and is off
all faces at a dense set of times.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L} {n : ℕ}
  {rows : Fin n → PhysicalRow v hv L hL}

/-- An altitude family traces no two-mirror row with an optical frozen angle. -/
theorem not_optical_of_altitudeFamily {A : MinimumAltitudeChart v}
    {G : ProductGeometry A.vertices} (hA : A.scale * L = 2) {K : Set Path}
    (hKG : K = altitudeFamily A G) (R : PhysicalRow v hv L hL) (hR : OpticalTwoMirror R.row) :
    ¬ Carries v L K R.contact := by
  intro hcar
  obtain ⟨r, hr, hS⟩ := onSegment_of_carries A G hv hKG hcar
  obtain ⟨h1, h2⟩ := row_of_onSegment A G R hA hr hS
  have howner : R.row.owner = .c3 := hR.1
  by_cases h0 : r = 0
  · rw [h1 h0] at howner
    exact absurd howner (by simp)
  · rcases (h2 h0).1 with h | h <;> rw [h] at howner <;> exact absurd howner (by simp)

/-- **No vertices.** The rays of a carrier that traces a two-mirror row with an optical frozen
angle visit no vertex. -/
theorem not_vertex_of_optical (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    {K : Set Path} (hK : K ∈ carriers v L) (R : PhysicalRow v hv L hL)
    (hR : OpticalTwoMirror R.row) (hcar : Carries v L K R.contact) {y : Path} (hy : y ∈ K)
    (t : ℝ) (j : Face) : y t ≠ v j := by
  intro ht
  have hray : y ∈ rays v L := carrier_subset hK hy
  obtain ⟨-, hclock⟩ := productVertex_and_period_eq_of_le_firstActive hv hs hL clock.ge hray
    ⟨t, ht⟩
  obtain ⟨A, hA0, hA, ⟨G⟩⟩ := exists_chart hv hs clock hclock
  obtain ⟨c, h1⟩ := ProductChart.mem_of_vertex G (chart_rayLaws A hv hL hA hray) (t := A.scale * t) (by
    rw [scalePath_apply, mul_div_cancel_left₀ _ A.scale_pos.ne', ht, ← hA0]
    rfl)
  exact not_optical_of_altitudeFamily hA
    (carrier_eq_altitudeFamily hv hL hA hK hy ⟨c, 0, Or.inl rfl, h1⟩) R hR hcar

/-- A path that visits no vertex lies on at most two faces at a time. -/
theorem card_contactFaces_le_two (hv : AffineIndependent ℝ v) {x : Point}
    (hx : ∀ j, x ≠ v j) : (contactFaces v x).card ≤ 2 := by
  by_contra! h
  obtain ⟨m, hm⟩ := exists_vertex_of_three_le_card hv h
  exact hx m hm

private theorem carries_mono {K K' : Set Path} {S : Set Point} (h : K ⊆ K')
    (hc : Carries v L K S) : Carries v L K' S := by
  obtain ⟨q, h1, h2, h3, y, hy, h4⟩ := hc
  exact ⟨q, h1, h2, h3, y, h hy, h4⟩

/-- A set of paths that traces a contact set contains a path that meets an active edge. -/
private theorem exists_active_of_carries {K : Set Path} {S : Set Point} (hc : Carries v L K S) :
    ∃ y ∈ K, ∃ t, ActiveContact v (y t) := by
  obtain ⟨q, -, hf, -, y, hy, t₀, -, -, -, -, -, h0, -, -⟩ := hc
  exact ⟨y, hy, t₀, h0 ▸ hf.2.2.2.1⟩

/-- If all paths of a set are time shifts of a path and of its reverse, and one of them meets an
active edge, then the path meets an active edge. -/
private theorem active_of_cover {K : Set Path} {z : Path}
    (hK : K ⊆ range (timeShift z) ∪ range (timeShift (reversePath z)))
    (hact : ∃ y ∈ K, ∃ t, ActiveContact v (y t)) : ∃ t, ActiveContact v (z t) := by
  obtain ⟨y, hy, t, ht⟩ := hact
  rcases hK hy with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨t + c, ht⟩
  · exact ⟨-(t + c), ht⟩

/-- A ray that meets an active edge traces a row of the census. -/
theorem exists_row_of_active (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) {y : Path} (hy : y ∈ rays v L) {t : ℝ}
    (ht : ActiveContact v (y t)) : ∃ j, Carries v L (range (timeShift y)) (rows j).contact := by
  obtain ⟨S, hS, hc⟩ := exists_carried_of_activeContact hv hL clock.ge
    (K := range (timeShift y)) ⟨0, ContinuousMap.ext fun u => congrArg y (add_zero u)⟩ hy
    (lipschitz_of_periodicRay hy) (exists_mem_faces_of_periodicRay hv hL hy) ht
  obtain ⟨j, -, hj⟩ := census.surjOn hS
  exact ⟨j, by rwa [show (rows j).contact = S from hj]⟩

private theorem isOpen_of_eventually {C : Set Path} {p : Path → Prop}
    (h : ∀ y ∈ C, p y → ∀ᶠ z in 𝓝 y, z ∈ C → p z) : IsOpen {z : C | p z.1} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h1 := (continuous_subtype_val.tendsto y).eventually (h y.1 y.2 hy)
  filter_upwards [h1] with z hz using hz z.2

/-- **The members of an optical carrier.** In the component of a ray that traces a two-mirror row
with an optical frozen angle, every ray that meets no active edge follows the image law. -/
theorem followsImageLaw_of_optical (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i : Fin n} (hi : OpticalTwoMirror (rows i).row) {y₀ : Path} (hy₀ : y₀ ∈ rays v L)
    (hcar : Carries v L (range (timeShift y₀)) (rows i).contact) {y : Path}
    (hy : y ∈ connectedComponentIn (rays v L) y₀) (hact : ∀ t, ¬ ActiveContact v (y t)) :
    FollowsImageLaw v y := by
  set C := connectedComponentIn (rays v L) y₀ with hC
  set K := carrierOf v L y₀ with hKdef
  have hK : K ∈ carriers v L := ⟨y₀, hy₀, rfl⟩
  have hCK : C ⊆ K := subset_union_left
  have hCR : C ⊆ rays v L := connectedComponentIn_subset _ _
  have hy₀C : y₀ ∈ C := mem_connectedComponentIn hy₀
  have horbit : range (timeShift y₀) ⊆ C := by
    rintro _ ⟨c, rfl⟩
    exact mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath hy₀ d) c
  have hKcar : Carries v L K (rows i).contact := carries_mono (horbit.trans hCK) hcar
  have hnov (z : Path) (hz : z ∈ C) (t : ℝ) (j : Face) : z t ≠ v j :=
    not_vertex_of_optical hs clock hK (rows i) hi hKcar (hCK hz) t j
  have hcard (z : Path) (hz : z ∈ C) (t : ℝ) : (contactFaces v (z t)).card ≤ 2 :=
    card_contactFaces_le_two hv (hnov z hz t)
  let p : Path → Prop := fun z => FollowsImageLaw v z ∨ ∃ t, ActiveContact v (z t)
  -- the good rays form an open set
  have hopen : ∀ z ∈ C, p z → ∀ᶠ z' in 𝓝 z, z' ∈ C → p z' := by
    intro z hz hpz
    by_cases hza : ∃ t, ActiveContact v (z t)
    · obtain ⟨t, ht⟩ := hza
      obtain ⟨j, hj⟩ := exists_row_of_active clock census (hCR hz) ht
      have hjK : Carries v L K (rows j).contact := by
        refine carries_mono (Subset.trans ?_ hCK) hj
        rintro _ ⟨c, rfl⟩
        rw [hC, connectedComponentIn_eq hz]
        exact mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath (hCR hz) d) c
      have hactK := exists_active_of_carries hjK
      rcases row_kind (rows j).row with h | h | h | h | h
      · refine Eventually.of_forall fun z' hz' => Or.inr (active_of_cover ?_ hactK)
        exact (twoMirrorOrbitCover v hv hs L hL clock n rows census j h K hK hjK z'
          (hCK hz')).subset
      · obtain ⟨P, Q, κ, T⟩ := leastTriangle_of_row (rows j) h.1
        filter_upwards [T.eventually_followsImageLaw
          (mem_visitors_of_carries (rows j) T (hCR hz) hj)] with z' h1 hz'
        by_cases h2 : ∃ t, ActiveContact v (z' t)
        · exact Or.inr h2
        · exact Or.inl (h1 (hCR hz') (not_exists.mp h2))
      · refine Eventually.of_forall fun z' hz' => Or.inr (active_of_cover ?_ hactK)
        exact (retracedOrbitCover v hv hs L hL clock n rows census j h K hK hjK z'
          (hCK hz')).subset.trans subset_union_left
      · refine Eventually.of_forall fun z' hz' => Or.inr (active_of_cover ?_ hactK)
        exact (RowEvaluation.planarOrbitCover v hv hs L hL clock n rows census j h K hK hjK z'
          (hCK hz')).subset
      · obtain ⟨A, G, hA, hKG, -⟩ := altitude_carrier hv hs hL clock (rows j) (proper j) h hK hjK
        exact absurd hKcar (not_optical_of_altitudeFamily hA hKG (rows i) hi)
    · have hlaw : FollowsImageLaw v z := hpz.resolve_right hza
      filter_upwards [eventually_followsImageLaw_of_no_vertex hv hs hL clock.ge hlaw
        (hcard z hz)] with z' h1 hz'
      exact Or.inl (h1 (hCR hz'))
  -- the other rays form an open set
  have hopen' : ∀ z ∈ C, ¬ p z → ∀ᶠ z' in 𝓝 z, z' ∈ C → ¬ p z' := by
    intro z hz hpz
    obtain ⟨h1, h2⟩ := not_or.mp hpz
    have hza := not_exists.mp h2
    have hchart (t : ℝ) : HasChart v (z t) :=
      hasChart_of_not_active hv (hza t) fun j hj => absurd hj (hnov z hz t j)
    obtain ⟨V, hV, hzV, hno⟩ := imageLawClosed v L z (hCR hz) hchart h1
    filter_upwards [hV.mem_nhds hzV, eventually_contactFaces_subset (v := v) hL z] with z' h3 h4 hz'
    refine not_or.mpr ⟨hno z' ⟨hCR hz', h3⟩, ?_⟩
    rintro ⟨t, a, b, hab, ha, hb⟩
    obtain ⟨s, hsub⟩ := h4 (PeriodicRay.periodic (hCR hz')) t
    have key {m : Face} (hm : m ∈ faces v (z' t)) : m ∈ faces v (z s) := by
      have h5 : m ∈ contactFaces v (z s) := hsub (by
        simpa [contactFaces] using mem_faces.mp hm)
      exact mem_faces.mpr (by simpa [contactFaces] using h5)
    exact hza s ⟨a, b, hab, key ha, key hb⟩
  have : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have hclopen : IsClopen {z : C | p z.1} :=
    ⟨⟨isOpen_of_eventually hopen'⟩, isOpen_of_eventually hopen⟩
  have hbase : p y₀ := by
    obtain ⟨x, ⟨c, rfl⟩, t, ht⟩ := exists_active_of_carries hcar
    exact Or.inr ⟨t + c, ht⟩
  have huniv := hclopen.eq_univ ⟨⟨y₀, hy₀C⟩, hbase⟩
  have hpy : p y := by
    have h1 : (⟨y, hy⟩ : C) ∈ {z : C | p z.1} := huniv ▸ mem_univ _
    exact h1
  exact hpy.resolve_right (not_exists.mpr hact)

/-- **The rays of an optical band between its ends.** In the component of a ray that traces a
two-mirror row with an optical frozen angle, every ray that traces no row follows the image law,
meets no active edge, visits no vertex, lies on at most two faces at a time, has a chart at every
position, and is off all faces at a dense set of times. -/
theorem opticalMember (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i : Fin n} (hi : OpticalTwoMirror (rows i).row) {y₀ : Path} (hy₀ : y₀ ∈ rays v L)
    (hcar : Carries v L (range (timeShift y₀)) (rows i).contact) {y : Path}
    (hy : y ∈ connectedComponentIn (rays v L) y₀)
    (hno : ∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact) :
    FollowsImageLaw v y ∧ (∀ t, ¬ ActiveContact v (y t)) ∧ (∀ t j, y t ≠ v j) ∧
      (∀ t, (contactFaces v (y t)).card ≤ 2) ∧ (∀ t, HasChart v (y t)) ∧ Transversal v y := by
  have hray : y ∈ rays v L := connectedComponentIn_subset _ _ hy
  have hact (t : ℝ) : ¬ ActiveContact v (y t) := fun ht => by
    obtain ⟨j, hj⟩ := exists_row_of_active clock census hray ht
    exact hno j hj
  have hlaw := followsImageLaw_of_optical hs clock census proper hi hy₀ hcar hy hact
  have hKcar : Carries v L (carrierOf v L y₀) (rows i).contact := by
    refine carries_mono ?_ hcar
    rintro _ ⟨c, rfl⟩
    exact Or.inl (mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath hy₀ d) c)
  have hvert := not_vertex_of_optical hs clock ⟨y₀, hy₀, rfl⟩ (rows i) hi hKcar
    (Or.inl hy : y ∈ carrierOf v L y₀)
  have hchart (t : ℝ) : HasChart v (y t) :=
    hasChart_of_not_active hv (hact t) fun j hj => absurd hj (hvert t j)
  obtain ⟨t, ht⟩ := exists_interior_of_followsImageLaw hv hs hL clock.ge hray hlaw hact hvert
  exact ⟨hlaw, hact, hvert, fun t => card_contactFaces_le_two hv (hvert t), hchart,
    transversal_of_exists_interior hv hL hray hchart hlaw ht⟩

end HearingTetrahedra.Wave.OrbitCover
