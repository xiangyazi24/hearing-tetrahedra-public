import HearingTetrahedra.Wave.OrbitCover.OpticalBandArc
import HearingTetrahedra.Wave.RowEvaluation.OpticalLinkStatements
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedTopology
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon

/-! # `OpticalBandCover` from transverse charts of the rays

The carrier of an optical two-mirror row is described as a band once every ray of the
component has a transverse chart: a continuous family of rays, different modulo time shifts,
which fills a neighbourhood of the ray modulo time shifts. The chart is two sided at rays
that touch no row, and one sided at a ray that touches an optical row. The global part (the
family reaches a second end, is continuous and injective on a closed interval) is
topological. -/

noncomputable section

open Set Filter
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- A transverse family of rays through `y`, parametrized by `J`. -/
structure BandChart (R : Set Path) (J : Set ℝ) (y : Path) (c : ℝ → Path) : Prop where
  cont : ContinuousOn c J
  zero : c 0 = y
  mem : ∀ s ∈ J, c s ∈ R
  inj : ∀ s ∈ J, ∀ t ∈ J, c t ∈ range (timeShift (c s)) → s = t
  fill : ∀ U : Set ℝ, IsOpen U → ∀ s ∈ U ∩ J,
    ∀ᶠ z in 𝓝 (c s), z ∈ R → ∃ t ∈ U ∩ J, z ∈ range (timeShift (c t))

/-- The local statement at a ray `y` of an optical carrier: either a two sided chart and no
row on the orbit of `y`, or a one sided chart and exactly one row, which is optical. -/
def LocalOpticalChart {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ}
    (rows : Fin n → PhysicalRow v hv L hL) (y : Path) : Prop :=
  ((∃ c, BandChart (rays v L) (Ioo (-1) 1) y c) ∧
      ∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact) ∨
    ((∃ c, BandChart (rays v L) (Ico 0 1) y c) ∧
      ∃ j, Carries v L (range (timeShift y)) (rows j).contact ∧ OpticalTwoMirror (rows j).row ∧
        ∀ j', Carries v L (range (timeShift y)) (rows j').contact → j' = j)

/-- The local input of the optical band cover. -/
def OpticalLocalCharts : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ i, OpticalTwoMirror (rows i).row →
          ∀ y₀ ∈ rays v L, Carries v L (range (timeShift y₀)) (rows i).contact →
            ∀ y ∈ connectedComponentIn (rays v L) y₀, LocalOpticalChart rows y

/-! ## Shifts and reversal -/

private theorem timeShift_zero (y : Path) : timeShift y 0 = y := by
  ext1 u
  rw [timeShift_apply, add_zero]

private theorem timeShift_comp_eq_add (y : Path) (a b : ℝ) :
    timeShift (timeShift y a) b = timeShift y (a + b) := by
  ext1 u
  change y (u + b + a) = y (u + (a + b))
  rw [add_assoc, add_comm b a]

private theorem reversePath_reversePath (y : Path) : reversePath (reversePath y) = y := by
  ext1 u
  change y (- -u) = y u
  rw [neg_neg]

private theorem reversePath_timeShift (y : Path) (c : ℝ) :
    reversePath (timeShift y c) = timeShift (reversePath y) (-c) := by
  ext1 u
  change y (-u + c) = y (-(u + -c))
  rw [neg_add, neg_neg]

private theorem continuous_reversePath : Continuous (reversePath : Path → Path) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk continuous_snd.neg)

private theorem continuous_timeShift_joint :
    Continuous fun p : ℝ × Path => timeShift p.2 p.1 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_fst.comp continuous_fst)))

private theorem mem_orbit_self (y : Path) : y ∈ range (timeShift y) := ⟨0, timeShift_zero y⟩

private theorem orbit_timeShift (y : Path) (c : ℝ) :
    range (timeShift (timeShift y c)) = range (timeShift y) := by
  apply Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    exact ⟨c + b, (timeShift_comp_eq_add y c b).symm⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨b - c, ?_⟩
    rw [timeShift_comp_eq_add, add_sub_cancel]

/-- A contact set carried by a set of rays is carried by one of its orbits. -/
private theorem exists_of_carries {K : Set Path} {S : Set Point} (hc : Carries v L K S) :
    ∃ y ∈ K, Carries v L (range (timeShift y)) S := by
  obtain ⟨q, h1, h2, h3, y, hy, h4⟩ := hc
  exact ⟨y, hy, q, h1, h2, h3, y, mem_orbit_self y, h4⟩

/-- Reversal keeps the carried contact sets. -/
private theorem carries_reverse {z : Path} (hz : z ∈ rays v L) {S : Set Point}
    (hc : Carries v L (range (timeShift (reversePath z))) S) :
    Carries v L (range (timeShift z)) S := by
  obtain ⟨q, hS, hf, hp, y, ⟨c, rfl⟩, t₀, t₁, t₂, h01, h12, h20, e0, e1, e2⟩ := hc
  have hper := PeriodicRay.periodic hz
  refine ⟨(q.1, q.2.2, q.2.1), ?_, ?_, ?_, z, mem_orbit_self z, -(t₀ + c), -(t₂ + c) + L,
    -(t₁ + c) + L, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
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
  · exact e0
  · rw [hper]
    exact e2
  · rw [hper]
    exact e1

private theorem shift_mem_component {y₀ z : Path}
    (hz : z ∈ connectedComponentIn (rays v L) y₀) (c : ℝ) :
    timeShift z c ∈ connectedComponentIn (rays v L) y₀ := by
  have hzr := connectedComponentIn_subset _ _ hz
  rw [connectedComponentIn_eq hz]
  refine (isPreconnected_range (continuous_timeShift_joint.comp
    (continuous_id.prodMk continuous_const))).subset_connectedComponentIn
    (mem_orbit_self z) ?_ ⟨c, rfl⟩
  rintro _ ⟨b, rfl⟩
  exact periodicRay_shiftPath hzr b

private theorem reverse_mem_component {y z : Path} (hy : y ∈ rays v L)
    (hz : z ∈ connectedComponentIn (rays v L) y) :
    reversePath z ∈ connectedComponentIn (rays v L) (reversePath y) := by
  refine (isPreconnected_connectedComponentIn.image reversePath
    continuous_reversePath.continuousOn).subset_connectedComponentIn
    ⟨y, mem_connectedComponentIn hy, rfl⟩ ?_ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact periodicRay_reversePath (connectedComponentIn_subset (rays v L) y hw)

/-! ## The reduction -/

/-- The end of an arc has no two sided chart. -/
theorem not_interior_chart_at_end {X : Type*} [TopologicalSpace X] [T2Space X] {w : ℝ}
    (hw : 0 < w) {g : ℝ → X} (hgc : ContinuousOn g (Icc 0 w)) (hgi : InjOn g (Icc 0 w))
    (hgim : g '' Icc 0 w = univ) {φ : ℝ → X} (hφ : ArcChart (Ioo (-1) 1) φ)
    (h0 : φ 0 = g w) : False := by
  have bij : Function.Bijective fun t : Icc (0 : ℝ) w => g t.1 := by
    refine ⟨fun a b h => Subtype.ext (hgi a.2 b.2 h), fun z => ?_⟩
    obtain ⟨t, ht, e⟩ : z ∈ g '' Icc 0 w := hgim ▸ mem_univ z
    exact ⟨⟨t, ht⟩, e⟩
  have cont : Continuous (Equiv.ofBijective _ bij) := hgc.domRestrict
  let e := cont.homeoOfEquivCompactToT2
  have eg (z : X) : g (e.symm z).1 = z := e.apply_symm_apply z
  set k : ℝ → ℝ := fun t => (e.symm (φ t)).1 with hk
  have kc : ContinuousOn k (Ioo (-1) 1) :=
    continuous_subtype_val.comp_continuousOn (e.symm.continuous.comp_continuousOn hφ.cont)
  have ki : InjOn k (Ioo (-1) 1) := fun a ha b hb h => by
    refine hφ.inj ha hb ?_
    rw [← eg (φ a), ← eg (φ b)]
    exact congrArg g h
  have zero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have k0 : k 0 = w := by
    have h : g (k 0) = g w := (eg (φ 0)).trans h0
    exact hgi (e.symm (φ 0)).2 ⟨hw.le, le_rfl⟩ h
  have le (t : ℝ) : k t ≤ w := (e.symm (φ t)).2.2
  rcases kc.strictMonoOn_of_injOn_Ioo (by norm_num : (-1 : ℝ) < 1) ki with m | m
  · have h : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have := m zero h (by norm_num)
    rw [k0] at this
    exact absurd (le (1 / 2)) (not_le.mpr this)
  · have h : (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have := m h zero (by norm_num)
    rw [k0] at this
    exact absurd (le (-(1 / 2))) (not_le.mpr this)

/-- **The optical band cover follows from the transverse charts.** -/
theorem opticalBandCover_of_localCharts (hlocal : OpticalLocalCharts) : OpticalBandCover := by
  classical
  intro v hv hW L hL hFA n rows hcen hown i hi K hK hcar
  obtain ⟨y₀, hy₀K, hy₀car⟩ := exists_of_carries hcar
  have hy₀ : y₀ ∈ rays v L := carrier_subset hK hy₀K
  have hloc := hlocal v hv hW L hL hFA n rows hcen hown i hi y₀ hy₀ hy₀car
  set C := connectedComponentIn (rays v L) y₀ with hC
  have hCR : C ⊆ rays v L := connectedComponentIn_subset _ _
  have hy₀C : y₀ ∈ C := mem_connectedComponentIn hy₀
  -- the carrier and its compactness
  have hKcomp : IsCompact K := (finiteCarriers v hv hW L hL hFA.ge).2.2 K hK
  have hKeq : K = C ∪ connectedComponentIn (rays v L) (reversePath y₀) := by
    obtain ⟨z, hz, rfl⟩ := hK
    have hzr : reversePath z ∈ rays v L := periodicRay_reversePath hz
    rcases hy₀K with h | h
    · rw [carrierOf, hC, connectedComponentIn_eq h]
      congr 1
      exact connectedComponentIn_eq (reverse_mem_component hz h)
    · have h1 := reverse_mem_component hzr h
      rw [reversePath_reversePath] at h1
      rw [carrierOf, hC, connectedComponentIn_eq h, union_comm]
      congr 1
      exact connectedComponentIn_eq h1
  have hCK : C ⊆ K := hKeq ▸ subset_union_left
  have hCclosed : IsClosed C := by
    have h1 : closure C ⊆ rays v L :=
      (closure_minimal hCK hKcomp.isClosed).trans (carrier_subset hK)
    have h2 : closure C ⊆ C :=
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hy₀C) h1
    exact isClosed_of_closure_subset h2
  have hCcomp : IsCompact C := hKcomp.of_isClosed_subset hCclosed hCK
  have : CompactSpace C := isCompact_iff_compactSpace.mp hCcomp
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    ⟨⟨y₀, hy₀C⟩, isPreconnected_connectedComponentIn⟩
  -- the space of orbits
  let sh : ℝ → C → C := fun c z => ⟨timeShift z.1 c, shift_mem_component z.2 c⟩
  have hsh (c : ℝ) : Continuous (sh c) :=
    (continuous_timeShift_joint.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  let s : Setoid C :=
    { r := fun a b => b.1 ∈ range (timeShift a.1)
      iseqv :=
        { refl := fun a => mem_orbit_self a.1
          symm := fun {a b} h => by
            obtain ⟨c, hc⟩ := h
            refine ⟨-c, ?_⟩
            rw [← hc, timeShift_comp_eq_add, add_neg_cancel, timeShift_zero]
          trans := fun {a b d} h h' => by
            obtain ⟨c, hc⟩ := h
            obtain ⟨c', hc'⟩ := h'
            exact ⟨c + c', by rw [← hc', ← hc, timeShift_comp_eq_add]⟩ } }
  let X := Quotient s
  let π : C → X := Quotient.mk s
  have hπc : Continuous π := continuous_quotient_mk'
  have hπs : Function.Surjective π := Quotient.mk_surjective
  have hπeq (a b : C) : π a = π b ↔ b.1 ∈ range (timeShift a.1) := Quotient.eq
  have hπo : IsOpenMap π := by
    intro U hU
    change IsOpen (π ⁻¹' (π '' U))
    have : π ⁻¹' (π '' U) = ⋃ c, sh c ⁻¹' U := by
      ext z
      rw [mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨a, ha, haz⟩
        obtain ⟨c, hc⟩ := (hπeq z a).mp haz.symm
        refine ⟨c, ?_⟩
        have : sh c z = a := Subtype.ext hc
        rwa [mem_preimage, this]
      · rintro ⟨c, hc⟩
        exact ⟨sh c z, hc, ((hπeq z (sh c z)).mpr ⟨c, rfl⟩).symm⟩
    rw [this]
    exact isOpen_iUnion fun c => hU.preimage (hsh c)
  have : T2Space X := by
    refine (t2Space_iff_of_isOpenQuotientMap ⟨hπs, hπc, hπo⟩).mpr ?_
    have hrel : {q : C × C | π q.1 = π q.2} =
        Prod.snd '' {p : Icc (0:ℝ) L × (C × C) | p.2.2.1 = timeShift p.2.1.1 p.1.1} := by
      ext ⟨a, b⟩
      constructor
      · intro h
        obtain ⟨c, hc⟩ := (hπeq a b).mp h
        have h2 : Function.Periodic (timeShift a.1) L := by
          intro d
          ext1 u
          change a.1 (u + (d + L)) = a.1 (u + d)
          rw [← add_assoc]
          exact PeriodicRay.periodic (hCR a.2) _
        obtain ⟨d, hd, hcd⟩ := h2.exists_mem_Ico₀ hL c
        refine ⟨(⟨d, hd.1, hd.2.le⟩, (a, b)), ?_, rfl⟩
        change b.1 = timeShift a.1 d
        rw [← hcd, hc]
      · rintro ⟨⟨c, a', b'⟩, h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact (hπeq _ _).mpr ⟨c.1, h.symm⟩
    rw [hrel]
    refine isClosedMap_snd_of_compactSpace _ (isClosed_eq (by fun_prop) ?_)
    exact continuous_timeShift_joint.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have : CompactSpace X := Quotient.compactSpace
  have : ConnectedSpace X := hπs.connectedSpace hπc
  -- charts of the space of orbits
  have hchart : ∀ (y : Path) (hy : y ∈ C) (J : Set ℝ), ArcDomain J → ∀ c,
      BandChart (rays v L) J y c → ∃ φ : ℝ → X, ArcChart J φ ∧ φ 0 = π ⟨y, hy⟩ ∧
        ∀ t ∈ J, ∃ h : c t ∈ C, φ t = π ⟨c t, h⟩ := by
    intro y hy J hJ c hc
    have h0J : (0:ℝ) ∈ J := by
      rcases hJ with rfl | rfl
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨le_rfl, by norm_num⟩
    have hJc : IsPreconnected J := by
      rcases hJ with rfl | rfl
      exacts [isPreconnected_Ioo, isPreconnected_Ico]
    have hcC : ∀ t ∈ J, c t ∈ C := by
      intro t ht
      rw [hC, connectedComponentIn_eq hy]
      refine (hJc.image c hc.cont).subset_connectedComponentIn ⟨0, h0J, hc.zero⟩ ?_ ⟨t, ht, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hc.mem u hu
    set φ : ℝ → X := fun t => if h : c t ∈ C then π ⟨c t, h⟩ else π ⟨y, hy⟩ with hφ
    have hφ1 : ∀ t (ht : t ∈ J), φ t = π ⟨c t, hcC t ht⟩ := fun t ht => dif_pos (hcC t ht)
    refine ⟨φ, ⟨?_, ?_, ?_⟩, ?_, fun t ht => ⟨hcC t ht, hφ1 t ht⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : J.domRestrict φ = fun t : J => π ⟨c t.1, hcC t.1 t.2⟩ := funext fun t => hφ1 t.1 t.2
      rw [this]
      exact hπc.comp (hc.cont.domRestrict.subtype_mk _)
    · intro a ha b hb h
      rw [hφ1 a ha, hφ1 b hb, hπeq] at h
      exact hc.inj a ha b hb h
    · intro U hU
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨t, ⟨htU, htJ⟩, rfl⟩
      rw [hφ1 t htJ]
      have h1 : {z : C | π z ∈ φ '' (U ∩ J)} ∈ 𝓝 (⟨c t, hcC t htJ⟩ : C) := by
        have h2 := hc.fill U hU t ⟨htU, htJ⟩
        have h3 : ∀ᶠ z : C in 𝓝 (⟨c t, hcC t htJ⟩ : C),
            z.1 ∈ rays v L → ∃ u ∈ U ∩ J, z.1 ∈ range (timeShift (c u)) :=
          (continuous_subtype_val.tendsto (⟨c t, hcC t htJ⟩ : C)).eventually h2
        filter_upwards [h3] with z hz
        obtain ⟨u, hu, hzu⟩ := hz (hCR z.2)
        refine ⟨u, hu, ?_⟩
        rw [hφ1 u hu.2]
        exact (hπeq _ _).mpr hzu
      refine mem_of_superset (hπo.image_mem_nhds h1) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    · rw [hφ1 0 h0J]
      congr 1
      exact Subtype.ext hc.zero
  -- every orbit has a chart
  have hcharts : ∀ p : X, ∃ J φ, ArcDomain J ∧ ArcChart J φ ∧ p ∈ φ '' J := by
    intro p
    obtain ⟨⟨y, hy⟩, rfl⟩ := hπs p
    rcases hloc y hy with ⟨⟨c, hc⟩, -⟩ | ⟨⟨c, hc⟩, -⟩
    · obtain ⟨φ, hφ, h0, -⟩ := hchart y hy _ (Or.inl rfl) c hc
      exact ⟨_, φ, Or.inl rfl, hφ, 0, ⟨by norm_num, by norm_num⟩, h0⟩
    · obtain ⟨φ, hφ, h0, -⟩ := hchart y hy _ (Or.inr rfl) c hc
      exact ⟨_, φ, Or.inr rfl, hφ, 0, ⟨le_rfl, by norm_num⟩, h0⟩
  -- the ray of the row is a boundary point
  obtain ⟨c₀, hc₀⟩ : ∃ c, BandChart (rays v L) (Ico 0 1) y₀ c := by
    rcases hloc y₀ hy₀C with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd hy₀car (h i)
    · exact h
  have honly : ∀ j, Carries v L (range (timeShift y₀)) (rows j).contact → j = i := by
    intro j hj
    rcases hloc y₀ hy₀C with ⟨-, h⟩ | ⟨-, k, -, -, h⟩
    · exact absurd hy₀car (h i)
    · rw [h j hj, h i hy₀car]
  obtain ⟨φ₀, hφ₀, h00, -⟩ := hchart y₀ hy₀C _ (Or.inr rfl) c₀ hc₀
  obtain ⟨w, g, hw, hgc, hgi, hg0, hgim⟩ := exists_arc hcharts ⟨φ₀, hφ₀, h00⟩
  -- lift the arc to the rays
  have hlift : ∃ x : ℝ → Path, ContinuousOn x (Icc 0 w) ∧ x 0 = y₀ ∧
      ∀ t ∈ Icc 0 w, ∃ h : x t ∈ C, π ⟨x t, h⟩ = g t := by
    have hat : ∀ a : Icc (0:ℝ) w, ∃ (J : Set ℝ) (φ : ℝ → X) (c : ℝ → Path), ArcChart J φ ∧
        ContinuousOn c J ∧ (∀ t ∈ J, ∃ h : c t ∈ C, φ t = π ⟨c t, h⟩) ∧ g a.1 ∈ φ '' J := by
      intro a
      obtain ⟨⟨y, hy⟩, hya⟩ := hπs (g a.1)
      rcases hloc y hy with ⟨⟨c, hc⟩, -⟩ | ⟨⟨c, hc⟩, -⟩
      · obtain ⟨φ, hφ, h0, h1⟩ := hchart y hy _ (Or.inl rfl) c hc
        exact ⟨_, φ, c, hφ, hc.cont, h1, 0, ⟨by norm_num, by norm_num⟩, h0.trans hya⟩
      · obtain ⟨φ, hφ, h0, h1⟩ := hchart y hy _ (Or.inr rfl) c hc
        exact ⟨_, φ, c, hφ, hc.cont, h1, 0, ⟨le_rfl, by norm_num⟩, h0.trans hya⟩
    choose J φ c hφ hc hcπ hmem using hat
    have hg' : Continuous fun t : Icc (0:ℝ) w => g t.1 := hgc.domRestrict
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Icc (0:ℝ) w)))
      (c := fun a => (fun t : Icc (0:ℝ) w => g t.1) ⁻¹' (φ a '' J a)) isCompact_univ
      (fun a => by
        have h1 := (hφ a).isOpen univ isOpen_univ
        rw [univ_inter] at h1
        exact h1.preimage hg')
      (fun t _ => mem_iUnion.mpr ⟨t, hmem t⟩)
    obtain ⟨N, hN⟩ := exists_nat_gt (w / δ)
    have hN0 : (0:ℝ) < N := (div_pos hw hδ).trans hN
    have hstep : w / N < δ := by
      rw [div_lt_iff₀ hN0, mul_comm]
      exact (div_lt_iff₀ hδ).mp hN
    set τ : ℕ → ℝ := fun k => k * (w / N) with hτ
    have hτ0 : τ 0 = 0 := by simp [hτ]
    have hτs (k : ℕ) : τ (k+1) = τ k + w / N := by
      simp only [hτ]
      push_cast
      ring
    have hτN : τ N = w := by
      simp only [hτ]
      field_simp
    have hwN : 0 < w / N := div_pos hw hN0
    have hind : ∀ k ≤ N, ∃ x : ℝ → Path, ContinuousOn x (Icc 0 (τ k)) ∧ x 0 = y₀ ∧
        ∀ t ∈ Icc 0 (τ k), ∃ h : x t ∈ C, π ⟨x t, h⟩ = g t := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => y₀, continuousOn_const, rfl, fun t ht => ⟨hy₀C, ?_⟩⟩
        rw [hτ0] at ht
        rw [le_antisymm ht.2 ht.1, hg0]
      | succ k ih =>
        intro hk
        obtain ⟨x, hx, hx0, hxπ⟩ := ih (Nat.le_of_succ_le hk)
        have hk0 : 0 ≤ τ k := by positivity
        have hkw : τ (k+1) ≤ w := by
          rw [← hτN]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hwN.le
        have hks : τ k ≤ τ (k+1) := by
          rw [hτs]
          linarith
        have hkmem : τ k ∈ Icc (0:ℝ) w := ⟨hk0, hks.trans hkw⟩
        obtain ⟨a, ha⟩ := hleb ⟨τ k, hkmem⟩ (mem_univ _)
        set I := Icc (τ k) (τ (k+1)) with hI
        have hIw : I ⊆ Icc 0 w := Icc_subset_Icc hk0 hkw
        have hIg : ∀ t ∈ I, g t ∈ φ a '' J a := by
          intro t ht
          refine ha (a := ⟨t, hIw ht⟩) ?_
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have := ht.2
          rw [hτs] at this
          linarith
        have hpre : ∀ t ∈ I, ∃ u ∈ J a, φ a u = g t := fun t ht => hIg t ht
        choose! h hhJ hhg using hpre
        have hhc : ContinuousOn h I := by
          rw [continuousOn_iff']
          intro U hU
          have h1 := (hφ a).isOpen U hU
          obtain ⟨W, hW, hWeq⟩ := (continuousOn_iff'.mp (hgc.mono hIw)) _ h1
          refine ⟨W, hW, ?_⟩
          rw [← hWeq]
          ext t
          simp only [mem_inter_iff, mem_preimage]
          refine and_congr_left fun ht => ⟨fun htU => ⟨h t, ⟨htU, hhJ t ht⟩, hhg t ht⟩, ?_⟩
          rintro ⟨u, ⟨huU, huJ⟩, hu⟩
          rwa [(hφ a).inj (hhJ t ht) huJ ((hhg t ht).trans hu.symm)]
        have hkI : τ k ∈ I := ⟨le_rfl, hks⟩
        -- match the phase at the left end
        obtain ⟨hxC, hxg⟩ := hxπ (τ k) ⟨hk0, le_rfl⟩
        obtain ⟨hcC, hcφ⟩ := hcπ a (h (τ k)) (hhJ _ hkI)
        have hphase : x (τ k) ∈ range (timeShift (c a (h (τ k)))) :=
          (hπeq ⟨_, hcC⟩ ⟨_, hxC⟩).mp (by rw [← hcφ, hhg _ hkI, hxg])
        obtain ⟨θ, hθ⟩ := hphase
        set x' : ℝ → Path := fun t => if t ≤ τ k then x t else timeShift (c a (h t)) θ with hx'
        have hx'1 : ∀ t ≤ τ k, x' t = x t := fun t ht => if_pos ht
        have hx'2 : ∀ t ∈ I, x' t = timeShift (c a (h t)) θ := by
          intro t ht
          rcases ht.1.eq_or_lt with heq | hlt
          · rw [← heq, hx'1 _ le_rfl, hθ]
          · exact if_neg hlt.not_ge
        refine ⟨x', ?_, ?_, ?_⟩
        · have h1 : ContinuousOn x' (Icc 0 (τ k)) := hx.congr fun t ht => hx'1 t ht.2
          have h2 : ContinuousOn x' I := by
            refine ContinuousOn.congr ?_ hx'2
            exact continuous_timeShift_joint.comp_continuousOn
              (continuousOn_const.prodMk ((hc a).comp hhc hhJ))
          rw [← Icc_union_Icc_eq_Icc hk0 hks]
          exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        · rw [hx'1 0 hk0, hx0]
        · intro t ht
          rcases le_or_gt t (τ k) with htk | htk
          · rw [hx'1 t htk]
            exact hxπ t ⟨ht.1, htk⟩
          · have htI : t ∈ I := ⟨htk.le, ht.2⟩
            obtain ⟨hC', hφ'⟩ := hcπ a (h t) (hhJ t htI)
            rw [hx'2 t htI]
            refine ⟨shift_mem_component hC' θ, ?_⟩
            rw [← hhg t htI, hφ']
            exact ((hπeq ⟨_, hC'⟩ ⟨_, shift_mem_component hC' θ⟩).mpr ⟨θ, rfl⟩).symm
    obtain ⟨x, hx⟩ := hind N le_rfl
    rw [hτN] at hx
    exact ⟨x, hx⟩
  obtain ⟨x, hxc, hx0, hxπ⟩ := hlift
  have hxC : ∀ t ∈ Icc 0 w, x t ∈ C := fun t ht => (hxπ t ht).1
  have h0w : (0:ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have hwI : w ∈ Icc (0:ℝ) w := ⟨hw.le, le_rfl⟩
  -- the component is the union of the orbits of the lift
  have hCx : ∀ z ∈ C, ∃ t ∈ Icc 0 w, z ∈ range (timeShift (x t)) := by
    intro z hz
    obtain ⟨t, ht, hgt⟩ : π ⟨z, hz⟩ ∈ g '' Icc 0 w := hgim ▸ mem_univ _
    obtain ⟨h, hπx⟩ := hxπ t ht
    exact ⟨t, ht, (hπeq ⟨_, h⟩ ⟨z, hz⟩).mp (hπx.trans hgt)⟩
  -- the far end of the arc has a one sided chart, hence a row
  have hfar : ∃ j, OpticalTwoMirror (rows j).row ∧
      Carries v L (range (timeShift (x w))) (rows j).contact := by
    rcases hloc (x w) (hxC w hwI) with ⟨⟨c, hc⟩, -⟩ | ⟨-, k, hk, hkopt, -⟩
    swap
    · exact ⟨k, hkopt, hk⟩
    obtain ⟨φ, hφ, h0, -⟩ := hchart (x w) (hxC w hwI) _ (Or.inl rfl) c hc
    obtain ⟨_, hg⟩ := hxπ w hwI
    exact (not_interior_chart_at_end hw hgc hgi hgim hφ (h0.trans hg)).elim
  refine ⟨w, x, hw, hxc, ?_, ?_, by rw [hx0]; exact hCx, ?_, ?_, hfar⟩
  · apply Subset.antisymm
    · intro z hz
      rw [hKeq] at hz
      simp only [mem_iUnion, mem_union, exists_prop]
      rcases hz with hz | hz
      · obtain ⟨t, ht, h⟩ := hCx z hz
        exact ⟨t, ht, Or.inl h⟩
      · have h1 := reverse_mem_component (periodicRay_reversePath hy₀) hz
        rw [reversePath_reversePath] at h1
        obtain ⟨t, ht, b, hb⟩ := hCx _ h1
        refine ⟨t, ht, Or.inr ⟨-b, ?_⟩⟩
        rw [← reversePath_timeShift, hb, reversePath_reversePath]
    · refine iUnion₂_subset fun t ht => union_subset ?_ ?_
      · rintro _ ⟨b, rfl⟩
        exact hCK (shift_mem_component (hxC t ht) b)
      · rintro _ ⟨b, rfl⟩
        rw [hKeq]
        refine Or.inr ?_
        have h1 := reverse_mem_component hy₀ (shift_mem_component (hxC t ht) (-b))
        rwa [reversePath_timeShift, neg_neg] at h1
  · intro a ha b hb h
    obtain ⟨haC, hga⟩ := hxπ a ha
    obtain ⟨hbC, hgb⟩ := hxπ b hb
    refine hgi ha hb ?_
    rw [← hga, ← hgb]
    exact (hπeq ⟨_, haC⟩ ⟨_, hbC⟩).mpr h
  · rw [hx0]
    exact hy₀car
  · intro j hj
    obtain ⟨y, hyK, hyc⟩ := exists_of_carries hj
    -- the contact set is on the orbit of some ray of the lift
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ Icc 0 w, Carries v L (range (timeShift (x t))) (rows j).contact := by
      rw [hKeq] at hyK
      rcases hyK with h | h
      · obtain ⟨t, ht, b, hb⟩ := hCx y h
        exact ⟨t, ht, by rwa [← hb, orbit_timeShift] at hyc⟩
      · have h1 := reverse_mem_component (periodicRay_reversePath hy₀) h
        rw [reversePath_reversePath] at h1
        obtain ⟨t, ht, b, hb⟩ := hCx _ h1
        have h2 : y = timeShift (reversePath (x t)) (-b) := by
          rw [← reversePath_timeShift, hb, reversePath_reversePath]
        rw [h2, orbit_timeShift] at hyc
        exact ⟨t, ht, carries_reverse (hCR (hxC t ht)) hyc⟩
    rcases ht.1.eq_or_lt with h0t | h0t
    · rw [← h0t, hx0] at htc
      exact Or.inl (honly j htc)
    rcases hloc (x t) (hxC t ht) with ⟨-, hno⟩ | ⟨⟨c, hc⟩, k, -, hkopt, hk⟩
    · exact absurd htc (hno j)
    have htw : t = w := by
      by_contra hne
      have htw : t < w := lt_of_le_of_ne ht.2 hne
      -- an interior point of the arc is not the end of a one sided chart
      obtain ⟨φ, hφ, h0, -⟩ := hchart (x t) (hxC t ht) _ (Or.inr rfl) c hc
      obtain ⟨hC', hg⟩ := hxπ t ht
      have hφg : φ 0 = g t := h0.trans hg
      have hopen := hφ.isOpen univ isOpen_univ
      rw [univ_inter] at hopen
      have hnhds : g ⁻¹' (φ '' Ico 0 1) ∈ 𝓝 t := by
        have h1 : ContinuousAt g t := hgc.continuousAt (Icc_mem_nhds h0t htw)
        exact h1.preimage_mem_nhds (hopen.mem_nhds ⟨0, ⟨le_rfl, by norm_num⟩, hφg⟩)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (inter_mem hnhds (Ioo_mem_nhds h0t htw))
      set I := Icc (t - ε/2) (t + ε/2) with hI
      have hIb : I ⊆ Metric.ball t ε := by
        intro u hu
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have hIw : I ⊆ Icc 0 w := fun u hu =>
        Ioo_subset_Icc_self (hball (hIb hu)).2
      have hpre : ∀ u ∈ I, ∃ a ∈ Ico (0:ℝ) 1, φ a = g u := fun u hu => (hball (hIb hu)).1
      choose! h hhJ hhg using hpre
      have hhc : ContinuousOn h I := by
        rw [continuousOn_iff']
        intro U hU
        obtain ⟨W, hW, hWeq⟩ := (continuousOn_iff'.mp (hgc.mono hIw)) _ (hφ.isOpen U hU)
        refine ⟨W, hW, ?_⟩
        rw [← hWeq]
        ext u
        simp only [mem_inter_iff, mem_preimage]
        refine and_congr_left fun hu => ⟨fun huU => ⟨h u, ⟨huU, hhJ u hu⟩, hhg u hu⟩, ?_⟩
        rintro ⟨a, ⟨haU, haJ⟩, ha⟩
        rwa [hφ.inj (hhJ u hu) haJ ((hhg u hu).trans ha.symm)]
      have hinj : InjOn h I := fun a ha b hb hab =>
        hgi (hIw ha) (hIw hb) (by rw [← hhg a ha, ← hhg b hb, hab])
      have htI : t ∈ I := ⟨by linarith, by linarith⟩
      have hlI : t - ε/2 ∈ I := ⟨le_rfl, by linarith⟩
      have hrI : t + ε/2 ∈ I := ⟨by linarith, le_rfl⟩
      have hht : h t = 0 := hφ.inj (hhJ t htI) ⟨le_rfl, by norm_num⟩ ((hhg t htI).trans hφg.symm)
      have hpos : ∀ u ∈ I, u ≠ t → 0 < h u := by
        intro u hu hut
        refine lt_of_le_of_ne (hhJ u hu).1 (fun h0u => hut ?_)
        exact hinj hu htI (by rw [← h0u, hht])
      set m := min (h (t - ε/2)) (h (t + ε/2)) with hm
      have hm0 : 0 < m := lt_min (hpos _ hlI (by linarith)) (hpos _ hrI (by linarith))
      have h1 := intermediate_value_Icc (f := h) (show t ≤ t + ε/2 by linarith)
        (hhc.mono (Icc_subset_Icc (by linarith) le_rfl))
      have h2 := intermediate_value_Icc' (f := h) (show t - ε/2 ≤ t by linarith)
        (hhc.mono (Icc_subset_Icc le_rfl (by linarith)))
      have hmid : m/2 ∈ Icc (h t) (h (t + ε/2)) :=
        ⟨by rw [hht]; linarith, (half_le_self hm0.le).trans (min_le_right _ _)⟩
      have hmid' : m/2 ∈ Icc (h t) (h (t - ε/2)) :=
        ⟨by rw [hht]; linarith, (half_le_self hm0.le).trans (min_le_left _ _)⟩
      obtain ⟨a, ha, haeq⟩ := h1 hmid
      obtain ⟨b, hb, hbeq⟩ := h2 hmid'
      have hab := hinj ⟨by linarith [ha.1], ha.2⟩ ⟨hb.1, by linarith [hb.2]⟩ (haeq.trans hbeq.symm)
      have hat : a = t := le_antisymm (hab ▸ hb.2) ha.1
      rw [hat, hht] at haeq
      linarith
    rw [htw] at htc hk
    refine Or.inr ⟨?_, htc⟩
    rw [hk j htc]
    exact hkopt

end HearingTetrahedra.Wave.OrbitCover
