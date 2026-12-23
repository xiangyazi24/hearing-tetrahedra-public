import HearingTetrahedra.Wave.OrbitCover.OpticalBandParity
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctBand
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements

/-!
# The data of an optical band from a straight parametrization

An optical carrier is given by an arc of rays with a two-mirror row at each end. Another continuous
family of rays through the same orbits, in bijection with the arc, starts and ends at the ends
of the arc, in one of the two orders. If the family is a straight band, it has all the data of an
optical band: the two directed families, the two rows, and the primitive period.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

private theorem inv_shift {y z : Path} (h : z ∈ range (timeShift y)) :
    y ∈ range (timeShift z) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨-a, ContinuousMap.ext fun u => ?_⟩
  change y (u + -a + a) = y u
  rw [neg_add_cancel_right]

private theorem comp_shift {x y z : Path} (h : z ∈ range (timeShift y))
    (h' : y ∈ range (timeShift x)) : z ∈ range (timeShift x) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, ContinuousMap.ext fun u => congrArg x (add_assoc u a b).symm⟩

private theorem reverse_shift {y z : Path} (h : z ∈ range (timeShift y)) :
    reversePath z ∈ range (timeShift (reversePath y)) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨-a, ContinuousMap.ext fun u => ?_⟩
  change y (-(u + -a)) = y (-u + a)
  rw [neg_add, neg_neg]

private theorem orbit_eq {y z : Path} (h : z ∈ range (timeShift y)) :
    range (timeShift z) = range (timeShift y) :=
  Subset.antisymm (fun _ hw => comp_shift hw h) fun _ hw => comp_shift hw (inv_shift h)

private theorem continuous_shift_joint :
    Continuous fun p : Path × ℝ => timeShift p.1 p.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_snd.comp continuous_fst)))

/-- **The ends of two parametrizations.** Let two continuous families of periodic paths over
compact intervals run through the same orbits, let different parameters of the first family give
different orbits, and let the change of parameter be a bijection. Then it maps ends to ends. -/
theorem ends_of_bijOn (hL : 0 < L) {w width : ℝ} (hwidth : 0 < width) {x z : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 w)) (hz : ContinuousOn z (Icc 0 width))
    (hper : ∀ s ∈ Icc 0 w, Function.Periodic (x s) L)
    (hinj : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t)
    {g : ℝ → ℝ} (hg : BijOn g (Icc 0 width) (Icc 0 w))
    (hzx : ∀ s ∈ Icc 0 width, z s ∈ range (timeShift (x (g s)))) :
    g 0 = 0 ∧ g width = w ∨ g 0 = w ∧ g width = 0 := by
  have huniq {s t : ℝ} (hs : s ∈ Icc 0 width) (ht : t ∈ Icc 0 w)
      (h : z s ∈ range (timeShift (x t))) : g s = t :=
    hinj _ (hg.mapsTo hs) _ ht (comp_shift (inv_shift h) (hzx s hs))
  have hgc : ContinuousOn g (Icc 0 width) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hx' : Continuous fun s : Icc (0 : ℝ) w => x s.1 := hx.domRestrict
    have hz' : Continuous fun s : Icc (0 : ℝ) width => z s.1 := hz.domRestrict
    refine continuous_iff_isClosed.mpr fun F hF => ?_
    set E : Set (Icc (0 : ℝ) width × Icc (0 : ℝ) w × Icc (0 : ℝ) L) :=
      {p | timeShift (x p.2.1.1) p.2.2.1 = z p.1.1 ∧ p.2.1.1 ∈ F} with hE
    have hEc : IsClosed E := by
      refine IsClosed.inter (isClosed_eq ?_ (hz'.comp continuous_fst)) (hF.preimage (by fun_prop))
      exact continuous_shift_joint.comp ((hx'.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have himage : (Icc 0 width).domRestrict g ⁻¹' F = Prod.fst '' E := by
      ext s
      constructor
      · intro hs
        obtain ⟨a, ha⟩ := hzx s.1 s.2
        have hp : Function.Periodic (timeShift (x (g s.1))) L := fun b =>
          ContinuousMap.ext fun u => by
            change x (g s.1) (u + (b + L)) = x (g s.1) (u + b)
            rw [← add_assoc]
            exact hper _ (hg.mapsTo s.2) _
        obtain ⟨a', ha', hae⟩ := hp.exists_mem_Ico₀ hL a
        exact ⟨(s, ⟨g s.1, hg.mapsTo s.2⟩, ⟨a', Ico_subset_Icc_self ha'⟩),
          ⟨hae.symm.trans ha, hs⟩, rfl⟩
      · rintro ⟨⟨s', t, a⟩, ⟨h1, h2⟩, rfl⟩
        change g s'.1 ∈ F
        rwa [huniq s'.2 t.2 ⟨a.1, h1⟩]
    rw [himage]
    exact (hEc.isCompact.image continuous_fst).isClosed
  have h0I : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hwidth.le⟩
  have h1I : width ∈ Icc 0 width := ⟨hwidth.le, le_rfl⟩
  have hw : 0 ≤ w := (hg.mapsTo h0I).1.trans (hg.mapsTo h0I).2
  obtain ⟨a, ha, ea⟩ := hg.surjOn (⟨le_rfl, hw⟩ : (0 : ℝ) ∈ Icc 0 w)
  obtain ⟨b, hb, eb⟩ := hg.surjOn (⟨hw, le_rfl⟩ : w ∈ Icc 0 w)
  rcases hgc.strictMonoOn_of_injOn_Icc' hwidth.le hg.injOn with hm | hm
  · left
    have h1 := hm.monotoneOn h0I ha ha.1
    have h2 := hm.monotoneOn hb h1I hb.2
    exact ⟨le_antisymm (h1.trans ea.le) (hg.mapsTo h0I).1,
      le_antisymm (hg.mapsTo h1I).2 (eb.ge.trans h2)⟩
  · right
    have h1 := hm.antitoneOn h0I hb hb.1
    have h2 := hm.antitoneOn ha h1I ha.2
    exact ⟨le_antisymm (hg.mapsTo h0I).2 (eb.ge.trans h1),
      le_antisymm (h2.trans ea.le) (hg.mapsTo h1I).1⟩

variable {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}

/-- A larger set of paths traces the same contact sets. -/
theorem carries_of_subset {K K' : Set Path} {S : Set Point} (h : K ⊆ K')
    (hc : Carries v L K S) : Carries v L K' S := by
  obtain ⟨q, h1, h2, h3, y, hy, h4⟩ := hc
  exact ⟨q, h1, h2, h3, y, h hy, h4⟩

/-- **The data of an optical band.** Let the arc of rays `x` over `[0, w]` have different orbits,
be disjoint from its reverse, fill the carrier with its reverse, and trace the only two rows `i` and
`j` of the carrier at its ends. A straight band `z` that runs through the same orbits by a bijection
of the parameters has the data of an optical band, if it has straight windows before the active
edges at the ends that trace a row. -/
theorem opticalBandData_of_straight (hs : WaveShape v)
    (clock : firstActive v = (L : WithTop ℝ)) {K : Set Path} {carried : Finset (Fin n)}
    {i j : Fin n} (hji : j ≠ i) (hcarried : carried = {i, j})
    (hi : OpticalTwoMirror (rows i).row) (hj : OpticalTwoMirror (rows j).row)
    {w : ℝ} {x : ℝ → Path} (hx : ContinuousOn x (Icc 0 w))
    (hrays : ∀ s ∈ Icc 0 w, x s ∈ rays v L)
    (hK : K = ⋃ s ∈ Icc 0 w, range (timeShift (x s)) ∪ range (timeShift (reversePath (x s))))
    (hinj : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t)
    (hdis : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, reversePath (x s) ∉ range (timeShift (x t)))
    (h0 : Carries v L (range (timeShift (x 0))) (rows i).contact)
    (h1 : Carries v L (range (timeShift (x w))) (rows j).contact)
    {width : ℝ} {z : ℝ → Path} (hband : StraightBand v z width)
    (hz : ContinuousOn z (Icc 0 width)) {g : ℝ → ℝ} (hg : BijOn g (Icc 0 width) (Icc 0 w))
    (hzx : ∀ s ∈ Icc 0 width, z s ∈ range (timeShift (x (g s))))
    (windows : ∀ (k : Fin n) (b : Bool), OpticalTwoMirror (rows k).row →
      Carries v L (range (timeShift (z (if b then width else 0)))) (rows k).contact →
      ∀ d : Fin 2, ∃ (m : Point) (tA ξ₀ : ℝ), IncomingWindow v z width b d m tA ξ₀)
    (interior : ∀ s ∈ Ioo 0 width, ∀ k, ¬ Carries v L (range (timeShift (z s))) (rows k).contact)
    (full : ∀ s₀ ∈ Icc 0 width, ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v →
      ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ inner ℝ n d = 0 ∧ 0 < τ ∧ 0 < δ ∧
        ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
          z s t = z s₀ t₀ + (t - t₀) • d + (s - s₀) • n)
    (component : ∀ s ∈ Icc 0 width, z s ∈ connectedComponentIn (rays v L) (z 0))
    (optical_component : ∀ y ∈ connectedComponentIn (rays v L) (z 0), ∀ k,
      Carries v L (range (timeShift y)) (rows k).contact → OpticalTwoMirror (rows k).row) :
    ∃ endRow : Bool → Fin n, OpticalBandData rows K carried z width endRow := by
  have hwidth := hband.width_pos
  have h0I : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hwidth.le⟩
  have h1I : width ∈ Icc 0 width := ⟨hwidth.le, le_rfl⟩
  have hzr : ∀ s ∈ Icc 0 width, z s ∈ rays v L := by
    intro s hsI
    obtain ⟨c, hc⟩ := hzx s hsI
    rw [← hc]
    exact periodicRay_shiftPath (hrays _ (hg.mapsTo hsI)) c
  have hunion : K = ⋃ s ∈ Icc 0 width,
      range (timeShift (z s)) ∪ range (timeShift (reversePath (z s))) := by
    rw [hK]
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hy⟩
      obtain ⟨s, hsI, rfl⟩ := hg.surjOn ht
      refine ⟨s, hsI, ?_⟩
      rwa [orbit_eq (hzx s hsI), orbit_eq (reverse_shift (hzx s hsI))]
    · rintro ⟨s, hsI, hy⟩
      refine ⟨g s, hg.mapsTo hsI, ?_⟩
      rwa [orbit_eq (hzx s hsI), orbit_eq (reverse_shift (hzx s hsI))] at hy
  have build {p q : Fin n} (hpq : p ≠ q) (hc : carried = {p, q})
      (hp : OpticalTwoMirror (rows p).row) (hq : OpticalTwoMirror (rows q).row)
      (c0 : Carries v L (range (timeShift (z 0))) (rows p).contact)
      (c1 : Carries v L (range (timeShift (z width))) (rows q).contact) :
      OpticalBandData rows K carried z width fun b => if b then q else p :=
    { band := hband
      continuous := hz
      union := hunion
      injective := fun s hsI t ht h => hg.injOn hsI ht
        (hinj _ (hg.mapsTo hsI) _ (hg.mapsTo ht)
          (comp_shift (inv_shift (hzx t ht)) (comp_shift h (hzx s hsI))))
      disjoint := fun s hsI t ht h => hdis _ (hg.mapsTo ht) _ (hg.mapsTo hsI)
        (comp_shift (reverse_shift (inv_shift (hzx t ht))) (comp_shift h (hzx s hsI)))
      primitive := fun s hsI c hc => period_eq_int_mul hv hs hL clock.ge (hzr s hsI) c
        fun u => congrArg (fun f : Path => f u) hc
      carried_eq := by simpa using hc
      ne := by simpa using hpq
      optical := fun b => by cases b <;> simpa
      carries := fun b => by cases b <;> simpa
      incoming := fun b => by
        cases b
        · exact windows p false hp (by simpa using c0)
        · exact windows q true hq (by simpa using c1)
      interior := interior
      full := full
      component := component
      optical_component := optical_component }
  rcases ends_of_bijOn hL hwidth hx hz (fun s hsI => PeriodicRay.periodic (hrays s hsI)) hinj hg
    hzx with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · refine ⟨_, build hji.symm hcarried hi hj ?_ ?_⟩
    · exact carries_of_subset (by rw [orbit_eq (hzx 0 h0I), e0]) h0
    · exact carries_of_subset (by rw [orbit_eq (hzx width h1I), e1]) h1
  · refine ⟨_, build hji (by rw [hcarried, Finset.pair_comm]) hj hi ?_ ?_⟩
    · exact carries_of_subset (by rw [orbit_eq (hzx 0 h0I), e0]) h1
    · exact carries_of_subset (by rw [orbit_eq (hzx width h1I), e1]) h0

end HearingTetrahedra.Wave.OrbitCover
