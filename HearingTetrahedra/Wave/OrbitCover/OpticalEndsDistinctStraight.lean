import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctCover
import HearingTetrahedra.Wave.OrbitCover.PlanarCoverTopology
import HearingTetrahedra.Wave.OrbitCover.StraightArcFull
import HearingTetrahedra.Wave.OrbitCover.StraightArcImage

/-!
# The straight cover of an optical carrier

The members of an optical band between its two end rays trace no row, follow the image law, and
return with a glide reflection. With straight charts at the two end rays, the band is a straight
band, and the carrier has the data of an optical band. The chart at the last ray is the chart at the
first ray of the arc run backwards.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- **Straight charts at the end rays.** Let an arc of rays with different orbits start at a ray
that traces a two-mirror row with an optical frozen angle, and let its interior members follow the
image law and return with a glide reflection. Then the arc has a straight chart at its first ray. -/
def OpticalEndCharts : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ i, OpticalTwoMirror (rows i).row →
          ∀ x : ℝ → Path, ContinuousOn x (Icc 0 1) → (∀ q ∈ Icc (0 : ℝ) 1, x q ∈ rays v L) →
            (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
              range (timeShift (x a)) = range (timeShift (x b)) → a = b) →
            Carries v L (range (timeShift (x 0))) (rows i).contact →
            (∀ p ∈ Ioo (0 : ℝ) 1, GlideMember v L (x p)) →
              ∃ r > 0, ∃ θ σ : ℝ → ℝ, StraightChart v x 0 r θ σ

/-- **Straight windows before the active edges.** Let the members of a straight band between the
ends follow the image law, and let time and transverse arclength be Cartesian coordinates around
every interior point of the band. At an end whose ray traces a two-mirror row with an optical frozen
angle there are straight windows before the active edge, for both directions of the band. -/
def OpticalIncomingWindows : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ (z : ℝ → Path) (width : ℝ), StraightBand v z width →
          ContinuousOn z (Icc 0 width) → (∀ s ∈ Icc 0 width, z s ∈ rays v L) →
          (∀ s ∈ Ioo 0 width, FollowsImageLaw v (z s)) →
          (∀ s₀ ∈ Icc 0 width, ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v →
            ∃ (m d : Point) (τ δ : ℝ), ‖m‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪m, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
              ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
                z s t = z s₀ t₀ + (t - t₀) • d + (s - s₀) • m) →
          ∀ (i : Fin n) (b : Bool), OpticalTwoMirror (rows i).row →
            Carries v L (range (timeShift (z (if b then width else 0)))) (rows i).contact →
              ∀ d : Fin 2, ∃ (m : Point) (tA ξ₀ : ℝ), IncomingWindow v z width b d m tA ξ₀

private theorem reflect_mem {r q : ℝ} (hq : q ∈ arcPiece 1 r) : 1 - q ∈ arcPiece 0 r := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The last ray of an arc.** A straight chart at the first ray of the arc run backwards is a
straight chart at the last ray of the arc. -/
theorem StraightChart.reflect {x : ℝ → Path} {r : ℝ} {θ σ : ℝ → ℝ}
    (h : StraightChart v (fun q => x (1 - q)) 0 r θ σ) :
    StraightChart v x 1 r (fun q => θ (1 - q)) fun q => -σ (1 - q) where
  phase := h.phase.comp (by fun_prop) fun _ hq => reflect_mem hq
  continuous := (h.continuous.comp (by fun_prop) fun _ hq => reflect_mem hq).neg
  mono := fun a ha b hb hab =>
    neg_lt_neg (h.mono (reflect_mem hb) (reflect_mem ha) (by linarith))
  straight := by
    obtain ⟨E, hE, hs⟩ := h.straight
    refine ⟨fun q => E (1 - q), fun q => hE _, fun q hq t₀ hin hout => ?_⟩
    have hs' := hs (1 - q) (reflect_mem hq) t₀
    simp only [sub_sub_cancel] at hs'
    obtain ⟨m, d, τ, δ, hm, hd, hmd, hτ, hδ, hline, hmove⟩ := hs' hin hout
    refine ⟨-m, d, τ, δ, by rwa [norm_neg], hd, by rw [inner_neg_left, hmd, neg_zero], hτ, hδ,
      hline, fun q' hq' hqq t ht => ?_⟩
    have h1 := hmove (1 - q') (reflect_mem hq')
      (by rwa [sub_sub_sub_cancel_left, abs_sub_comm]) t ht
    simp only [sub_sub_cancel] at h1
    refine ⟨h1.1.trans ?_, h1.2⟩
    module

/-- A ray that passes the corners of the least triangle in the order `A`, `P`, `Q` runs from the
active edge to a mirror face through the interior. -/
private theorem MirrorTriangle.exists_inside_of_ordered {i j k l : Face} {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v i j k l A B P Q κ L) {y : Path} (hy : y ∈ rays v L)
    (h : OrderedVisits y L (A, P, Q)) : ∃ t, y t ∈ tetrahedronInterior v := by
  obtain ⟨t₀, t₁, t₂, h01, -, -, e0, e1, -, a1, -, -⟩ :=
    metricTrianglePath_of_lipschitz (PeriodicRay.periodic hy) (lipschitz_of_periodicRay hy) h
      T.perimeter
  have e0' : y t₀ = A := e0
  have e1' : y t₁ = P := e1
  have hPi : 0 < bary v i P := T.P_off_i
  have hPj : 0 < bary v j P := T.swapActive.P_off_i
  have hf : ContinuousOn (fun t => bary v i (y t)) (Icc t₀ t₁) :=
    ((OrbitCover.continuous_bary i).comp y.continuous).continuousOn
  obtain ⟨t, ht, hv⟩ := intermediate_value_Icc h01 hf
    (show bary v i P / 2 ∈ Icc (bary v i (y t₀)) (bary v i (y t₁)) by
      rw [e0', e1', T.A_i]; constructor <;> linarith)
  have hseg : y t ∈ segment ℝ A P := (a1 t ht).1
  obtain ⟨a, b, -, -, hab, he⟩ := hseg
  have hb : b = 1 / 2 := by
    have h1 : bary v i (y t) = bary v i P / 2 := hv
    rw [← he, bary_combination i A P hab, T.A_i, mul_zero, zero_add] at h1
    have h2 : (b - 1 / 2) * bary v i P = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hPi.ne'
  have ha : a = 1 / 2 := by linarith
  have hA (m : Face) : 0 ≤ bary v m A := e0' ▸ PeriodicRay.inside hy t₀ m
  have hP (m : Face) : 0 ≤ bary v m P := e1' ▸ PeriodicRay.inside hy t₁ m
  refine ⟨t, (ForbiddenTrace.mem_tetrahedronInterior_iff_bary T.independent _).mpr fun m => ?_⟩
  rw [← he, bary_combination m A P hab, ha, hb]
  have h1 := hA m
  have h2 := hP m
  rcases T.cover m with rfl | rfl | rfl | rfl
  · linarith
  · linarith
  · linarith [T.A_k]
  · linarith [T.A_l]

/-- A ray that traces a two-mirror row passes through the interior. -/
theorem exists_inside_of_carries {hv : AffineIndependent ℝ v} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) (hR : R.row.owner = .c3) {y : Path} (hy : y ∈ rays v L)
    (hcar : Carries v L (range (timeShift y)) R.contact) : ∃ t, y t ∈ tetrahedronInterior v := by
  obtain ⟨P, Q, κ, T⟩ := leastTriangle_of_row R hR
  have hV := mem_visitors_of_carries R T hy hcar
  rcases ordered_or_flipped (PeriodicRay.periodic hy) T.pos hV.2.1 hV.2.2.1 hV.2.2.2 with h | h
  · exact T.exists_inside_of_ordered hy h
  · exact T.swapMirror.exists_inside_of_ordered hy h

variable {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}

/-- **One orbit for a two-mirror row.** In a family of rays with different orbits that is disjoint
from its reverse, at most one member traces a given two-mirror row. -/
theorem member_unique_of_carries {S : Set ℝ} {x : ℝ → Path} (hrays : ∀ s ∈ S, x s ∈ rays v L)
    (hinj : ∀ s ∈ S, ∀ t ∈ S, x t ∈ range (timeShift (x s)) → s = t)
    (hdis : ∀ s ∈ S, ∀ t ∈ S, reversePath (x s) ∉ range (timeShift (x t)))
    {k : Fin n} (hk : OpticalTwoMirror (rows k).row) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S)
    (hcs : Carries v L (range (timeShift (x s))) (rows k).contact)
    (hct : Carries v L (range (timeShift (x t))) (rows k).contact) : s = t := by
  obtain ⟨P, Q, κ, T⟩ := leastTriangle_of_row (rows k) hk.1
  have hVs := mem_visitors_of_carries (rows k) T (hrays s hs) hcs
  have hVt := mem_visitors_of_carries (rows k) T (hrays t ht) hct
  rw [T.visitors_eq hVs] at hVt
  rcases hVt with h | ⟨a, ha⟩
  · exact hinj s hs t ht h
  · refine absurd ⟨-a, ?_⟩ (hdis s hs t ht)
    rw [← ha]
    refine ContinuousMap.ext fun u => ?_
    change reversePath (x s) (u + -a + a) = reversePath (x s) u
    rw [neg_add_cancel_right]

/-- **The straight cover of an optical carrier**, from the cover by an arc of rays, the straight
charts at the end rays, and the straight windows before the active edges. -/
theorem opticalStraightCover_of_ends (cover : OpticalBandCover) (ends : OpticalEndCharts)
    (incoming : OpticalIncomingWindows) : OpticalStraightCover := by
  intro v hv hs L hL clock n rows census proper K hK carried hcarried hex
  obtain ⟨i, hmem, hi⟩ := hex
  obtain ⟨j, w, x, hji, hc, hj, hw, hx, hrays, hKeq, hinj, hdis, h0, h1⟩ :=
    opticalCensus cover hs clock census proper hK carried hcarried hi hmem
  have h0I : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have hwI : w ∈ Icc 0 w := ⟨hw.le, le_rfl⟩
  have hself (y : Path) : y ∈ range (timeShift y) :=
    ⟨0, ContinuousMap.ext fun u => congrArg y (add_zero u)⟩
  have hsub : ∀ s ∈ Icc 0 w, range (timeShift (x s)) ⊆ K := fun s hsI z hz => by
    rw [hKeq]
    exact mem_iUnion₂.mpr ⟨s, hsI, Or.inl hz⟩
  have hCK : connectedComponentIn (rays v L) (x 0) ⊆ K := by
    have h2 := hsub 0 h0I (hself _)
    obtain ⟨y, hy, rfl⟩ := hK
    rw [carrier_eq_of_member hy h2 fun z hz => periodicRay_reversePath hz]
    exact subset_union_left
  have hCorb : ∀ y ∈ connectedComponentIn (rays v L) (x 0), range (timeShift y) ⊆ K := by
    rintro y hy _ ⟨c, rfl⟩
    have hyr : y ∈ rays v L := connectedComponentIn_subset _ _ hy
    refine hCK ?_
    rw [connectedComponentIn_eq hy]
    exact mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath hyr d) c
  have hxC : ∀ s ∈ Icc 0 w, x s ∈ connectedComponentIn (rays v L) (x 0) := fun s hsI =>
    (isPreconnected_Icc.image x hx).subset_connectedComponentIn ⟨0, h0I, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hrays u hu) ⟨s, hsI, rfl⟩
  have hopt (k : Fin n) (hk : Carries v L K (rows k).contact) :
      (k = i ∨ k = j) ∧ OpticalTwoMirror (rows k).row := by
    have h2 := (hcarried k).mpr hk
    rw [hc, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl
    · exact ⟨Or.inl rfl, hi⟩
    · exact ⟨Or.inr rfl, hj⟩
  have hno : ∀ s ∈ Ioo 0 w, ∀ k,
      ¬ Carries v L (range (timeShift (x s))) (rows k).contact := by
    intro s hsw k hk
    have hsI := Ioo_subset_Icc_self hsw
    obtain ⟨rfl | rfl, -⟩ := hopt k (carries_of_subset (hsub s hsI) hk)
    · exact hsw.1.ne' (member_unique_of_carries hrays hinj hdis hi hsI h0I hk h0)
    · exact hsw.2.ne (member_unique_of_carries hrays hinj hdis hj hsI hwI hk h1)
  have hglide : ∀ s ∈ Ioo 0 w, GlideMember v L (x s) := by
    intro s hsw
    have hsC := hxC s (Ioo_subset_Icc_self hsw)
    obtain ⟨m1, -, -, m4, m5, -⟩ :=
      opticalMember hs clock census proper hi (hrays 0 h0I) h0 hsC (hno s hsw)
    obtain ⟨p1, p2⟩ := orientation_and_period_of_no_row hs clock census proper hi (hrays 0 h0I) h0
      (fun y hy k hk => (hopt k (carries_of_subset (hCorb y hy) hk)).2) hsC (hno s hsw)
    exact ⟨m1, m4, m5, p1, p2⟩
  have hinside : ∀ s ∈ Icc 0 w, ∃ t, x s t ∈ tetrahedronInterior v := by
    intro s hsI
    rcases hsI.1.eq_or_lt with rfl | hs0
    · exact exists_inside_of_carries (rows i) hi.1 (hrays _ hsI) h0
    rcases hsI.2.eq_or_lt with rfl | hsw
    · exact exists_inside_of_carries (rows j) hj.1 (hrays _ hsI) h1
    obtain ⟨-, -, -, -, -, m6⟩ := opticalMember hs clock census proper hi (hrays 0 h0I) h0
      (hxC s hsI) (hno s ⟨hs0, hsw⟩)
    obtain ⟨t, -, ht⟩ := m6 0 1 one_pos
    exact ⟨t, (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr ht⟩
  -- the arc over the unit interval
  have hmul {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : w * q ∈ Icc 0 w :=
    ⟨mul_nonneg hw.le hq.1, mul_le_of_le_one_right hw.le hq.2⟩
  have hmul' {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : w * q ∈ Ioo 0 w :=
    ⟨mul_pos hw hq.1, mul_lt_of_lt_one_right hw hq.2⟩
  set X : ℝ → Path := fun q => x (w * q) with hX
  have hXc : ContinuousOn X (Icc 0 1) := hx.comp (by fun_prop) fun _ hq => hmul hq
  have hXr : ∀ q ∈ Icc (0 : ℝ) 1, X q ∈ rays v L := fun q hq => hrays _ (hmul hq)
  have hXi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      range (timeShift (X a)) = range (timeShift (X b)) → a = b := fun a ha b hb hab =>
    mul_left_cancel₀ hw.ne' (hinj _ (hmul ha) _ (hmul hb) (hab ▸ hself (X b)))
  have hXg : ∀ p ∈ Ioo (0 : ℝ) 1, GlideMember v L (X p) := fun p hp => hglide _ (hmul' hp)
  have hX0 : X 0 = x 0 := by rw [hX]; simp
  have hX1 : X 1 = x w := by rw [hX]; simp
  have start := ends v hv hs L hL clock n rows census proper i hi X hXc hXr hXi (hX0 ▸ h0) hXg
  have flip {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 1 - q ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  obtain ⟨r, hr, θ, σ, hchart⟩ := ends v hv hs L hL clock n rows census proper j hj
    (fun q => X (1 - q)) (hXc.comp (by fun_prop) fun _ hq => flip hq)
    (fun q hq => hXr _ (flip hq))
    (fun a ha b hb hab => by linarith [hXi _ (flip ha) _ (flip hb) hab])
    (by simp only [sub_zero]; rw [hX1]; exact h1)
    (fun p hp => hXg _ ⟨by linarith [hp.2], by linarith [hp.1]⟩)
  obtain ⟨width, z, g, φ, hband, hz, hg, hzx, hgood⟩ := exists_straightBand_of_glideArc hv hs hL
    clock.ge hXc hXr hXi (fun q hq => hinside _ (hmul hq)) hXg start ⟨r, hr, _, _, hchart.reflect⟩
  have hwidth := hband.width_pos
  have hzX : ∀ s ∈ Icc 0 width, z s ∈ range (timeShift (X (g s))) :=
    fun s hsI => ⟨φ s, (hzx s hsI).symm⟩
  have hzr : ∀ s ∈ Icc 0 width, z s ∈ rays v L := fun s hsI => by
    rw [hzx s hsI]
    exact periodicRay_shiftPath (hXr _ (hg.mapsTo hsI)) _
  have hendsX := ends_of_bijOn hL hwidth hXc hz (fun s hsI => PeriodicRay.periodic (hXr s hsI))
    (fun a ha b hb hab => mul_left_cancel₀ hw.ne' (hinj _ (hmul ha) _ (hmul hb) hab)) hg hzX
  have hgI : ∀ s ∈ Ioo 0 width, g s ∈ Ioo (0 : ℝ) 1 := by
    intro s hsw
    have hsI := Ioo_subset_Icc_self hsw
    have ha : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hwidth.le⟩
    have hb : width ∈ Icc 0 width := ⟨hwidth.le, le_rfl⟩
    have hne0 : g s ≠ g 0 := fun h => hsw.1.ne' (hg.injOn hsI ha h)
    have hne1 : g s ≠ g width := fun h => hsw.2.ne (hg.injOn hsI hb h)
    have hm := hg.mapsTo hsI
    rcases hendsX with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0] at hne0 <;> rw [e1] at hne1
    · exact ⟨lt_of_le_of_ne hm.1 hne0.symm, lt_of_le_of_ne hm.2 hne1⟩
    · exact ⟨lt_of_le_of_ne hm.1 hne1.symm, lt_of_le_of_ne hm.2 hne0⟩
  have hzl : ∀ s ∈ Ioo 0 width, FollowsImageLaw v (z s) := fun s hsw => by
    rw [hzx s (Ioo_subset_Icc_self hsw)]
    exact (hXg _ (hgI s hsw)).law.timeShift _
  have hscale : BijOn (fun q => w * q) (Icc (0 : ℝ) 1) (Icc 0 w) := by
    refine ⟨fun q hq => hmul hq, fun a _ b _ hab => mul_left_cancel₀ hw.ne' hab, fun s hsI => ?_⟩
    exact ⟨s / w, ⟨div_nonneg hsI.1 hw.le, (div_le_one hw).mpr hsI.2⟩, mul_div_cancel₀ s hw.ne'⟩
  -- the straight family runs through the same orbits
  have hzK : ∀ s ∈ Icc 0 width, range (timeShift (z s)) = range (timeShift (x (w * g s))) :=
    fun s hsI => by
      rw [hzx s hsI]
      ext y
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c + φ s, ContinuousMap.ext fun u => ?_⟩
        change X (g s) (u + (c + φ s)) = X (g s) (u + c + φ s)
        rw [add_assoc]
      · rintro ⟨c, rfl⟩
        refine ⟨c - φ s, ContinuousMap.ext fun u => ?_⟩
        change X (g s) (u + (c - φ s) + φ s) = x (w * g s) (u + c)
        rw [add_assoc, sub_add_cancel]
  have hzno : ∀ s ∈ Ioo 0 width, ∀ k,
      ¬ Carries v L (range (timeShift (z s))) (rows k).contact := fun s hsw k => by
    rw [hzK s (Ioo_subset_Icc_self hsw)]
    exact hno _ (hmul' (hgI s hsw)) k
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hwidth.le⟩
  have hzC : ∀ s ∈ Icc 0 width, z s ∈ connectedComponentIn (rays v L) (x 0) := fun s hsI => by
    have h2 := hxC _ (hmul (hg.mapsTo hsI))
    have h3 : z s = shiftPath (x (w * g s)) (φ s) := hzx s hsI
    rw [h3, connectedComponentIn_eq h2]
    exact mem_connectedComponentIn_shift (fun d => periodicRay_shiftPath (hrays _
      (hmul (hg.mapsTo hsI))) d) (φ s)
  have hzcomp : connectedComponentIn (rays v L) (z 0) = connectedComponentIn (rays v L) (x 0) :=
    (connectedComponentIn_eq (hzC 0 h0w)).symm
  have hfull := full_straight_band hv hwidth hz hzr hzl hgood
  obtain ⟨endRow, hdata⟩ := opticalBandData_of_straight hs clock hji hc hi hj hx hrays hKeq hinj
    hdis h0 h1 hband hz (hscale.comp hg) hzX
    (incoming v hv hs L hL clock n rows census proper z width hband hz hzr hzl hfull)
    hzno hfull (fun s hsI => hzcomp ▸ hzC s hsI)
    (fun y hy k hk => (hopt k (carries_of_subset (hCorb y (hzcomp ▸ hy)) hk)).2)
  exact ⟨z, width, endRow, hdata⟩

end HearingTetrahedra.Wave.OrbitCover
