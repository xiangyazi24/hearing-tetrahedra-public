import HearingTetrahedra.Wave.OrbitCover.OpticalBandReduction
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctFamily

/-!
# A band of orbits and its reverse are disjoint

A component of the periodic rays consists of the orbits of an arc of rays, different parameters
giving different orbits. If the reversed path of the first ray is not one of its time shifts, no
reversed ray of the component belongs to the component. Otherwise reversal would be an involution
of the arc with exactly one fixed orbit, inside the arc, while the rays near a ray that runs back on
itself either all belong to its orbit or contain a whole family of rays that run back on
themselves.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

private theorem orbit_symm {y z : Path} (h : z ∈ range (timeShift y)) :
    y ∈ range (timeShift z) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨-a, ContinuousMap.ext fun u => ?_⟩
  change y (u + -a + a) = y u
  rw [neg_add_cancel_right]

private theorem orbit_trans {x y z : Path} (h : z ∈ range (timeShift y))
    (h' : y ∈ range (timeShift x)) : z ∈ range (timeShift x) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, ContinuousMap.ext fun u => congrArg x (add_assoc u a b).symm⟩

private theorem orbit_reverse {y z : Path} (h : z ∈ range (timeShift y)) :
    reversePath z ∈ range (timeShift (reversePath y)) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨-a, ContinuousMap.ext fun u => ?_⟩
  change y (-(u + -a)) = y (-u + a)
  rw [neg_add, neg_neg]

private theorem reverse_reverse (y : Path) : reversePath (reversePath y) = y :=
  ContinuousMap.ext fun u => congrArg y (neg_neg u)

private theorem continuous_reversePath' : Continuous (reversePath : Path → Path) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk continuous_snd.neg)

private theorem continuous_shift_pair :
    Continuous fun p : Path × ℝ => timeShift p.1 p.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_snd.comp continuous_fst)))

/-- **An involution of an interval.** If every path of an arc is reversed into the orbit of a path
of the arc, and the first path is not, up to a shift, its own reverse, then exactly one orbit of
the arc is its own reverse, and it lies inside the arc. -/
theorem exists_unique_selfReverse {w : ℝ} (hL : 0 < L) (hw : 0 < w) {x : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 w)) (hper : ∀ s ∈ Icc 0 w, Function.Periodic (x s) L)
    (hinj : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t)
    (hrev : ∀ s ∈ Icc 0 w, ∃ t ∈ Icc 0 w, reversePath (x s) ∈ range (timeShift (x t)))
    (h0 : reversePath (x 0) ∉ range (timeShift (x 0))) :
    ∃ s ∈ Ioo 0 w, reversePath (x s) ∈ range (timeShift (x s)) ∧
      ∀ t ∈ Icc 0 w, reversePath (x t) ∈ range (timeShift (x t)) → t = s := by
  choose! σ hσI hσ using hrev
  have huniq {s t : ℝ} (hs : s ∈ Icc 0 w) (ht : t ∈ Icc 0 w)
      (h : reversePath (x s) ∈ range (timeShift (x t))) : σ s = t :=
    hinj _ (hσI s hs) _ ht (orbit_trans (orbit_symm h) (hσ s hs))
  have hinv {s : ℝ} (hs : s ∈ Icc 0 w) : σ (σ s) = s := by
    refine huniq (hσI s hs) hs ?_
    have h1 := orbit_reverse (hσ s hs)
    rw [reverse_reverse] at h1
    exact orbit_symm h1
  have hσinj : InjOn σ (Icc 0 w) := fun s hs t ht h => by rw [← hinv hs, h, hinv ht]
  have hσc : ContinuousOn σ (Icc 0 w) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hx' : Continuous fun s : Icc (0 : ℝ) w => x s.1 := hx.domRestrict
    refine continuous_iff_isClosed.mpr fun F hF => ?_
    set E : Set (Icc (0 : ℝ) w × Icc (0 : ℝ) w × Icc (0 : ℝ) L) :=
      {p | timeShift (x p.2.1.1) p.2.2.1 = reversePath (x p.1.1) ∧ p.2.1.1 ∈ F} with hE
    have hEc : IsClosed E := by
      refine IsClosed.inter (isClosed_eq ?_ ?_) (hF.preimage (by fun_prop))
      · exact continuous_shift_pair.comp ((hx'.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
      · exact continuous_reversePath'.comp (hx'.comp continuous_fst)
    have himage : (Icc 0 w).domRestrict σ ⁻¹' F = Prod.fst '' E := by
      ext s
      constructor
      · intro hs
        obtain ⟨a, ha⟩ := hσ s.1 s.2
        have hp : Function.Periodic (timeShift (x (σ s.1))) L := fun b =>
          ContinuousMap.ext fun u => by
            change x (σ s.1) (u + (b + L)) = x (σ s.1) (u + b)
            rw [← add_assoc]
            exact hper _ (hσI _ s.2) _
        obtain ⟨a', ha', hae⟩ := hp.exists_mem_Ico₀ hL a
        exact ⟨(s, ⟨σ s.1, hσI _ s.2⟩, ⟨a', Ico_subset_Icc_self ha'⟩),
          ⟨hae.symm.trans ha, hs⟩, rfl⟩
      · rintro ⟨⟨s', t, a⟩, ⟨h1, h2⟩, rfl⟩
        change σ s'.1 ∈ F
        rwa [huniq s'.2 t.2 ⟨a.1, h1⟩]
    rw [himage]
    exact (hEc.isCompact.image continuous_fst).isClosed
  have h0I : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have hwI : w ∈ Icc 0 w := ⟨hw.le, le_rfl⟩
  have hσ0 : σ 0 ≠ 0 := fun h => h0 (by
    have h1 := hσ 0 h0I
    rwa [h] at h1)
  have hanti : StrictAntiOn σ (Icc 0 w) := by
    rcases hσc.strictMonoOn_of_injOn_Icc' hw.le hσinj with hmono | hanti
    · exfalso
      have h1 := hσI 0 h0I
      have h2 : 0 < σ 0 := lt_of_le_of_ne h1.1 (Ne.symm hσ0)
      have h3 := hmono h0I h1 h2
      rw [hinv h0I] at h3
      linarith
    · exact hanti
  obtain ⟨s, hs, hfix⟩ : ∃ s ∈ Icc 0 w, σ s - s = 0 := by
    have hcont : ContinuousOn (fun s => σ s - s) (Icc 0 w) := hσc.sub continuousOn_id
    have h1 := intermediate_value_Icc' hw.le hcont
    exact h1 ⟨by linarith [(hσI w hwI).2], by linarith [(hσI 0 h0I).1]⟩
  have hfix' : σ s = s := sub_eq_zero.mp hfix
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hσ0 (h ▸ hfix'), lt_of_le_of_ne hs.2 fun h => ?_⟩, ?_,
    fun t ht h => ?_⟩
  · rw [h] at hfix'
    have h1 := hanti h0I hwI hw
    rw [hfix'] at h1
    exact absurd (hσI 0 h0I).2 (not_le.mpr h1)
  · have h1 := hσ s hs
    rwa [hfix'] at h1
  · have h1 := huniq ht ht h
    rcases lt_trichotomy t s with hlt | heq | hlt
    · have h2 := hanti ht hs hlt
      rw [h1, hfix'] at h2
      linarith
    · exact heq
    · have h2 := hanti hs ht hlt
      rw [h1, hfix'] at h2
      linarith

/-- **A band and its reverse are disjoint.** Let the component of the ray `x 0` consist of the
orbits of the rays `x s` with `0 ≤ s ≤ w`, all different, and let every ray `x s` with `0 < s < w`
that is a time shift of its reverse follow the image law, meet no active edge and at most two faces
at a time, and visit the interior.
If the reverse of `x 0` is not a time shift of `x 0`, then no `x s` is a time shift of the reverse
of an `x t`. -/
theorem reverse_not_mem_band (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {w : ℝ} (hw : 0 < w) {x : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 w)) (hrays : ∀ s ∈ Icc 0 w, x s ∈ rays v L)
    (hinj : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, x t ∈ range (timeShift (x s)) → s = t)
    (hcomp : ∀ z ∈ connectedComponentIn (rays v L) (x 0), ∃ t ∈ Icc 0 w,
      z ∈ range (timeShift (x t)))
    (hself : ∀ s ∈ Ioo 0 w, reversePath (x s) ∈ range (timeShift (x s)) →
      FollowsImageLaw v (x s) ∧ (∀ t, ¬ ActiveContact v (x s t)) ∧
        (∀ t, (contactFaces v (x s t)).card ≤ 2) ∧ ∃ t, ∀ k, 0 < bary v k (x s t))
    (h0 : reversePath (x 0) ∉ range (timeShift (x 0))) :
    ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w, reversePath (x s) ∉ range (timeShift (x t)) := by
  intro s₁ hs₁ t₁ ht₁ hmeet
  have h0I : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have hxC : ∀ s ∈ Icc 0 w, x s ∈ connectedComponentIn (rays v L) (x 0) := fun s hs =>
    (isPreconnected_Icc.image x hx).subset_connectedComponentIn ⟨0, h0I, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hrays u hu) ⟨s, hs, rfl⟩
  have orbitC {y z : Path} (hy : y ∈ connectedComponentIn (rays v L) (x 0))
      (hz : z ∈ range (timeShift y)) : z ∈ connectedComponentIn (rays v L) (x 0) := by
    have hyr := connectedComponentIn_subset _ _ hy
    rw [connectedComponentIn_eq hy]
    refine (isPreconnected_range (continuous_shift_pair.comp
      (continuous_const.prodMk continuous_id))).subset_connectedComponentIn (mem_range.mpr
        ⟨0, ContinuousMap.ext fun u => congrArg y (add_zero u)⟩) ?_ hz
    rintro _ ⟨a, rfl⟩
    exact periodicRay_shiftPath hyr a
  -- the component is its own reverse
  have hrev : ∀ s ∈ Icc 0 w, ∃ t ∈ Icc 0 w, reversePath (x s) ∈ range (timeShift (x t)) := by
    intro s hs
    refine hcomp _ ?_
    have h1 : reversePath (x s₁) ∈ connectedComponentIn (rays v L) (x 0) :=
      orbitC (hxC t₁ ht₁) hmeet
    rw [connectedComponentIn_eq h1]
    refine (isPreconnected_Icc.image (fun s => reversePath (x s))
      (continuous_reversePath'.comp_continuousOn hx)).subset_connectedComponentIn
      ⟨s₁, hs₁, rfl⟩ ?_ ⟨s, hs, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact periodicRay_reversePath (hrays u hu)
  obtain ⟨s, hsw, hsrev, honly⟩ := exists_unique_selfReverse hL hw hx
    (fun s hs => PeriodicRay.periodic (hrays s hs)) hinj hrev h0
  have hsI := Ioo_subset_Icc_self hsw
  -- move the origin of time to an interior position
  obtain ⟨hlaw, hact, hcard, t₀, ht₀⟩ := hself s hsw hsrev
  set y := timeShift (x s) t₀ with hydef
  have hyo : y ∈ range (timeShift (x s)) := ⟨t₀, rfl⟩
  have hyray : PeriodicRay v L y := periodicRay_shiftPath (hrays s hsI) t₀
  have hylaw : FollowsImageLaw v y := fun t => by
    obtain ⟨N, hN, δ, hδ, h⟩ := hlaw (t + t₀)
    refine ⟨N, hN, δ, hδ, fun a ha b hb => ?_⟩
    have h1 := h (a + t₀) ⟨by linarith [ha.1], by linarith [ha.2]⟩ (b + t₀)
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rwa [add_sub_add_right_eq_sub] at h1
  have hyin : ∀ k, 0 < bary v k (y 0) := by
    change ∀ k, 0 < bary v k (x s (0 + t₀))
    rwa [zero_add]
  have hyrev : reversePath y ∈ range (timeShift y) :=
    orbit_trans (orbit_reverse hyo) (orbit_trans hsrev (orbit_symm hyo))
  rcases selfReverse_dichotomy hv hs hL hle hyray hylaw (fun t => hact _)
    (fun t => hcard _) hyin hyrev with hiso | ⟨e, p, r, r', Z, he, -, hpe, hr, hr', hZc,
      hZ0, hZ⟩
  · -- the neighbouring rays of the arc are not time shifts of the ray
    have h1 : Tendsto (fun s' => timeShift (x s') t₀) (𝓝[>] s) (𝓝 y) := by
      have h2 : ContinuousAt x s := hx.continuousAt (Icc_mem_nhds hsw.1 hsw.2)
      have h3 : ContinuousAt (fun s' => timeShift (x s') t₀) s :=
        (continuous_shift_pair.comp (continuous_id.prodMk continuous_const)).continuousAt.comp h2
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨s', ⟨h2, h3⟩, h4⟩ := ((h1.eventually hiso).and
      (Ioo_mem_nhdsGT hsw.2)).and self_mem_nhdsWithin |>.exists
    have hs'I : s' ∈ Icc 0 w := ⟨hsI.1.trans h3.1.le, h3.2.le⟩
    have h5 := h2 (periodicRay_shiftPath (hrays s' hs'I) t₀)
    have h6 : x s' ∈ range (timeShift (x s)) :=
      orbit_trans (orbit_symm ⟨t₀, rfl⟩) (orbit_trans h5 hyo)
    exact h3.1.ne (hinj s hsI s' hs'I h6)
  · obtain ⟨b, hb, hnot⟩ := exists_not_mem_orbit hL hyray hyin he hpe hr hr' fun b hb =>
      (hZ b hb).2.2
    have hZC : Z b ∈ connectedComponentIn (rays v L) (x 0) := by
      have h1 := orbitC (hxC s hsI) hyo
      rw [connectedComponentIn_eq h1]
      refine (isPreconnected_Ioo.image Z hZc).subset_connectedComponentIn
        ⟨0, ⟨by linarith, hr⟩, hZ0⟩ ?_ ⟨b, hb, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (hZ u hu).1
    obtain ⟨t, ht, hbt⟩ := hcomp _ hZC
    have h1 : reversePath (x t) ∈ range (timeShift (x t)) :=
      orbit_trans (orbit_reverse (orbit_symm hbt)) (orbit_trans (hZ b hb).2.1 hbt)
    have h2 := honly t ht h1
    rw [h2] at hbt
    exact hnot (orbit_trans hbt (orbit_symm hyo))

end HearingTetrahedra.Wave.OrbitCover
