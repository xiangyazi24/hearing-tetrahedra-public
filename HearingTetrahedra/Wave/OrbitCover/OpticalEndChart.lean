import HearingTetrahedra.Wave.OrbitCover.OpticalBandReduction

/-!
# One sided charts from a family that fills a neighbourhood of its end

A continuous family of periodic paths, different modulo time shifts, that contains all paths of
a set near its end is a one sided chart: near its other members the family is also complete,
because the orbits of the remaining parameters form a compact set.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {R : Set Path} {L : ℝ} {y : Path} {cf : ℝ → Path}

/-- Time shifts depend continuously on the path and on the shift. -/
theorem continuous_timeShift_pair : Continuous fun z : Path × ℝ => timeShift z.1 z.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun z : (Path × ℝ) × ℝ => z.1.1 (z.2 + z.1.2)
  fun_prop

/-- **A one sided chart from a family that fills a neighbourhood of its end.** -/
theorem exists_bandChart_of_end (hL : 0 < L) {S : ℝ} (hS : 0 < S)
    (cont : ContinuousOn cf (Ico 0 S)) (zero : cf 0 = y) (mem : ∀ s ∈ Ico 0 S, cf s ∈ R)
    (per : ∀ s ∈ Ico 0 S, Function.Periodic (cf s) L)
    (inj : ∀ s ∈ Ico 0 S, ∀ t ∈ Ico 0 S, cf t ∈ range (timeShift (cf s)) → s = t)
    (near : ∀ S₁ ∈ Ioc 0 S, ∀ᶠ z in 𝓝 y, z ∈ R →
      ∃ s ∈ Ico 0 S₁, z ∈ range (timeShift (cf s))) :
    ∃ c, BandChart R (Ico 0 1) y c := by
  have hS₀ : 0 < S / 2 := half_pos hS
  obtain ⟨O, hO, Oopen, yO⟩ := eventually_nhds_iff.mp (near (S / 2) ⟨hS₀, by linarith⟩)
  obtain ⟨T, hT, hTS, hTO⟩ : ∃ T, 0 < T ∧ T ≤ S / 2 ∧ ∀ s ∈ Ico 0 T, cf s ∈ O := by
    have h1 : ∀ᶠ s in 𝓝[Ico 0 S] 0, cf s ∈ O :=
      (cont 0 ⟨le_rfl, hS⟩).eventually (Oopen.mem_nhds (by rwa [zero]))
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨min r (S / 2), lt_min hr hS₀, min_le_right _ _, fun s hs => ?_⟩
    have h3 := hs.2.trans_le (min_le_left _ _)
    have h4 := hs.2.trans_le (min_le_right _ _)
    exact h2 (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]) ⟨hs.1, by linarith⟩
  have scale (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : T * s ∈ Ico 0 T :=
    ⟨mul_nonneg hT.le hs.1, by
      have h1 := mul_lt_mul_of_pos_left hs.2 hT
      rwa [mul_one] at h1⟩
  have scale' (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : T * s ∈ Ico 0 S :=
    ⟨(scale s hs).1, by linarith [(scale s hs).2]⟩
  refine ⟨fun s => cf (T * s),
    { cont := cont.comp (continuous_const.mul continuous_id).continuousOn scale'
      zero := by rw [mul_zero, zero]
      mem := fun s hs => mem _ (scale' s hs)
      inj := fun s hs t ht h =>
        mul_left_cancel₀ hT.ne' (inj _ (scale' s hs) _ (scale' t ht) h)
      fill := fun U hU s hs => ?_ }⟩
  -- the orbits of the other parameters
  set C : Set ℝ := Icc 0 (S / 2) ∩ {t | t / T ∈ U ∧ t / T < 1}ᶜ with hC
  have Ccompact : IsCompact C := by
    have h1 : Continuous fun t : ℝ => t / T := continuous_id.div_const T
    have h2 : IsOpen {t : ℝ | t / T ∈ U ∧ t / T < 1} :=
      (hU.preimage h1).inter (isOpen_lt h1 continuous_const)
    exact isCompact_Icc.inter_right h2.isClosed_compl
  set K : Set Path := (fun z : ℝ × ℝ => timeShift (cf z.1) z.2) '' (C ×ˢ Icc 0 L) with hK
  have Kclosed : IsClosed K := by
    have h1 : ContinuousOn (fun z : ℝ × ℝ => (cf z.1, z.2)) (C ×ˢ Icc 0 L) :=
      (cont.comp continuous_fst.continuousOn fun z hz =>
        ⟨hz.1.1.1, by linarith [hz.1.1.2]⟩).prodMk continuous_snd.continuousOn
    exact ((Ccompact.prod isCompact_Icc).image_of_continuousOn
      (continuous_timeShift_pair.comp_continuousOn h1)).isClosed
  have hs1 := hs.2
  have hnot : cf (T * s) ∉ K := by
    rintro ⟨⟨t, a⟩, ⟨ht, -⟩, h1⟩
    have h2 := inj t ⟨ht.1.1, by linarith [ht.1.2]⟩ (T * s) (scale' s hs1) ⟨a, h1⟩
    refine ht.2 ?_
    change t / T ∈ U ∧ t / T < 1
    rw [h2, mul_div_cancel_left₀ _ hT.ne']
    exact ⟨hs.1, hs1.2⟩
  filter_upwards [Kclosed.isOpen_compl.mem_nhds hnot, Oopen.mem_nhds (hTO _ (scale s hs1))]
    with z hzK hzO hzR
  obtain ⟨t, ht, a, rfl⟩ := hO z hzO hzR
  have ht' : t ∈ Ico 0 S := ⟨ht.1, by linarith [ht.2]⟩
  have h1 : t / T ∈ U ∧ t / T < 1 := by
    by_contra hcon
    refine hzK ⟨(t, toIcoMod hL 0 a), ⟨⟨⟨ht.1, ht.2.le⟩, hcon⟩, ?_⟩, ?_⟩
    · have h2 := toIcoMod_mem_Ico hL 0 a
      rw [zero_add] at h2
      exact Ico_subset_Icc_self h2
    · have h2 := timeShift_int_mul (per t ht') (toIcoMod hL 0 a) (toIcoDiv hL 0 a)
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul] at h2
      exact h2.symm
  refine ⟨t / T, ⟨h1.1, div_nonneg ht.1 hT.le, h1.2⟩, a, ?_⟩
  rw [mul_div_cancel₀ _ hT.ne']

/-- A chart at a time shift of a path gives a chart at the path. -/
theorem BandChart.unshift {J : Set ℝ} {c : ℝ → Path} {a : ℝ}
    (h : BandChart R J (timeShift y a) c) (hR : ∀ z ∈ R, ∀ b, timeShift z b ∈ R) :
    BandChart R J y fun s => timeShift (c s) (-a) := by
  have back (z : Path) (b : ℝ) : timeShift (timeShift z b) (-b) = z :=
    ContinuousMap.ext fun u => by
      rw [timeShift_apply, timeShift_apply, neg_add_cancel_right]
  have cs (b : ℝ) : Continuous fun z : Path => timeShift z b :=
    continuous_timeShift_pair.comp (continuous_id.prodMk continuous_const)
  refine
    { cont := (cs (-a)).comp_continuousOn h.cont
      zero := by rw [h.zero, back]
      mem := fun s hs => hR _ (h.mem s hs) _
      inj := fun s hs t ht hst => ?_
      fill := fun U hU s hs => ?_ }
  · obtain ⟨b, hb⟩ := hst
    refine h.inj s hs t ht ⟨b, ContinuousMap.ext fun u => ?_⟩
    have h1 := congrArg (fun z : Path => z (u + a)) hb
    simp only [timeShift_apply] at h1
    rw [add_neg_cancel_right] at h1
    rw [timeShift_apply, ← h1]
    congr 1
    ring
  · have h1 : Tendsto (fun z : Path => timeShift z a) (𝓝 (timeShift (c s) (-a))) (𝓝 (c s)) := by
      have h2 := (cs a).tendsto (timeShift (c s) (-a))
      have h3 := back (c s) (-a)
      rw [neg_neg] at h3
      rwa [h3] at h2
    filter_upwards [h1.eventually (h.fill U hU s hs)] with z hz hzR
    obtain ⟨t, ht, b, hb⟩ := hz (hR z hzR a)
    refine ⟨t, ht, b, ContinuousMap.ext fun u => ?_⟩
    have h2 := congrArg (fun x : Path => x (u - a)) hb
    simp only [timeShift_apply] at h2 ⊢
    rw [sub_add_cancel] at h2
    rw [← h2]
    congr 1
    ring

end HearingTetrahedra.Wave.OrbitCover
