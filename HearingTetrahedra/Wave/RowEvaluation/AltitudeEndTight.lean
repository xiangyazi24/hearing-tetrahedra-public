import HearingTetrahedra.Wave.RowEvaluation.OpticalEndSections
import HearingTetrahedra.Wave.RowEvaluation.EndReadingStatements

/-!
# A tight end section about the end ray of a band

One end of a straight band, at a base time inside the straight window. For every bound on the
sizes there is a flat section with even profile about the end ray whose passing rays stay close to
the end ray, and which is passed by every ray that stays in a fixed neighbourhood of the end ray
and meets the support of its weight. The radius of this neighbourhood does not depend on the
section, so the construction serves every end section of a band, optical or tied.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- A compact set of paths of period `L` that does not contain a path of period `L` stays at a
positive distance from it, measured over one period. -/
private theorem exists_period_gap (hL : 0 < L) {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) {G : α → Path} (hG : Continuous G) {y0 : Path}
    (hper : ∀ a ∈ S, Function.Periodic (G a) L) (hy0 : Function.Periodic y0 L)
    (hne : ∀ a ∈ S, G a ≠ y0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ S, ¬ ∀ t ∈ Icc 0 L, dist (G a t) (y0 t) ≤ r := by
  let res : Path → C(Icc (0 : ℝ) L, Point) := fun y => y.restrict (Icc 0 L)
  have : CompactSpace (Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hres : Continuous res := ContinuousMap.continuous_restrict _
  let h : α → ℝ := fun a => dist (res (G a)) (res y0)
  have hh : Continuous h := (hres.comp hG).dist continuous_const
  have hpos : ∀ a ∈ S, 0 < h a := fun a ha => by
    refine dist_pos.mpr fun heq => hne a ha (ContinuousMap.ext fun t => ?_)
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hL t 0
    rw [zero_add] at hn
    have h1 := DFunLike.congr_fun heq ⟨t + n • L, hn.1, hn.2.le⟩
    change G a (t + n • L) = y0 (t + n • L) at h1
    rwa [(hper a ha).zsmul n t, hy0.zsmul n t] at h1
  rcases S.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun a ha => by simp [h0] at ha⟩
  obtain ⟨a₀, ha₀, hmin⟩ := hS.exists_isMinOn h0 hh.continuousOn
  refine ⟨h a₀ / 2, half_pos (hpos a₀ ha₀), fun a ha hclose => ?_⟩
  have h1 : h a ≤ h a₀ / 2 :=
    (ContinuousMap.dist_le (half_pos (hpos a₀ ha₀)).le).mpr fun t => hclose t t.2
  have h2 : h a₀ ≤ h a := hmin ha
  linarith [hpos a₀ ha₀]

private theorem exists_frame {e n : Point} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (ho : ⟪n, e⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Point, b 0 = e ∧ b 1 = n := by
  let f : Fin 3 → Point := ![e, n, 0]
  let s : Set (Fin 3) := {0, 1}
  have ho' : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact ho
  have hf : Orthonormal ℝ (s.domRestrict f) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rcases i with ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact he
      · exact hn
    · rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact ho'
      · exact ho
      · exact (hij rfl).elim
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Point = Fintype.card (Fin 3) by simp)
  exact ⟨b, hb 0 (Or.inl rfl), hb 1 (Or.inr rfl)⟩

private def endProfileFun (inner outer t : ℝ) : ℝ :=
  Real.smoothTransition ((outer ^ 2 - t ^ 2) / (outer ^ 2 - inner ^ 2))

private def endStepFun (τ S : ℝ) : ℝ := Real.smoothTransition ((S - τ / 4) / (τ / 8))

private theorem endStepFun_zero {τ S : ℝ} (hτ : 0 < τ) (h : S ≤ τ / 4) : endStepFun τ S = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem endStepFun_one {τ S : ℝ} (hτ : 0 < τ) (h : 3 * τ / 8 ≤ S) : endStepFun τ S = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private theorem endProfileFun_zero {inner outer t : ℝ} (hi : 0 ≤ inner) (hio : inner < outer)
    (ht : outer ≤ |t|) : endProfileFun inner outer t = 0 := by
  have h1 : inner ^ 2 < outer ^ 2 := pow_lt_pow_left₀ hio hi two_ne_zero
  have h2 : outer ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (hi.trans hio.le) ht 2
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem endProfileFun_one {inner outer t : ℝ} (hi : 0 ≤ inner) (hio : inner < outer)
    (ht : |t| ≤ inner) : endProfileFun inner outer t = 1 := by
  have h1 : inner ^ 2 < outer ^ 2 := pow_lt_pow_left₀ hio hi two_ne_zero
  have h2 : t ^ 2 ≤ inner ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- **A tight end section.** Let the members of the band run straight during a window
`[T, T + τ]`, and let the base time be the middle of the window. There is a radius `r₀` such that
for every `r₁` and every `size` there is a flat section with origin on the end member at the base
time, an even profile about the end member with support below `size`, a step within distance `size`
after the origin, and tight about the end member with the radii `r₀` and `r₁`. -/
theorem exists_tight_endSection {z : ℝ → Path} (hz : Continuous z) {width d₀ T₀ τ : ℝ}
    {e n : Point} (E : BandEnd v z width d₀ T₀ τ e n) (hL : 0 < L) {R : Set Path}
    (hR : IsCompact R) (hRrays : R ⊆ rays v L)
    (hcover : ∀ y ∈ rays v L, y ∈ R ∨ ∃ s ∈ Icc 0 width, ∃ c, y = timeShift (z s) c)
    (hdisj : ∀ y ∈ R, ∀ s ∈ Icc 0 width, ∀ c, y ≠ timeShift (z s) c)
    (hrays : ∀ s ∈ Icc 0 width, ∀ c, timeShift (z s) c ∈ rays v L)
    (hinj : ∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width, z t ∈ range (timeShift (z s)) → s = t)
    (hprim : ∀ s ∈ Icc 0 width, ∀ c, timeShift (z s) c = z s → ∃ k : ℤ, c = (k : ℝ) * L) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁ : ℝ, 0 < r₁ → ∀ size : ℝ, 0 < size →
    ∃ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ),
      EndProfile P inner outer ∧ outer < size ∧ outer < width / 2 ∧
      P.origin = z 0 (T₀ + τ / 2) ∧ P.frame 0 = e ∧ P.frame 1 = n ∧
      (∀ s ≤ 0, P.step s = 0) ∧ (∀ s, size ≤ s → P.step s = 1) ∧
      (∀ y ∈ X.passing, ∃ s ∈ Icc 0 width, y ∈ range (timeShift (z s))) ∧
      0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, FlatSection v L η X P ∧
        TightSection X P (timeShift (z 0) (T₀ + τ / 2)) η r₀ r₁ := by
  have hw : 0 < width := E.strip_pos.trans_le E.strip_le
  have hτ := E.window_pos
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = T₀ + τ / 2 := ⟨_, rfl⟩
  rw [← hT]
  -- the straight flight about the base time
  have h0s : (0 : ℝ) ∈ Icc 0 d₀ := ⟨le_rfl, E.strip_pos.le⟩
  have hTw : T ∈ Icc T₀ (T₀ + τ) := ⟨by linarith, by linarith⟩
  have hflight : ∀ s ∈ Icc 0 d₀, ∀ t ∈ Icc T₀ (T₀ + τ),
      z s t = z 0 T + (t - T) • e + s • n := fun s hs t ht => by
    rw [E.straight s hs t ht, E.straight 0 h0s T hTw, zero_smul, add_zero]
    module
  have hper (s : ℝ) (hs : s ∈ Icc 0 width) : Function.Periodic (z s) L := by
    have h0 : timeShift (z s) 0 = z s :=
      ContinuousMap.ext fun u => by rw [timeShift_apply, add_zero]
    have h := PeriodicRay.periodic (hrays s hs 0)
    rwa [h0] at h
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  let y0 : Path := timeShift (z 0) T
  have hy0per : Function.Periodic y0 L := PeriodicRay.periodic (hrays 0 h0w T)
  let F : ℝ × ℝ → Path := fun p => timeShift (z p.1) p.2
  have hF : Continuous F := continuous_altitudePhaseFamily hz
  obtain ⟨κ, hκ, hκd, hκτ, hκL⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ d₀ ∧ κ ≤ τ / 8 ∧ κ ≤ L / 4 := by
    refine ⟨min (min d₀ (τ / 8)) (L / 4), lt_min (lt_min E.strip_pos (by linarith))
      (by linarith), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  -- members away from the end ray stay away from it
  obtain ⟨r₂, hr₂, hgap⟩ := exists_period_gap (y0 := y0) hL
    (S := (Icc 0 width ×ˢ Icc (T - L / 2) (T + L / 2)) ∩
      {p : ℝ × ℝ | κ ≤ p.1 ∨ κ ≤ |p.2 - T|})
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const continuous_fst).union
        (isClosed_le continuous_const (continuous_snd.sub continuous_const).abs))) hF
    (fun p hp => PeriodicRay.periodic (hrays p.1 hp.1.1 p.2)) hy0per (by
      rintro ⟨s, c⟩ ⟨⟨hs, hc⟩, hfar⟩ heq
      change timeShift (z s) c = timeShift (z 0) T at heq
      have hs0 : s = 0 := by
        refine hinj s hs 0 h0w ⟨c - T, ContinuousMap.ext fun u => ?_⟩
        have h' := DFunLike.congr_fun heq (u - T)
        change z s (u - T + c) = z 0 (u - T + T) at h'
        rw [sub_add_cancel] at h'
        change z s (u + (c - T)) = z 0 u
        rw [← h']
        congr 1
        ring
      subst s
      have hshift : timeShift (z 0) (c - T) = z 0 := by
        refine ContinuousMap.ext fun u => ?_
        have h' := DFunLike.congr_fun heq (u - T)
        change z 0 (u - T + c) = z 0 (u - T + T) at h'
        rw [sub_add_cancel] at h'
        change z 0 (u + (c - T)) = z 0 u
        rw [← h']
        congr 1
        ring
      obtain ⟨k, hk⟩ := hprim 0 h0w _ hshift
      have hk0 : k = 0 := by
        have hlo : (-1 : ℝ) < k := by
          refine lt_of_mul_lt_mul_right ?_ hL.le
          rw [← hk]
          linarith [hc.1]
        have hhi : (k : ℝ) < 1 := by
          refine lt_of_mul_lt_mul_right ?_ hL.le
          rw [← hk]
          linarith [hc.2]
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hlo
        have h2 : k < 1 := by exact_mod_cast hhi
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      rcases hfar with h | h
      · exact absurd h (not_le.mpr hκ)
      · rw [hk, abs_zero] at h
        exact absurd h (not_le.mpr hκ))
  obtain ⟨r₃, hr₃, hgapR⟩ := exists_period_gap (y0 := y0) hL (S := R) hR (G := fun y => y)
    continuous_id (fun y hy => PeriodicRay.periodic (hRrays hy)) hy0per
    (fun y hy h => hdisj y hy 0 h0w T h)
  refine ⟨min r₂ r₃, lt_min hr₂ hr₃, fun r₁ hr₁ size hsize => ?_⟩
  -- the members close to the end member
  obtain ⟨σ, hσ, hσd, hσz⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ width ∧
      ∀ s ∈ Icc 0 σ, ∀ t, dist (z s t) (z 0 t) ≤ r₁ / 2 := by
    have huc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 L, dist (z s t) (z 0 t) < r₁ / 2 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun p : ℝ × ℝ => dist (z p.1 p.2) (z 0 p.2) :=
        (continuous_eval.comp ((hz.comp continuous_fst).prodMk continuous_snd)).dist
          ((z 0).continuous.comp continuous_snd)
      refine hc.continuousAt.eventually_lt_const ?_
      simpa using half_pos hr₁
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.mp huc
    refine ⟨min (ρ / 2) width, lt_min (half_pos hρ) hw, min_le_right _ _, fun s hs t => ?_⟩
    have hsw : s ∈ Icc 0 width := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    have hsρ : dist s 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_left (ρ / 2) width)]
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hL t 0
    rw [zero_add] at hm
    have h1 := h hsρ (t + m • L) ⟨hm.1, hm.2.le⟩
    rw [(hper s hsw).zsmul m t, (hper 0 h0w).zsmul m t] at h1
    exact h1.le
  obtain ⟨τ₀, hτ₀, hτ₀τ, hτ₀L, hτ₀s, hτ₀r⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ / 4 ∧ τ₀ ≤ L ∧
      τ₀ ≤ size ∧ τ₀ ≤ r₁ / 2 := by
    refine ⟨min (min (τ / 4) L) (min size (r₁ / 2)), lt_min (lt_min (by linarith) hL)
      (lt_min hsize (half_pos hr₁)), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨outer, houter, ho1, ho2, ho3, ho4⟩ : ∃ o : ℝ, 0 < o ∧ o < size ∧ o < width / 2 ∧
      2 * o ≤ d₀ ∧ 2 * o ≤ σ := by
    have hm : 0 < min (min size width) (min d₀ σ) :=
      lt_min (lt_min hsize hw) (lt_min E.strip_pos hσ)
    have h1 : min (min size width) (min d₀ σ) ≤ size := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min size width) (min d₀ σ) ≤ width :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h3 : min (min size width) (min d₀ σ) ≤ d₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : min (min size width) (min d₀ σ) ≤ σ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨min (min size width) (min d₀ σ) / 4, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  obtain ⟨d, hd, hdd, hod⟩ : ∃ d : ℝ, d = 2 * outer ∧ d ≤ d₀ ∧ outer < d :=
    ⟨2 * outer, rfl, ho3, by linarith⟩
  have hdw : d ≤ width := hdd.trans E.strip_le
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨inner, hinner, hio⟩ : ∃ i : ℝ, 0 < i ∧ i < outer :=
    ⟨outer / 2, by linarith, by linarith⟩
  obtain ⟨b, hb0, hb1⟩ := exists_frame E.unit_along E.unit_across E.orthogonal
  let P : SectionProfile :=
    { origin := z 0 T, frame := b, step := endStepFun τ₀, profile := endProfileFun inner outer }
  let base : Point × Point → ℝ := fun q =>
    P.profile (P.across q.1) * (P.step (P.along q.2) - P.step (P.along q.1))
  have halong : Continuous P.along := (continuous_id.sub continuous_const).inner continuous_const
  have hacross : Continuous P.across := (continuous_id.sub continuous_const).inner continuous_const
  have hstep : ContDiff ℝ ∞ (endStepFun τ₀) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hprof : ContDiff ℝ ∞ (endProfileFun inner outer) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hbase : ContDiff ℝ ∞ base := by
    have h1 : ContDiff ℝ ∞ P.along :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    have h2 : ContDiff ℝ ∞ P.across :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    exact (hprof.comp (h2.comp contDiff_fst)).mul
      ((hstep.comp (h1.comp contDiff_snd)).sub (hstep.comp (h1.comp contDiff_fst)))
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, a = T + τ₀ / 8 := ⟨_, rfl⟩
  obtain ⟨a₄, ha₄⟩ : ∃ a : ℝ, a = T + 5 * τ₀ / 8 := ⟨_, rfl⟩
  let passing : Set Path := F '' (Icc 0 d ×ˢ Icc a₁ a₄)
  let other : Set Path :=
    F '' (Icc d width ×ˢ Icc 0 L) ∪ F '' (Icc 0 d ×ˢ Icc a₄ (a₁ + L)) ∪ R
  have hsub (s : ℝ) (hs : s ∈ Icc 0 d) : s ∈ Icc 0 width := ⟨hs.1, hs.2.trans hdw⟩
  have hcov : rays v L ⊆ passing ∪ other := by
    intro y hy
    rcases hcover y hy with h | ⟨s, hs, c, rfl⟩
    · exact Or.inr (Or.inr h)
    rcases le_or_gt d s with hds | hsd
    · obtain ⟨c', hc', he'⟩ := timeShift_eq_compact_phase hL (hper s hs) c
      exact Or.inr (Or.inl (Or.inl ⟨(s, c'), ⟨⟨hds, hs.2⟩, hc'⟩, he'⟩))
    · have hmem := toIcoMod_mem_Ico hL a₁ c
      have he' : F (s, toIcoMod hL a₁ c) = timeShift (z s) c := by
        refine ContinuousMap.ext fun u => ?_
        change z s (u + toIcoMod hL a₁ c) = z s (u + c)
        rw [toIcoMod, ← add_sub_assoc]
        exact (hper s hs).sub_zsmul_eq _
      have hsI : s ∈ Icc 0 d := ⟨hs.1, hsd.le⟩
      rcases le_or_gt (toIcoMod hL a₁ c) a₄ with h | h
      · exact Or.inl ⟨(s, toIcoMod hL a₁ c), ⟨hsI, ⟨hmem.1, h⟩⟩, he'⟩
      · exact Or.inr (Or.inl (Or.inr
          ⟨(s, toIcoMod hL a₁ c), ⟨hsI, ⟨h.le, hmem.2.le⟩⟩, he'⟩))
  let X : RaySection v L :=
    { passing := passing
      other := other
      base := base
      compact_passing := (isCompact_Icc.prod isCompact_Icc).image hF
      compact_other := (((isCompact_Icc.prod isCompact_Icc).image hF).union
        ((isCompact_Icc.prod isCompact_Icc).image hF)).union hR
      passing_subset := by
        rintro _ ⟨⟨s, c⟩, ⟨hs, _⟩, rfl⟩
        exact hrays s (hsub s hs) c
      other_subset := by
        rintro _ ((⟨⟨s, c⟩, ⟨hs, _⟩, rfl⟩ | ⟨⟨s, c⟩, ⟨hs, _⟩, rfl⟩) | h)
        · exact hrays s ⟨hd0.trans hs.1, hs.2⟩ c
        · exact hrays s (hsub s hs) c
        · exact hRrays h
      cover := hcov
      smooth_base := hbase }
  have hvals (s c σ η : ℝ) (hs : s ∈ Icc 0 d) (hc : c ∈ Icc a₁ a₄) (hη : η ≤ τ₀ / 64)
      (hσ : σ ∈ Icc 0 η) :
      z s (σ + c) = z 0 T + (σ + c - T) • e + s • n ∧ z s (σ + c) ∈ tetrahedronInterior v := by
    have ht : σ + c ∈ Icc T₀ (T₀ + τ) :=
      ⟨by linarith [hσ.1, hc.1], by linarith [hσ.2, hc.2]⟩
    exact ⟨hflight s ⟨hs.1, hs.2.trans hdd⟩ _ ht, E.inside s ⟨hs.1, hs.2.trans hdd⟩ _ ht⟩
  have hcoord (s t : ℝ) :
      P.along (z 0 T + (t - T) • e + s • n) = t - T ∧
        P.across (z 0 T + (t - T) • e + s • n) = s := by
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, E.unit_along, one_pow]
    have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, E.unit_across, one_pow]
    have hne := E.orthogonal
    have hen : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact hne
    have hsub' : z 0 T + (t - T) • e + s • n - z 0 T = (t - T) • e + s • n := by
      rw [add_assoc, add_sub_cancel_left]
    constructor
    · change ⟪z 0 T + (t - T) • e + s • n - z 0 T, b 0⟫ = t - T
      rw [hsub', hb0, inner_add_left, real_inner_smul_left, real_inner_smul_left, hee, hne]
      ring
    · change ⟪z 0 T + (t - T) • e + s • n - z 0 T, b 1⟫ = s
      rw [hsub', hb1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hen, hnn]
      ring
  have hdist (η : ℝ) (hη : η ≤ τ₀ / 64) :
      ∀ q ∈ altitudeSupportedTests X η, q.1 ≠ q.2.1 := by
    rintro ⟨y, y', σ⟩ ⟨hy, hy', hσ, _, _, hsupp⟩ heq
    change y = y' at heq
    subst y'
    change (y 0, y σ) ∈ tsupport base at hsupp
    refine absurd hsupp (notMem_tsupport_iff_eventuallyEq.mpr ?_)
    obtain ⟨⟨s, c⟩, ⟨hs, hc⟩, rfl⟩ := hy
    have hy0 : F (s, c) 0 = z 0 T + (c - T) • e + s • n := by
      change z s (0 + c) = _
      have h := (hvals s c 0 η hs hc hη ⟨le_rfl, hσ.1.trans hσ.2⟩).1
      rw [zero_add] at h ⊢
      exact h
    have hyσ : F (s, c) σ = z 0 T + (σ + c - T) • e + s • n :=
      (hvals s c σ η hs hc hη hσ).1
    have same (s' c' : ℝ) (hs' : s' ∈ Icc 0 width) (h : F (s', c') = F (s, c)) : s = s' := by
      refine hinj s (hsub s hs) s' hs' ⟨c - c', ContinuousMap.ext fun u => ?_⟩
      have h' := DFunLike.congr_fun h (u - c')
      change z s' (u - c' + c') = z s (u - c' + c) at h'
      rw [sub_add_cancel] at h'
      change z s (u + (c - c')) = z s' u
      rw [h']
      congr 1
      ring
    rcases hy' with (⟨⟨s', c'⟩, ⟨hs', _⟩, h⟩ | ⟨⟨s', c'⟩, ⟨hs', hc'⟩, h⟩) | h
    · have hss := same s' c' ⟨hd0.trans hs'.1, hs'.2⟩ h
      have hsd : s = d := le_antisymm hs.2 (hss ▸ hs'.1)
      have hopen : ∀ᶠ q : Point × Point in 𝓝 (F (s, c) 0, F (s, c) σ), outer < P.across q.1 := by
        refine (hacross.comp continuous_fst).continuousAt.eventually_const_lt ?_
        change outer < P.across (F (s, c) 0)
        rw [hy0, (hcoord s c).2, hsd]
        exact hod
      filter_upwards [hopen] with q hq
      change endProfileFun inner outer (P.across q.1) * _ = 0
      rw [endProfileFun_zero hinner.le hio (hq.le.trans (le_abs_self _)), zero_mul]
    · have hss := same s' c' (hsub s' hs') h
      subst s'
      have hshift : timeShift (z s) (c' - c) = z s := by
        refine ContinuousMap.ext fun u => ?_
        have h' := DFunLike.congr_fun h (u - c)
        change z s (u - c + c') = z s (u - c + c) at h'
        rw [sub_add_cancel] at h'
        change z s (u + (c' - c)) = z s u
        rw [← h']
        congr 1
        ring
      obtain ⟨k, hk⟩ := hprim s (hsub s hs) _ hshift
      have ends : c = a₁ ∨ c = a₄ := by
        have hlo : (-1 : ℝ) < k := by
          refine lt_of_mul_lt_mul_right ?_ hL.le
          rw [← hk]
          linarith [hc.2, hc'.1]
        have hhi : (k : ℝ) < 2 := by
          refine lt_of_mul_lt_mul_right ?_ hL.le
          rw [← hk]
          linarith [hc.1, hc'.2]
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hlo
        have h2 : k < 2 := by exact_mod_cast hhi
        have h3 : k = 0 ∨ k = 1 := by omega
        rcases h3 with h3 | h3
        · rw [h3, Int.cast_zero, zero_mul] at hk
          exact Or.inr (le_antisymm hc.2 (by linarith [hc'.1]))
        · rw [h3, Int.cast_one, one_mul] at hk
          exact Or.inl (le_antisymm (by linarith [hc'.2]) hc.1)
      have c1 : Continuous (fun q : Point × Point => P.along q.1) := halong.comp continuous_fst
      have c2 : Continuous (fun q : Point × Point => P.along q.2) := halong.comp continuous_snd
      have e1 : P.along (F (s, c) 0) = c - T := by rw [hy0, (hcoord s c).1]
      have e2 : P.along (F (s, c) σ) = σ + c - T := by rw [hyσ, (hcoord s _).1]
      rcases ends with ends | ends
      · have h1 : ∀ᶠ q : Point × Point in 𝓝 (F (s, c) 0, F (s, c) σ),
            P.along q.1 < τ₀ / 4 := by
          refine c1.continuousAt.eventually_lt_const ?_
          change P.along (F (s, c) 0) < τ₀ / 4
          rw [e1]
          linarith
        have h2 : ∀ᶠ q : Point × Point in 𝓝 (F (s, c) 0, F (s, c) σ),
            P.along q.2 < τ₀ / 4 := by
          refine c2.continuousAt.eventually_lt_const ?_
          change P.along (F (s, c) σ) < τ₀ / 4
          rw [e2]
          linarith [hσ.2]
        filter_upwards [h1, h2] with q q1 q2
        change _ * (endStepFun τ₀ (P.along q.2) - endStepFun τ₀ (P.along q.1)) = 0
        rw [endStepFun_zero hτ₀ q1.le, endStepFun_zero hτ₀ q2.le, sub_self, mul_zero]
      · have h1 : ∀ᶠ q : Point × Point in 𝓝 (F (s, c) 0, F (s, c) σ),
            3 * τ₀ / 8 < P.along q.1 := by
          refine c1.continuousAt.eventually_const_lt ?_
          change 3 * τ₀ / 8 < P.along (F (s, c) 0)
          rw [e1]
          linarith
        have h2 : ∀ᶠ q : Point × Point in 𝓝 (F (s, c) 0, F (s, c) σ),
            3 * τ₀ / 8 < P.along q.2 := by
          refine c2.continuousAt.eventually_const_lt ?_
          change 3 * τ₀ / 8 < P.along (F (s, c) σ)
          rw [e2]
          linarith [hσ.1]
        filter_upwards [h1, h2] with q q1 q2
        change _ * (endStepFun τ₀ (P.along q.2) - endStepFun τ₀ (P.along q.1)) = 0
        rw [endStepFun_one hτ₀ q1.le, endStepFun_one hτ₀ q2.le, sub_self, mul_zero]
    · exact (hdisj _ h s (hsub s hs) c rfl).elim
  have hP : EndProfile P inner outer :=
    { inner_pos := hinner
      inner_lt := hio
      even := fun t => by
        change endProfileFun inner outer (-t) = endProfileFun inner outer t
        rw [endProfileFun, endProfileFun, neg_sq]
      one := fun t ht => endProfileFun_one hinner.le hio ht
      zero := fun t ht => endProfileFun_zero hinner.le hio ht }
  refine ⟨X, P, inner, outer, τ₀ / 64, hP, ho1, ho2, rfl, hb0, hb1,
    fun s hs => endStepFun_zero hτ₀ (by linarith),
    fun s hs => endStepFun_one hτ₀ (by linarith), ?_, by positivity, fun η hη => ⟨?_, ?_⟩⟩
  · rintro _ ⟨⟨s, c⟩, ⟨hs, _⟩, rfl⟩
    exact ⟨s, hsub s hs, c, rfl⟩
  · refine
      { smooth_step := hstep
        step_ends := ⟨τ₀, hτ₀, fun s hs => endStepFun_zero hτ₀ (by linarith),
          fun s hs => endStepFun_one hτ₀ (by linarith)⟩
        smooth_profile := hprof
        compact_profile := ?_
        flight := ?_
        germ := fun y _ s _ => Filter.EventuallyEq.rfl
        separates := ?_ }
    · refine HasCompactSupport.intro (isCompact_Icc (a := -outer) (b := outer)) fun t ht => ?_
      refine endProfileFun_zero hinner.le hio (le_of_lt (lt_of_not_ge fun h => ht ?_))
      exact abs_le.mp h
    · rintro _ ⟨⟨s, c⟩, ⟨hs, hc⟩, rfl⟩ σ hσ
      have h0 := (hvals s c 0 η hs hc hη.2 ⟨le_rfl, hη.1.le⟩).1
      have h1 := hvals s c σ η hs hc hη.2 hσ
      rw [zero_add] at h0
      refine ⟨h1.2, ?_⟩
      change z s (σ + c) = z s (0 + c) + σ • b 0
      rw [zero_add, h0, h1.1, hb0, show σ + c - T = (c - T) + σ by ring, add_smul]
      abel
    · obtain ⟨r, V, hV, hsep⟩ := exists_altitude_separating_windows X hL η (hdist η hη.2)
      refine ⟨r, V, fun i => ?_, hsep⟩
      obtain ⟨a, c, hac, he', _⟩ := hV i
      rw [he']
      exact ⟨isOpen_Ioo, nonempty_Ioo.2 hac⟩
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨s, c⟩, ⟨hs, hc⟩, rfl⟩ _ _ _ t _
      have h1 : dist (z s (t + c)) (z s (t + T)) ≤ τ₀ := by
        have h2 := (lipschitz_of_periodicRay (hrays s (hsub s hs) 0)).dist_le_mul (t + c) (t + T)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub,
          timeShift_apply, timeShift_apply, add_zero, add_zero,
          abs_of_nonneg (by linarith [hc.1])] at h2
        linarith [hc.2]
      have h3 := hσz s ⟨hs.1, hs.2.trans (by linarith)⟩ (t + T)
      change dist (z s (t + c)) (z 0 (t + T)) ≤ r₁
      linarith [dist_triangle (z s (t + c)) (z s (t + T)) (z 0 (t + T))]
    · intro y' hy' hclose σ₁ hσ₁
      -- a member close to the end ray has a small parameter and a phase close to the base time
      have hnear (s c : ℝ) (hs : s ∈ Icc 0 width) (h : F (s, c) = y') :
          ∃ c' : ℝ, F (s, c') = y' ∧ toIcoMod hL (T - L / 2) c = c' ∧ s ≤ κ ∧ |c' - T| ≤ κ := by
        set c' := toIcoMod hL (T - L / 2) c with hc'
        have hmem := toIcoMod_mem_Ico hL (T - L / 2) c
        rw [← hc'] at hmem
        have he' : F (s, c') = y' := by
          rw [← h]
          refine ContinuousMap.ext fun u => ?_
          change z s (u + c') = z s (u + c)
          rw [hc', toIcoMod, ← add_sub_assoc]
          exact (hper s hs).sub_zsmul_eq _
        have hfar : ¬ (κ ≤ s ∨ κ ≤ |c' - T|) := fun hf => by
          refine hgap (s, c') ⟨⟨hs, hmem.1, by linarith [hmem.2]⟩, hf⟩ fun t ht => ?_
          rw [he']
          exact (hclose t ht).trans (min_le_left _ _)
        rw [not_or, not_le, not_le] at hfar
        exact ⟨c', he', rfl, hfar.1.le, hfar.2.le⟩
      have hval (s c' t : ℝ) (hs : s ∈ Icc 0 width) (hsκ : s ≤ κ) (hcT : |c' - T| ≤ κ)
          (ht : t ∈ Icc 0 σ₁) : F (s, c') t = z 0 T + (t + c' - T) • e + s • n := by
        obtain ⟨h1, h2⟩ := abs_le.mp hcT
        refine hflight s ⟨hs.1, hsκ.trans hκd⟩ (t + c') ⟨by linarith [ht.1], ?_⟩
        linarith [ht.2, hσ₁.2, hη.2]
      have h0σ : (0 : ℝ) ∈ Icc 0 σ₁ := ⟨le_rfl, hσ₁.1⟩
      have hσσ : σ₁ ∈ Icc 0 σ₁ := ⟨hσ₁.1, le_rfl⟩
      have c1 : Continuous (fun q : Point × Point => P.along q.1) := halong.comp continuous_fst
      have c2 : Continuous (fun q : Point × Point => P.along q.2) := halong.comp continuous_snd
      change (y' 0, y' σ₁) ∉ tsupport P.weight
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_
      rcases hy' with (⟨⟨s, c⟩, ⟨hs, _⟩, h⟩ | ⟨⟨s, c⟩, ⟨hs, hc⟩, h⟩) | hmemR
      · have hsw : s ∈ Icc 0 width := ⟨hd0.trans hs.1, hs.2⟩
        obtain ⟨c', he', -, hsκ, hcT⟩ := hnear s c hsw h
        have hopen : ∀ᶠ q : Point × Point in 𝓝 (y' 0, y' σ₁), outer < P.across q.1 := by
          refine (hacross.comp continuous_fst).continuousAt.eventually_const_lt ?_
          change outer < P.across (y' 0)
          rw [← he', hval s c' 0 hsw hsκ hcT h0σ, (hcoord s _).2]
          exact hod.trans_le hs.1
        filter_upwards [hopen] with q hq
        change endProfileFun inner outer (P.across q.1) * _ = 0
        rw [endProfileFun_zero hinner.le hio (hq.le.trans (le_abs_self _)), zero_mul]
      · have hsw : s ∈ Icc 0 width := hsub s hs
        obtain ⟨c', he', hmod, hsκ, hcT⟩ := hnear s c hsw h
        obtain ⟨hc1, hc2⟩ := abs_le.mp hcT
        -- the phase is not strictly between the two ends of the passing phases
        have ends : c' ≤ a₁ ∨ a₄ ≤ c' := by
          by_contra hcon
          rw [not_or, not_le, not_le] at hcon
          have h1 : c' = toIcoMod hL a₁ c := by
            have h2 : toIcoMod hL a₁ c' = c' :=
              (toIcoMod_eq_self hL).mpr ⟨hcon.1.le, by linarith [hcon.2]⟩
            have h4 : c' = c - toIcoDiv hL (T - L / 2) c • L := hmod.symm
            calc c' = toIcoMod hL a₁ c' := h2.symm
              _ = toIcoMod hL a₁ (c - toIcoDiv hL (T - L / 2) c • L) := congrArg _ h4
              _ = toIcoMod hL a₁ c := toIcoMod_sub_zsmul _ _ _ _
          have h3 : toIcoMod hL a₁ c = c ∨ toIcoMod hL a₁ c = c - L := by
            rcases lt_or_ge c (a₁ + L) with h4 | h4
            · exact Or.inl ((toIcoMod_eq_self hL).mpr ⟨by linarith [hc.1], h4⟩)
            · have h5 : c = a₁ + L := le_antisymm hc.2 h4
              right
              rw [h5, toIcoMod_add_right, toIcoMod_apply_left, add_sub_cancel_right]
          rcases h3 with h3 | h3
          · linarith [hc.1, hcon.2]
          · linarith [hc.2, hcon.1]
        have e1 : P.along (y' 0) = c' - T := by
          rw [← he', hval s c' 0 hsw hsκ hcT h0σ, (hcoord s _).1, zero_add]
        have e2 : P.along (y' σ₁) = σ₁ + c' - T := by
          rw [← he', hval s c' σ₁ hsw hsκ hcT hσσ, (hcoord s _).1]
        have hσ₁s : σ₁ ≤ τ₀ / 64 := hσ₁.2.trans hη.2
        rcases ends with ends | ends
        · have h1 : ∀ᶠ q : Point × Point in 𝓝 (y' 0, y' σ₁), P.along q.1 < τ₀ / 4 := by
            refine c1.continuousAt.eventually_lt_const ?_
            change P.along (y' 0) < τ₀ / 4
            rw [e1]
            linarith
          have h2 : ∀ᶠ q : Point × Point in 𝓝 (y' 0, y' σ₁), P.along q.2 < τ₀ / 4 := by
            refine c2.continuousAt.eventually_lt_const ?_
            change P.along (y' σ₁) < τ₀ / 4
            rw [e2]
            linarith
          filter_upwards [h1, h2] with q q1 q2
          change _ * (endStepFun τ₀ (P.along q.2) - endStepFun τ₀ (P.along q.1)) = 0
          rw [endStepFun_zero hτ₀ q1.le, endStepFun_zero hτ₀ q2.le, sub_self, mul_zero]
        · have h1 : ∀ᶠ q : Point × Point in 𝓝 (y' 0, y' σ₁), 3 * τ₀ / 8 < P.along q.1 := by
            refine c1.continuousAt.eventually_const_lt ?_
            change 3 * τ₀ / 8 < P.along (y' 0)
            rw [e1]
            linarith
          have h2 : ∀ᶠ q : Point × Point in 𝓝 (y' 0, y' σ₁), 3 * τ₀ / 8 < P.along q.2 := by
            refine c2.continuousAt.eventually_const_lt ?_
            change 3 * τ₀ / 8 < P.along (y' σ₁)
            rw [e2]
            linarith [hσ₁.1]
          filter_upwards [h1, h2] with q q1 q2
          change _ * (endStepFun τ₀ (P.along q.2) - endStepFun τ₀ (P.along q.1)) = 0
          rw [endStepFun_one hτ₀ q1.le, endStepFun_one hτ₀ q2.le, sub_self, mul_zero]
      · exact (hgapR y' hmemR fun t ht => (hclose t ht).trans (min_le_right _ _)).elim

end HearingTetrahedra.Wave.RowEvaluation
