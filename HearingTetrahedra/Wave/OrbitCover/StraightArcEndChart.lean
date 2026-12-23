import HearingTetrahedra.Wave.ImageEvaluation.PrimitivePeriod
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctStraight
import HearingTetrahedra.Wave.OrbitCover.StraightArcEndRow

/-!
# The straight chart at the end ray of an optical band

Near the end ray the members of an arc of rays are time shifts of the members of the glide band
at that ray. The time shift and the displacement are read off from the position at one time, so
they are continuous along the arc. At the other parameters the chart agrees up to constants with
the chart of an interior member.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- A time shift between two paths near a path of primitive period `L` may be chosen small. -/
theorem eventually_small_shift (hL : 0 < L) {y : Path}
    (prim : ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ zw : Path × Path in 𝓝 y ×ˢ 𝓝 y, Function.Periodic zw.2 L →
      ∀ θ : ℝ, (∀ u, zw.1 u = zw.2 (u + θ)) →
        ∃ θ' : ℝ, |θ'| < δ ∧ ∀ u, zw.1 u = zw.2 (u + θ') := by
  set δ₁ := min δ (L / 2) with hδ₁
  have δ0 : 0 < δ₁ := lt_min hδ (half_pos hL)
  set K := Icc (-(L / 2)) (L / 2) ∩ {θ : ℝ | δ₁ ≤ |θ|} with hK
  have Kc : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have far : ∀ᶠ zw : Path × Path in 𝓝 (y, y), ∀ θ ∈ K, ∃ u, zw.1 u ≠ zw.2 (u + θ) := by
    refine Kc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have ne : ∃ u, y u ≠ y (u + θ) := by
      by_contra! hcon
      obtain ⟨m, hm⟩ := prim θ fun u => (hcon u).symm
      have h1 : |θ| ≤ L / 2 := abs_le.mpr hθ.1
      have h2 : δ₁ ≤ |θ| := hθ.2
      have m0 : m = 0 := by
        by_contra hm0
        have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h4 := mul_le_mul_of_nonneg_right h3 hL.le
        rw [hm, abs_mul, abs_of_pos hL] at h1
        linarith
      rw [hm, m0, Int.cast_zero, zero_mul, abs_zero] at h2
      linarith
    obtain ⟨u, hu⟩ := ne
    have cont : Continuous fun w : (Path × Path) × ℝ => dist (w.1.1 u) (w.1.2 (u + w.2)) := by
      have h1 : Continuous fun w : (Path × Path) × ℝ => w.1.1 u :=
        (continuous_eval_const u).comp (continuous_fst.comp continuous_fst)
      have h2 : Continuous fun w : (Path × Path) × ℝ => w.1.2 (u + w.2) :=
        continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_const.add continuous_snd))
      exact h1.dist h2
    have pos : (0 : ℝ) < dist (y u) (y (u + θ)) := dist_pos.mpr hu
    filter_upwards [(cont.tendsto ((y, y), θ)).eventually (lt_mem_nhds pos)] with w hw
    exact ⟨u, dist_pos.mp hw⟩
  rw [nhds_prod_eq] at far
  refine far.mono fun zw hfar per θ eq => ?_
  set φ := toIcoMod hL (-(L / 2)) θ with hφ
  set m := toIcoDiv hL (-(L / 2)) θ with hm
  have split : θ = φ + m * L := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hL _ θ).symm
  have mem := toIcoMod_mem_Ico hL (-(L / 2)) θ
  rw [← hφ] at mem
  have val (u : ℝ) : zw.1 u = zw.2 (u + φ) := by
    rw [eq u, split, ← add_assoc, per.int_mul m]
  refine ⟨φ, ?_, val⟩
  by_contra! hcon
  obtain ⟨u, hu⟩ := hfar φ ⟨⟨mem.1, by linarith [mem.2]⟩, (min_le_left _ _).trans hcon⟩
  exact hu (val u)

/-- **Rigidity against a window.** A chart which is straight on one time window at a parameter
differs by constants from every straight chart near that parameter. -/
theorem StraightChart.rigid_window {x : ℝ → Path} {p' r' q : ℝ} {I : Set ℝ} {θ σ θ' σ' : ℝ → ℝ}
    (h' : StraightChart v x p' r' θ' σ') (phase : ContinuousOn θ I) (mono : StrictMonoOn σ I)
    (hq : q ∈ I ∩ arcPiece p' r') {n d : Point} {t₁ t₂ : ℝ} (ht : t₁ < t₂) (hn : ‖n‖ = 1)
    (hd : ‖d‖ = 1) (hnd : ⟪n, d⟫ = 0)
    (line : ∀ t ∈ Icc t₁ t₂, x q (t + θ q) = x q (t₁ + θ q) + (t - t₁) • d)
    (move : ∀ q' ∈ I, ∀ t ∈ Icc t₁ t₂, x q' (t + θ q') = x q (t + θ q) + (σ q' - σ q) • n ∧
      x q' (t + θ q') ∈ tetrahedronInterior v) :
    ∀ᶠ q' in 𝓝[I ∩ arcPiece p' r'] q,
      θ q' - θ' q' = θ q - θ' q ∧ σ q' - σ' q' = σ q - σ' q := by
  obtain ⟨E', hE', straight'⟩ := h'.straight
  -- a time of the window which is good for the other chart
  obtain ⟨u, hu, off⟩ : ∃ u ∈ Ioo (t₁ + θ q) (t₂ + θ q), u ∉ E' q := by
    obtain ⟨u, hu, hE⟩ := ((hE' q).dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.mpr (show t₁ + θ q < t₂ + θ q by linarith))
    exact ⟨u, hu, hE⟩
  set t₀ := u - θ q with ht₀
  set s₀ := u - θ' q with hs₀
  have e0 : t₀ + θ q = u := sub_add_cancel _ _
  have e1 : s₀ + θ' q = u := sub_add_cancel _ _
  have t0I : t₀ ∈ Ioo t₁ t₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set τ := min (t₀ - t₁) (t₂ - t₀) with hτdef
  have hτ : 0 < τ := lt_min (sub_pos.mpr t0I.1) (sub_pos.mpr t0I.2)
  have sub (t : ℝ) (h : t ∈ Icc (t₀ - τ) (t₀ + τ)) : t ∈ Icc t₁ t₂ := by
    have a1 : τ ≤ t₀ - t₁ := min_le_left _ _
    have a2 : τ ≤ t₂ - t₀ := min_le_right _ _
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have line0 (t : ℝ) (h : t ∈ Icc (t₀ - τ) (t₀ + τ)) :
      x q (t + θ q) = x q u + (t - t₀) • d := by
    rw [line t (sub t h), ← e0, line t₀ (Ioo_subset_Icc_self t0I)]
    module
  have int : x q u ∈ tetrahedronInterior v := by
    have := (move q hq.1 t₀ (Ioo_subset_Icc_self t0I)).2
    rwa [e0] at this
  obtain ⟨n', d', τ', δ', hn', -, hnd', hτ', hδ', line', move'⟩ :=
    straight' q hq.2 s₀ (by rwa [e1]) (by rwa [e1])
  have same : d' = d := by
    set a := min τ τ' with ha
    have ha0 : 0 < a := lt_min hτ hτ'
    have h1 := line0 (t₀ + a) ⟨by linarith, by linarith [min_le_left τ τ']⟩
    have h2 := line' (s₀ + a) ⟨by linarith, by linarith [min_le_right τ τ']⟩
    have h3 : s₀ + a + θ' q = t₀ + a + θ q := by linarith
    rw [h3, h1, e1, add_sub_cancel_left, add_sub_cancel_left] at h2
    exact (smul_right_injective Point ha0.ne' (add_left_cancel h2)).symm
  subst d'
  have psi : ContinuousWithinAt (fun q' => θ q' - θ' q') (I ∩ arcPiece p' r') q :=
    ((phase q hq.1).mono inter_subset_left).sub ((h'.phase q hq.2).mono inter_subset_right)
  have small : ∀ᶠ q' in 𝓝[I ∩ arcPiece p' r'] q,
      |(θ' q' - θ' q) - (θ q' - θ q)| < τ := by
    filter_upwards [psi (ball_mem_nhds _ hτ)] with q' hq'
    rw [mem_preimage, mem_ball, Real.dist_eq, abs_sub_comm] at hq'
    have e : (θ' q' - θ' q) - (θ q' - θ q) = (θ q - θ' q) - (θ q' - θ' q') := by ring
    rwa [e]
  have close : ∀ᶠ q' in 𝓝[I ∩ arcPiece p' r'] q, dist q' q < δ' :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hδ')
  filter_upwards [small, close, self_mem_nhdsWithin] with q' hsmall hdist hq'
  rw [Real.dist_eq] at hdist
  set a := (θ' q' - θ' q) - (θ q' - θ q) with ha
  rw [abs_lt] at hsmall
  have ta : t₀ + a ∈ Icc (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
  have m1 := (move q' hq'.1 (t₀ + a) (sub _ ta)).1
  have m2 := (move' q' hq'.2 hdist.le s₀ ⟨by linarith, by linarith⟩).1
  have shift : t₀ + a + θ q' = s₀ + θ' q' := by rw [ha]; linarith
  rw [shift, m2, line0 (t₀ + a) ta, e1, add_sub_cancel_left, add_assoc] at m1
  have key : (σ' q' - σ' q) • n' = a • d + (σ q' - σ q) • n := add_left_cancel m1
  have a0 : a = 0 := by
    have h1 := congrArg (fun w => ⟪w, d⟫) key
    simp only [inner_add_left, real_inner_smul_left] at h1
    rw [hnd, hnd', real_inner_self_eq_norm_sq, hd] at h1
    linarith
  rw [a0, zero_smul, zero_add] at key
  have size : |σ' q' - σ' q| = |σ q' - σ q| := by
    have h1 := congrArg norm key
    rwa [norm_smul, norm_smul, hn, hn', mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
  have diff : σ q' - σ q = σ' q' - σ' q := by
    rcases lt_trichotomy q' q with hc | hc | hc
    · have s1 := mono hq'.1 hq.1 hc
      have s2 := h'.mono hq'.2 hq.2 hc
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at size
      linarith
    · rw [hc, sub_self, sub_self]
    · have s1 := mono hq.1 hq'.1 hc
      have s2 := h'.mono hq.2 hq'.2 hc
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at size
      linarith
  exact ⟨by linarith, by linarith⟩

/-- A ray which traces an optical two-mirror row has a straight family at its active edge. -/
theorem exists_endStraight_of_carries {hv : AffineIndependent ℝ v} {hL : 0 < L}
    (row : PhysicalRow v hv L hL) (hi : OpticalTwoMirror row.row) {y₀ : Path}
    (hy₀ : y₀ ∈ rays v L) (hcar : Carries v L (range (timeShift y₀)) row.contact) :
    ∃ (a S : ℝ) (cf : ℝ → Path) (m e : Point) (t₁ t₂ : ℝ),
      EndStraight v L (timeShift y₀ a) cf S m e t₁ t₂ := by
  -- the end ray visits the corners of the least triangle in order
  obtain ⟨p, r, κ, T, hopt⟩ := opticalTriangle_of_row row hi
  set A := mirrorFoot v row.ρ row.s
  have hcontact : row.contact = contactSet (A, p, r) := by
    rcases T.corners_of_feasible row.cycle_contact row.cycle_feasible
      row.cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {A, r, p} = convexHull ℝ {A, p, r}
      rw [pair_comm]
  obtain ⟨⟨a₁, e₁⟩, ⟨a₂, e₂⟩, a₃, e₃⟩ :
      (∃ t, y₀ t = A) ∧ (∃ t, y₀ t = p) ∧ ∃ t, y₀ t = r := by
    obtain ⟨q, hq, hqf, hqp, _, ⟨a, rfl⟩, t₀, t₁, t₂, -, -, -, f₀, f₁, f₂⟩ := hcar
    refine T.corners_mem hqf hqp (hq.trans hcontact) (C := {u | ∃ t, y₀ t = u}) ?_
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨t₀ + a, f₀⟩
    · exact ⟨t₁ + a, f₁⟩
    · exact ⟨t₂ + a, f₂⟩
  rcases ordered_or_flipped (PeriodicRay.periodic hy₀) hL ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ ⟨a₃, e₃⟩ with
    hvis | hvis
  · exact T.exists_endStraight hopt hy₀ hvis
  · exact T.swapMirror.exists_endStraight hopt hy₀ hvis

/-- The periods of a ray up to the first active time are the multiples of the length. -/
theorem exists_int_of_period (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {y : Path} (hray : y ∈ rays v L) (θ : ℝ)
    (per : ∀ u, y (u + θ) = y u) : ∃ k : ℤ, θ = k * L := by
  set φ := toIcoMod hL 0 θ with hφ
  have split : θ = φ + toIcoDiv hL 0 θ * L := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hL 0 θ).symm
  have mem := toIcoMod_mem_Ico hL 0 θ
  rw [zero_add, ← hφ] at mem
  refine ⟨toIcoDiv hL 0 θ, ?_⟩
  rcases mem.1.eq_or_lt with h0 | h0
  · have e := split
    rw [← h0, zero_add] at e
    exact e
  refine absurd ?_ (primitive_of_periodicRay hv hs hL hle hray (u := φ) ⟨h0, mem.2⟩)
  refine ContinuousMap.ext fun u => ?_
  change y (u + φ) = y u
  have yper : Function.Periodic y L := PeriodicRay.periodic hray
  rw [← per u, split, ← add_assoc, yper.int_mul]

/-- A path which tends to the end ray is, up to a time shift, a member of the straight family,
and the shift and the member are read off from the position at the middle of the window. -/
theorem EndStraight.eventually_eq {y : Path} {cf : ℝ → Path} {S : ℝ} {m e : Point} {t₁ t₂ : ℝ}
    (F : EndStraight v L y cf S m e t₁ t₂) (hL : 0 < L)
    (prim : ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L) {x : ℝ → Path} {I : Set ℝ}
    {q₀ a : ℝ} (tend : Tendsto (fun q => timeShift (x q) a) (𝓝[I] q₀) (𝓝 y))
    (hrays : ∀ q ∈ I, x q ∈ rays v L) (S₁ : ℝ) (hS₁ : S₁ ∈ Ioc 0 S) :
    ∀ᶠ q in 𝓝[I] q₀,
      ⟪x q ((t₁ + t₂) / 2 + a) - y ((t₁ + t₂) / 2), m⟫ ∈ Ico 0 S₁ ∧
        ∀ u, x q (u + (a - ⟪x q ((t₁ + t₂) / 2 + a) - y ((t₁ + t₂) / 2), e⟫)) =
          cf ⟪x q ((t₁ + t₂) / 2 + a) - y ((t₁ + t₂) / 2), m⟫ u := by
  set τ₀ := (t₁ + t₂) / 2 with hτ₀
  set h := (t₂ - t₁) / 2 with hh
  have h0 : 0 < h := half_pos (sub_pos.mpr F.window)
  set A' : ℝ → ℝ := fun q => ⟪x q (τ₀ + a) - y τ₀, e⟫ with hA
  set B : ℝ → ℝ := fun q => ⟪x q (τ₀ + a) - y τ₀, m⟫ with hB
  have cftend : Tendsto cf (𝓝[Ico 0 S] 0) (𝓝 y) := by
    rw [← F.zero]
    exact F.cont 0 ⟨le_rfl, F.length⟩
  change ∀ᶠ q in 𝓝[I] q₀, B q ∈ Ico 0 S₁ ∧ ∀ u, x q (u + (a - A' q)) = cf (B q) u
  obtain ⟨Pz, hPz, Pw, hPw, small⟩ :=
    eventually_prod_iff.mp (eventually_small_shift hL prim h0)
  obtain ⟨W, hW, hWsub⟩ := Metric.mem_nhdsWithin_iff.mp (cftend hPw)
  set S₂ := min S₁ W with hS₂
  have S20 : S₂ ∈ Ioc 0 S := ⟨lt_min hS₁.1 hW, (min_le_left _ _).trans hS₁.2⟩
  filter_upwards [tend.eventually (F.fill S₂ S20), tend.eventually hPz,
    self_mem_nhdsWithin] with q hfill hz hq
  obtain ⟨s, hs2, θ, hθ⟩ := hfill (periodicRay_shiftPath (hrays q hq) a)
  have sS : s ∈ Ico 0 S := ⟨hs2.1, hs2.2.trans_le S20.2⟩
  have hPs : Pw (cf s) := by
    refine hWsub ⟨?_, sS⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs2.1]
    exact hs2.2.trans_le (min_le_right _ _)
  have eq (u : ℝ) : timeShift (x q) a u = cf s (u + θ) := by
    rw [← hθ]
    rfl
  obtain ⟨θ', hθ', val⟩ := small hz hPs (PeriodicRay.periodic (F.ray s sS)) θ eq
  have le := abs_lt.mp hθ'
  have w1 : τ₀ + θ' ∈ Icc t₁ t₂ := ⟨by linarith [le.1], by linarith [le.2]⟩
  have w0 : τ₀ ∈ Icc t₁ t₂ := ⟨by linarith, by linarith⟩
  have diff : x q (τ₀ + a) - y τ₀ = θ' • e + s • m := by
    have h1 : x q (τ₀ + a) = cf s (τ₀ + θ') := val τ₀
    rw [h1, (F.translate s sS _ w1).1, F.line _ w1, F.line _ w0]
    module
  have Aq : A' q = θ' := by
    simp only [hA]
    rw [diff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, F.norm_dir, F.orth]
    ring
  have Bq : B q = s := by
    simp only [hB]
    rw [diff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, F.norm_band, real_inner_comm, F.orth]
    ring
  rw [Aq, Bq]
  refine ⟨⟨hs2.1, hs2.2.trans_le (min_le_left _ _)⟩, fun u => ?_⟩
  have h1 := val (u - θ')
  change x q (u - θ' + a) = cf s (u - θ' + θ') at h1
  rw [sub_add_cancel] at h1
  rw [← h1]
  congr 1
  ring

/-- **The straight charts at the end rays of an optical band.** -/
theorem opticalEndCharts : OpticalEndCharts := by
  intro v hv hs L hL clock n rows census proper i hi x hx hrays hinj hcar members
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, S, cf, m, e, t₁, t₂, F⟩ := exists_endStraight_of_carries (rows i) hi
    (hrays 0 h0I) hcar
  set y := timeShift (x 0) a with hy
  have hray : PeriodicRay v L y := periodicRay_shiftPath (hrays 0 h0I) a
  have prim := exists_int_of_period hv hs hL clock.ge hray
  -- the time shifts and the displacements
  set τ₀ := (t₁ + t₂) / 2 with hτ₀
  set h := (t₂ - t₁) / 2 with hh
  have h0 : 0 < h := half_pos (sub_pos.mpr F.window)
  set A' : ℝ → ℝ := fun q => ⟪x q (τ₀ + a) - y τ₀, e⟫ with hA
  set B : ℝ → ℝ := fun q => ⟪x q (τ₀ + a) - y τ₀, m⟫ with hB
  have shiftc : Continuous fun z : Path => timeShift z a :=
    continuous_timeShift_pair.comp (continuous_id.prodMk continuous_const)
  have tend : Tendsto (fun q => timeShift (x q) a) (𝓝[Icc 0 1] 0) (𝓝 y) :=
    shiftc.continuousAt.comp_continuousWithinAt (hx 0 h0I)
  have claim := F.eventually_eq hL prim tend hrays
  obtain ⟨r₀, hr₀, good⟩ := Metric.mem_nhdsWithin_iff.mp (claim S ⟨F.length, le_rfl⟩)
  set ρ := min r₀ 1 / 2 with hρ
  have ρ0 : 0 < ρ := half_pos (lt_min hr₀ one_pos)
  have ρ1 : ρ < 1 := by linarith [min_le_right r₀ 1]
  have inpiece (q : ℝ) (hq : q ∈ arcPiece 0 ρ) :
      B q ∈ Ico 0 S ∧ ∀ u, x q (u + (a - A' q)) = cf (B q) u := by
    refine good ⟨?_, hq.2⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.2.1]
    have h1 : q ≤ ρ := by
      have := hq.1.2
      rwa [zero_add] at this
    linarith [min_le_left r₀ 1]
  have zeroP : (0 : ℝ) ∈ arcPiece 0 ρ := ⟨⟨by linarith, by linarith⟩, h0I⟩
  have B0 : B 0 = 0 := by
    have h1 : x 0 (τ₀ + a) = y τ₀ := rfl
    simp only [hB]
    rw [h1, sub_self, inner_zero_left]
  have A0 : A' 0 = 0 := by
    have h1 : x 0 (τ₀ + a) = y τ₀ := rfl
    simp only [hA]
    rw [h1, sub_self, inner_zero_left]
  have evals : ContinuousOn (fun q => x q (τ₀ + a)) (Icc 0 1) :=
    (continuous_eval_const (τ₀ + a)).comp_continuousOn hx
  have Ac : ContinuousOn A' (arcPiece 0 ρ) :=
    ((evals.sub continuousOn_const).inner continuousOn_const).mono inter_subset_right
  have Bc : ContinuousOn B (arcPiece 0 ρ) :=
    ((evals.sub continuousOn_const).inner continuousOn_const).mono inter_subset_right
  have Binj : InjOn B (arcPiece 0 ρ) := by
    intro c hc d hd hcd
    refine hinj c hc.2 d hd.2 ?_
    have shiftY (q : ℝ) (hq : q ∈ arcPiece 0 ρ) :
        ∃ t : ℝ, timeShift (x q) t = timeShift (cf (B q)) 0 := by
      refine ⟨a - A' q, ?_⟩
      ext1 u
      change x q (u + (a - A' q)) = cf (B q) (u + 0)
      rw [add_zero, (inpiece q hq).2]
    obtain ⟨tc, htc⟩ := shiftY c hc
    obtain ⟨td, htd⟩ := shiftY d hd
    rw [← range_timeShift_eq_of_shift (x c) tc, ← range_timeShift_eq_of_shift (x d) td, htc, htd,
      hcd]
  have Bmono : StrictMonoOn B (arcPiece 0 ρ) := by
    have eqI : arcPiece 0 ρ = Icc 0 ρ := by
      rw [arcPiece, Icc_inter_Icc, zero_sub, zero_add, max_eq_right (by linarith),
        min_eq_left ρ1.le]
    rw [eqI] at Bc Binj inpiece ⊢
    rcases Bc.strictMonoOn_of_injOn_Icc' ρ0.le Binj with mo | mo
    · exact mo
    have h1 := mo ⟨le_rfl, ρ0.le⟩ ⟨ρ0.le, le_rfl⟩ ρ0
    rw [B0] at h1
    exact absurd (inpiece ρ ⟨ρ0.le, le_rfl⟩).1.1 (not_le.mpr h1)
  have θc : ContinuousOn (fun q => a - A' q) (arcPiece 0 ρ) := continuousOn_const.sub Ac
  -- at the other parameters the chart agrees with an interior chart
  have other (q : ℝ) (hq : q ∈ arcPiece 0 ρ) (q0 : q ≠ 0) : ∃ E : Set ℝ, E.Countable ∧
      ∀ t₀ : ℝ, x q (t₀ + (a - A' q)) ∈ tetrahedronInterior v → t₀ + (a - A' q) ∉ E →
        ∃ (n' d : Point) (τ δ : ℝ), ‖n'‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n', d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
          (∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
            x q (t + (a - A' q)) = x q (t₀ + (a - A' q)) + (t - t₀) • d) ∧
          ∀ q' ∈ arcPiece 0 ρ, |q' - q| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
            x q' (t + (a - A' q')) = x q (t + (a - A' q)) + (B q' - B q) • n' ∧
              x q' (t + (a - A' q')) ∈ tetrahedronInterior v := by
    have qI : q ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hq.2.1.lt_of_ne q0.symm, ?_⟩
      have := hq.1.2
      rw [zero_add] at this
      exact this.trans_lt ρ1
    have inside : ∃ t : ℝ, x q t ∈ tetrahedronInterior v := by
      have w0 : τ₀ ∈ Icc t₁ t₂ := ⟨by linarith, by linarith⟩
      refine ⟨τ₀ + (a - A' q), ?_⟩
      rw [(inpiece q hq).2, (F.translate _ (inpiece q hq).1 _ w0).1]
      exact (F.translate _ (inpiece q hq).1 _ w0).1 ▸ (F.translate _ (inpiece q hq).1 _ w0).2
    obtain ⟨ri, hri, θi, σi, chart⟩ := exists_straightChart_of_glideMember hv hs hL clock.ge hx
      hq.2 hrays hinj inside (members q qI)
    have qi : q ∈ arcPiece q ri := ⟨⟨by linarith, by linarith⟩, hq.2⟩
    have window (q' : ℝ) (hq' : q' ∈ arcPiece 0 ρ) (t : ℝ) (ht : t ∈ Icc t₁ t₂) :
        x q' (t + (a - A' q')) = y t + B q' • m ∧
          x q' (t + (a - A' q')) ∈ tetrahedronInterior v := by
      rw [(inpiece q' hq').2]
      exact F.translate _ (inpiece q' hq').1 _ ht
    have rig := chart.rigid_window (I := arcPiece 0 ρ) (θ := fun q => a - A' q) (σ := B) (q := q)
      θc Bmono ⟨hq, qi⟩ (n := m) (d := e) F.window F.norm_band F.norm_dir F.orth
      (fun t ht => by
        have w1 : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, F.window.le⟩
        rw [(window q hq t ht).1, (window q hq t₁ w1).1, F.line t ht]
        module)
      (fun q' hq' t ht => by
        refine ⟨?_, (window q' hq' t ht).2⟩
        rw [(window q' hq' t ht).1, (window q hq t ht).1]
        module)
    obtain ⟨η, hη, const⟩ := Metric.mem_nhdsWithin_iff.mp rig
    obtain ⟨E, hE, straight⟩ := chart.straight
    refine ⟨E q, hE q, fun t₀ int off => ?_⟩
    set cθ := (a - A' q) - θi q with hcθ
    have e0 : t₀ + cθ + θi q = t₀ + (a - A' q) := by rw [hcθ]; ring
    obtain ⟨n', d, τ, δ, hn, hd, hnd, hτ, hδ, line, move⟩ :=
      straight q qi (t₀ + cθ) (by rwa [e0]) (by rwa [e0])
    have mem (t : ℝ) (ht : t ∈ Icc (t₀ - τ) (t₀ + τ)) :
        t + cθ ∈ Icc (t₀ + cθ - τ) (t₀ + cθ + τ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have time (t : ℝ) : t + (a - A' q) = t + cθ + θi q := by rw [hcθ]; ring
    refine ⟨n', d, τ, min δ (min (η / 2) ri), hn, hd, hnd, hτ,
      lt_min hδ (lt_min (half_pos hη) hri), fun t ht => ?_, fun q' hq' hqq t ht => ?_⟩
    · rw [time, time, line _ (mem t ht), add_sub_add_right_eq_sub]
    have le1 : |q' - q| ≤ δ := hqq.trans (min_le_left _ _)
    have le2 : |q' - q| ≤ η / 2 := hqq.trans ((min_le_right _ _).trans (min_le_left _ _))
    have le3 : |q' - q| ≤ ri := hqq.trans ((min_le_right _ _).trans (min_le_right _ _))
    have qi' : q' ∈ arcPiece q ri := by
      have := abs_le.mp le3
      exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, hq'.2⟩
    have both := const ⟨show q' ∈ ball q η by
      rw [mem_ball, Real.dist_eq]
      linarith, hq', qi'⟩
    obtain ⟨c1, c2⟩ := both
    have time' : t + (a - A' q') = t + cθ + θi q' := by rw [hcθ]; linarith
    have coord : B q' - B q = σi q' - σi q := by linarith
    rw [time', time, coord]
    exact move q' qi' le1 _ (mem t ht)
  classical
  refine ⟨ρ, ρ0, fun q => a - A' q, B, θc, Bc, Bmono,
    fun q => if c : q ∈ arcPiece 0 ρ ∧ q ≠ 0 then (other q c.1 c.2).choose else ∅,
    fun q => ?_, fun q hq t₀ int off => ?_⟩
  · dsimp only
    split_ifs with c
    · exact (other q c.1 c.2).choose_spec.1
    · exact countable_empty
  by_cases q0 : q = 0
  swap
  · have c : q ∈ arcPiece 0 ρ ∧ q ≠ 0 := ⟨hq, q0⟩
    simp only [dif_pos c] at off
    exact (other q hq q0).choose_spec.2 t₀ int off
  -- at the end ray itself
  subst q0
  have base (t : ℝ) : x 0 (t + (a - A' 0)) = y t := by
    rw [A0, sub_zero]
    rfl
  simp only [base] at int ⊢
  obtain ⟨N, D, τ, δ, hN, hD, hND, hτ, hδ, line, move⟩ := F.everywhere t₀ int
  obtain ⟨δ', hδ', Bclose⟩ := Metric.continuousWithinAt_iff.mp (Bc 0 zeroP) δ hδ
  refine ⟨N, D, τ, δ' / 2, hN, hD, hND, hτ, half_pos hδ', line, fun q' hq' hqq t ht => ?_⟩
  have close : B q' ≤ δ := by
    have h1 := Bclose hq' (show dist q' 0 < δ' by rw [Real.dist_eq]; linarith)
    rw [B0, Real.dist_eq, sub_zero, abs_of_nonneg (inpiece q' hq').1.1] at h1
    exact h1.le
  rw [(inpiece q' hq').2, B0, sub_zero]
  exact move _ (inpiece q' hq').1 close t ht

end HearingTetrahedra.Wave.OrbitCover
