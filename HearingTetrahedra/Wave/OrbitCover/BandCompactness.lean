import HearingTetrahedra.Wave.RowEvaluation.BandFamily

/-!
# Compactness of a band

The parameters of the directed families of a band form a compact set. So members which are close
have close parameters, and at points away from the faces the Cartesian coordinates hold in
windows of one size.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L width : ℝ} {ι : Type*} {z : ι → ℝ → Path}

/-- A property of small positive numbers which holds near every point of a compact set holds on the
whole set. -/
theorem eventually_forall_of_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (compact : IsCompact K) {P : ℝ → X → Prop}
    (near : ∀ x ∈ K, ∃ t ∈ 𝓝[K] x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ t, P δ y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ K, P δ y := by
  refine compact.induction_on (p := fun S => ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ S, P δ y)
    (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s t st h => h.mono fun δ hδ y hy => hδ y (st hy))
    (fun s t hs ht => (hs.and ht).mono fun δ h y hy => hy.elim (h.1 y) (h.2 y)) near

/-- **Close members of a band have close parameters.** -/
theorem separatedParameters_of_directedBand [Finite ι] (hL : 0 < L)
    (hz : DirectedBand v L width z) : SeparatedParameters L width z := by
  intro ρ hρ
  have per (i : ι) (s : ℝ) (hs : s ∈ Icc 0 width) : Function.Periodic (z i s) L :=
    PeriodicRay.periodic (hz.rays_mem i s hs)
  set box : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 width ×ˢ Icc 0 width ×ˢ Icc 0 L ×ˢ Icc 0 L with hbox
  have pair (ij : ι × ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ box,
      (ij.1 ≠ ij.2 ∨ ρ ≤ |p.1 - p.2.1| ∨ ∀ k : ℤ, ρ ≤ |p.2.2.1 - p.2.2.2 - k * L|) →
        ∃ t ∈ Icc 0 L,
          δ < dist (z ij.1 p.1 (p.2.2.1 + t)) (z ij.2 p.2.1 (p.2.2.2 + t)) := by
    obtain ⟨i, j⟩ := ij
    set bad : Set (ℝ × ℝ × ℝ × ℝ) :=
      {p | i ≠ j ∨ ρ ≤ |p.1 - p.2.1| ∨ ∀ k : ℤ, ρ ≤ |p.2.2.1 - p.2.2.2 - k * L|} with hbad
    have closed : IsClosed bad := by
      have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => |p.1 - p.2.1| := by fun_prop
      have c2 (k : ℤ) : Continuous fun p : ℝ × ℝ × ℝ × ℝ => |p.2.2.1 - p.2.2.2 - k * L| := by
        fun_prop
      have far : IsClosed {p : ℝ × ℝ × ℝ × ℝ | ∀ k : ℤ, ρ ≤ |p.2.2.1 - p.2.2.2 - k * L|} := by
        rw [ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const (c2 k)
      exact (isClosed_const (p := i ≠ j)).union ((isClosed_le continuous_const c1).union far)
    have compact : IsCompact (box ∩ bad) :=
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
        closed
    have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ box ∩ bad, ∃ t ∈ Icc 0 L,
        δ < dist (z i p.1 (p.2.2.1 + t)) (z j p.2.1 (p.2.2.2 + t)) := by
      refine eventually_forall_of_compact compact fun p hp => ?_
      obtain ⟨hpbox, hb⟩ := hp
      obtain ⟨hs, hs', -, -⟩ := id hpbox
      have ne : ∃ t ∈ Icc 0 L, z i p.1 (p.2.2.1 + t) ≠ z j p.2.1 (p.2.2.2 + t) := by
        by_contra! same
        have all : Function.Periodic
            (fun t => dist (z i p.1 (p.2.2.1 + t)) (z j p.2.1 (p.2.2.2 + t))) L := fun t => by
          dsimp only
          rw [← add_assoc, ← add_assoc, per i _ hs, per j _ hs']
        have eq (u : ℝ) : z i p.1 (u + (p.2.2.1 - p.2.2.2)) = z j p.2.1 u := by
          obtain ⟨t, ht, e⟩ := all.exists_mem_Ico₀ hL (u - p.2.2.2)
          have h0 := dist_eq_zero.mpr (same t (Ico_subset_Icc_self ht))
          rw [← e, dist_eq_zero, add_sub_cancel] at h0
          rw [← h0]
          congr 1
          ring
        obtain ⟨hij, hss, k, hk⟩ := hz.injective i j _ hs _ hs' _ eq
        rcases hb with hb | hb | hb
        · exact hb hij
        · rw [hss, sub_self, abs_zero] at hb
          linarith
        · have := hb k
          rw [hk, sub_self, abs_zero] at this
          linarith
      obtain ⟨t, ht, hne⟩ := ne
      set D : ℝ × ℝ × ℝ × ℝ → ℝ := fun q =>
        dist (z i q.1 (q.2.2.1 + t)) (z j q.2.1 (q.2.2.2 + t)) with hD
      have cont : ContinuousOn D box := by
        have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => z i q.1 (q.2.2.1 + t)) box :=
          continuous_eval.comp_continuousOn
            (((hz.continuousOn i).comp continuousOn_fst fun q hq => hq.1).prodMk
              (by fun_prop))
        have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => z j q.2.1 (q.2.2.2 + t)) box :=
          continuous_eval.comp_continuousOn
            (((hz.continuousOn j).comp (continuousOn_fst.comp continuousOn_snd
              (mapsTo_univ _ _)) fun q hq => hq.2.1).prodMk (by fun_prop))
        exact fun q hq => (h1 q hq).dist (h2 q hq)
      have pos : 0 < D p := dist_pos.mpr hne
      refine ⟨{q | D p / 2 < D q}, ?_, ?_⟩
      · exact nhdsWithin_mono p inter_subset_left
          ((cont p hpbox).eventually (lt_mem_nhds (half_lt_self pos)))
      · filter_upwards [Ioo_mem_nhdsGT (half_pos pos)] with δ hδ q hq
        exact ⟨t, ht, hδ.2.trans hq⟩
    exact key.mono fun δ h p hp hb => h p ⟨hp, hb⟩
  obtain ⟨δ, hall, δ0⟩ := ((eventually_all.mpr pair).and self_mem_nhdsWithin).exists
  refine ⟨δ, δ0, fun i j s hs s' hs' φ φ' close => ?_⟩
  -- reduce the two times to one period
  set a := toIcoMod hL 0 φ with ha
  set b := toIcoMod hL 0 φ' with hb
  have sa : φ = a + toIcoDiv hL 0 φ * L := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hL 0 φ).symm
  have sb : φ' = b + toIcoDiv hL 0 φ' * L := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hL 0 φ').symm
  have mema := toIcoMod_mem_Ico hL 0 φ
  have memb := toIcoMod_mem_Ico hL 0 φ'
  rw [zero_add, ← ha] at mema
  rw [zero_add, ← hb] at memb
  by_contra hcon
  have bad : i ≠ j ∨ ρ ≤ |s - s'| ∨ ∀ k : ℤ, ρ ≤ |a - b - k * L| := by
    by_cases hij : i = j
    swap
    · exact Or.inl hij
    by_cases hss : |s - s'| ≤ ρ
    swap
    · exact Or.inr (Or.inl (le_of_not_ge hss))
    refine Or.inr (Or.inr fun k => ?_)
    by_contra! hk
    refine hcon ⟨hij, hss, k + toIcoDiv hL 0 φ - toIcoDiv hL 0 φ', ?_⟩
    have e : φ - φ' - ((k + toIcoDiv hL 0 φ - toIcoDiv hL 0 φ' : ℤ) : ℝ) * L =
        a - b - k * L := by
      push_cast
      linear_combination sa - sb
    rw [e]
    exact hk.le
  obtain ⟨t, ht, far⟩ := hall (i, j) (s, s', a, b)
    ⟨hs, hs', Ico_subset_Icc_self mema, Ico_subset_Icc_self memb⟩ bad
  refine absurd (close t ht) (not_le.mpr (far.trans_eq ?_))
  congr 1
  · change z i s (a + t) = z i s (φ + t)
    conv_rhs => rw [sa, add_right_comm]
    exact ((per i s hs).int_mul _ _).symm
  · change z j s' (b + t) = z j s' (φ' + t)
    conv_rhs => rw [sb, add_right_comm]
    exact ((per j s' hs').int_mul _ _).symm

/-- **Cartesian coordinates of one size.** -/
theorem uniformStraight_of_directedBand [Finite ι] (hL : 0 < L)
    (hz : DirectedBand v L width z) : UniformStraight v width z := by
  intro d hd
  have per (i : ι) (s : ℝ) (hs : s ∈ Icc 0 width) : Function.Periodic (z i s) L :=
    PeriodicRay.periodic (hz.rays_mem i s hs)
  have one (i : ι) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ p ∈ (Icc 0 width ×ˢ Icc 0 L) ∩ {p : ℝ × ℝ | ∀ k, d ≤ bary v k (z i p.1 p.2)},
        ∃ n c : Point, ‖n‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪n, c⟫ = 0 ∧ ∀ s' ∈ Icc 0 width, |s' - p.1| ≤ ρ →
          ∀ t : ℝ, |t| ≤ ρ → z i s' (p.2 + t) = z i p.1 p.2 + t • c + (s' - p.1) • n := by
    set box : Set (ℝ × ℝ) := Icc 0 width ×ˢ Icc 0 L with hbox
    have cont : ContinuousOn (fun p : ℝ × ℝ => z i p.1 p.2) box :=
      continuous_eval.comp_continuousOn
        (((hz.continuousOn i).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
    have compact : IsCompact (box ∩ {p : ℝ × ℝ | ∀ k, d ≤ bary v k (z i p.1 p.2)}) := by
      have closed : IsClosed {x : Point | ∀ k, d ≤ bary v k x} := by
        rw [ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_bary k)
      have boxc : IsCompact box := isCompact_Icc.prod isCompact_Icc
      exact boxc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed boxc.isClosed closed)
        inter_subset_left
    refine eventually_forall_of_compact compact fun p hp => ?_
    obtain ⟨⟨hs, -⟩, depth⟩ := hp
    have pos (k : Face) : 0 < bary v k (z i p.1 p.2) := hd.trans_le (depth k)
    have hv : AffineIndependent ℝ v := by
      refine (signedContent_ne_zero_iff v).mp fun h0 => ?_
      have h1 := pos 1
      rw [bary, if_neg one_ne_zero, grad, h0, inv_zero, zero_smul, inner_zero_left,
        add_zero] at h1
      exact lt_irrefl _ h1
    obtain ⟨n, c, τ, δ, hn, hc, hnc, hτ, hδ, chart⟩ := hz.straight i p.1 hs p.2
      ((ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr pos)
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds p (lt_min (half_pos hδ) (half_pos hτ))), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ) (half_pos hτ))] with ρ hρ q hqK
    obtain ⟨⟨⟨hq1, -⟩, -⟩, hq⟩ := hqK
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
    have q1 := abs_lt.mp (hq.1.trans_le (min_le_left _ _))
    have q2 := abs_lt.mp (hq.2.trans_le (min_le_right _ _))
    have ρ1 : ρ ≤ δ / 2 := hρ.2.le.trans (min_le_left _ _)
    have ρ2 : ρ ≤ τ / 2 := hρ.2.le.trans (min_le_right _ _)
    refine ⟨n, c, hn, hc, hnc, fun s' hs' hss t ht => ?_⟩
    have ss := abs_le.mp hss
    have tt := abs_le.mp ht
    have h1 := chart s' hs' (abs_le.mpr ⟨by linarith, by linarith⟩) (q.2 + t)
      ⟨by linarith, by linarith⟩
    have h2 := chart q.1 hq1 (abs_le.mpr ⟨by linarith, by linarith⟩) q.2
      ⟨by linarith, by linarith⟩
    rw [h1, h2]
    module
  obtain ⟨ρ, hall, ρ0⟩ := ((eventually_all.mpr one).and self_mem_nhdsWithin).exists
  refine ⟨ρ, ρ0, fun i s hs φ depth => ?_⟩
  set a := toIcoMod hL 0 φ with ha
  have sa : φ = a + toIcoDiv hL 0 φ * L := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hL 0 φ).symm
  have mema := toIcoMod_mem_Ico hL 0 φ
  rw [zero_add, ← ha] at mema
  have shift (s' : ℝ) (hs' : s' ∈ Icc 0 width) (t : ℝ) : z i s' (φ + t) = z i s' (a + t) := by
    conv_lhs => rw [sa, add_right_comm]
    exact (per i s' hs').int_mul _ _
  have value : z i s φ = z i s a := by simpa only [add_zero] using shift s hs 0
  obtain ⟨n, c, hn, hc, hnc, move⟩ := hall i (s, a)
    ⟨⟨hs, Ico_subset_Icc_self mema⟩, fun k => value ▸ depth k⟩
  refine ⟨n, c, hn, hc, hnc, fun s' hs' hss t ht => ?_⟩
  rw [shift s' hs', value]
  exact move s' hs' hss t ht

end HearingTetrahedra.Wave.OrbitCover
