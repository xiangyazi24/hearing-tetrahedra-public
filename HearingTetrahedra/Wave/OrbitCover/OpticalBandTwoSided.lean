import HearingTetrahedra.Wave.OrbitCover.OpticalBandReduction
import HearingTetrahedra.Wave.ImageEvaluation.ImageBandPath

/-! # The two sided chart of an unfolded ray

A ray which is a closed path of folded straight pieces is displaced along a unit vector `e`
normal to its direction and fixed by the linear holonomy. The displaced rays are a two sided
chart modulo time shifts: continuity comes from the displacement, injectivity from the period,
and the neighbourhood property from the hypothesis that all nearby rays unfold along the same
data. -/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- Two paths with the same unfolding data and the same start are equal. -/
theorem unfolding_unique (_hv : AffineIndependent ℝ v) {y z : ℝ → Point}
    (hy : Unfolding v y L n τ d M c) (hz : Unfolding v z L n τ d M c) (h0 : y 0 = z 0) :
    y = z := by
  have hstart : ∀ j, y (τ j) = z (τ j) := by
    intro j
    induction j with
    | zero => rw [hy.zero, h0]
    | succ j ih =>
      apply (M j).injective
      rw [hy.join j, hz.join j, ih]
  have hpiece : ∀ j, ∀ s ∈ Icc (τ j) (τ (j + 1)), y s = z s := by
    intro j s hs
    rw [(hy.piece j s hs).1, (hz.piece j s hs).1, hstart j]
  have hcover : ∀ k, ∀ s ∈ Icc (0:ℝ) (τ (k + 1)), y s = z s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      exact hpiece 0 s ⟨by rw [hy.zero]; exact hs.1, hs.2⟩
    | succ k ih =>
      intro s hs
      rcases le_total s (τ (k + 1)) with h | h
      · exact ih s ⟨hs.1, h⟩
      · exact hpiece (k + 1) s ⟨h, hs.2⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hy.count
  have hL : τ (m + 1) = L := by
    have h1 := hy.time_period 0
    rw [zero_add, hy.zero, zero_add] at h1
    rwa [← hm]
  funext s
  obtain ⟨k, hk⟩ : ∃ k : ℤ, s = toIcoMod hy.pos 0 s + k * L :=
    ⟨toIcoDiv hy.pos 0 s, by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul hy.pos 0 s).symm⟩
  have ht := toIcoMod_mem_Ico hy.pos 0 s
  rw [zero_add] at ht
  rw [hk, hy.periodic.int_mul k, hz.periodic.int_mul k]
  exact hcover m _ ⟨ht.1, hL.symm ▸ ht.2.le⟩

/-- An unfolded path starts as a straight line, on both sides of time zero. -/
theorem unfolding_straight (hv : AffineIndependent ℝ v) {z : ℝ → Point}
    (hz : Unfolding v z L n τ d M c) {m : ℕ} (hm : n = m + 1) {u : ℝ}
    (hu1 : |u| ≤ τ 1) (hu2 : |u| ≤ L - τ m) (hint : ∀ k, 0 < bary v k (z 0 + u • d 0)) :
    z u = z 0 + u • d 0 := by
  have hfold : ∀ j, HasChart v (c j) → (∀ k, 0 ≤ bary v k (c j)) →
      fold v (c j) (z 0 + u • d 0) = z 0 + u • d 0 := by
    intro j hch hin
    obtain ⟨I, U, e, hc⟩ := hch
    have h1 : (1 : Point ≃ᵃⁱ[ℝ] Point) ∈ contactGroup v (contactFaces v (c j)) := one_mem _
    have h2 := fold_eq hv hc hin (z := z 0 + u • d 0) h1
      (show (1 : Point ≃ᵃⁱ[ℝ] Point) (z 0 + u • d 0) ∈ closedCone v (c j) from
        fun k _ => (hint k).le)
    exact h2
  have hτL : τ (m + 1) = L := by
    have h1 := hz.time_period 0
    rw [zero_add, hz.zero, zero_add] at h1
    rwa [← hm]
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu1
    have h1 := (hz.piece 0 u ⟨by rw [hz.zero]; exact h, hu1⟩).1
    rw [hz.zero, sub_zero] at h1
    rw [h1, hfold 0 (hz.chart 0) (hz.center 0)]
  · rw [abs_of_neg h] at hu2
    have hmem : L + u ∈ Icc (τ m) (τ (m + 1)) := ⟨by linarith, by linarith⟩
    have h1 := (hz.piece m _ hmem).1
    have h2 : z (τ (m + 1)) = z 0 := by
      rw [hτL]
      simpa using hz.periodic 0
    have h3 : z (τ m) + (L + u - τ m) • d m = M m (z 0 + u • d 0) := by
      have h4 := hz.join m
      have h5 := hz.turn m
      have h6 : d (m + 1) = d 0 := by
        have := hz.dir_period 0
        rwa [zero_add, hm] at this
      rw [motion_add, map_smul, ← h6, h5, ← h2, h4, hτL, add_assoc, ← add_smul]
      congr 2
      ring
    have h7 : z (L + u) = z u := by
      rw [add_comm]
      exact hz.periodic u
    obtain ⟨I, U, e, hc⟩ := hz.chart m
    rw [← h7, h1, h3, fold_motion hv hc (hz.center m) (hz.motion m),
      hfold m (hz.chart m) (hz.center m)]

/-- Every ray near a member of the displaced family unfolds along the same data, after a small
time shift which makes its start a normal displacement of the start of `y`. -/
def NearbyRaysUnfold (v : Fin 4 → Point) (L : ℝ) (n : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point)
    (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point) (y : Path) (e : Point) : Prop :=
  ∃ r > 0, ∀ y' : Path, Unfolding v y' L n τ d M c → ∀ b : ℝ, |b| < r → y' 0 = y 0 + b • e →
    ∀ ε > 0, ∀ᶠ z : Path in 𝓝 y', z ∈ rays v L → ∃ θ b' : ℝ, |b' - b| < ε ∧
      Unfolding v (timeShift z θ) L n τ d M c ∧ timeShift z θ 0 = y 0 + b' • e

/-- **The two sided chart.** -/
theorem exists_twoSided_bandChart (hv : AffineIndependent ℝ v) {y : Path}
    (h : Unfolding v y L n τ d M c) {e : Point} (he : ‖e‖ = 1)
    (hfix : (holonomy M n).linearIsometryEquiv e = e) (horth : ⟪e, d 0⟫ = 0)
    (hprim : ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L)
    (hnear : NearbyRaysUnfold v L n τ d M c y e) :
    ∃ cf, BandChart (rays v L) (Ioo (-1) 1) y cf := by
  obtain ⟨ρ, hρ, Y, hY, hlip⟩ := h.exists_displaced hv y.continuous
  obtain ⟨r₀, hr₀, hnear⟩ := hnear
  have hL := h.pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr h.count
  have hnorm (b : ℝ) : ‖b • e‖ = |b| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hfixb (b : ℝ) : (holonomy M n).linearIsometryEquiv (b • e) = b • e := by
    rw [map_smul, hfix]
  have hYb (b : ℝ) (hb : |b| < ρ) := hY (b • e) (by rwa [hnorm]) (hfixb b)
  have hlipb (b b' : ℝ) (hb : |b| < ρ) (hb' : |b'| < ρ) (s : ℝ) :
      dist (Y (b • e) s) (Y (b' • e) s) ≤ |b - b'| := by
    refine (hlip _ _ (by rwa [hnorm]) (hfixb b) (by rwa [hnorm]) (hfixb b') s).trans_eq ?_
    rw [dist_eq_norm, ← sub_smul, hnorm]
  have hzero : Y ((0:ℝ) • e) = y := by
    ext1 s
    have h1 := (hYb 0 (by simpa using hρ)).2.2.2.2 s
    rw [zero_smul, norm_zero] at h1
    rw [zero_smul]
    exact dist_le_zero.mp h1
  -- the straight start, uniformly in the displacement
  obtain ⟨rint, hrint, hball⟩ : ∃ r > 0, ∀ x, dist x (y 0) < r → ∀ k, 0 < bary v k x := by
    have hopen : IsOpen {x : Point | ∀ k, 0 < bary v k x} := by
      have h1 : {x : Point | ∀ k, 0 < bary v k x} = ⋂ k, {x | 0 < bary v k x} := by
        ext x
        simp
      rw [h1]
      refine isOpen_iInter_of_finite fun k => isOpen_lt continuous_const ?_
      unfold bary
      fun_prop
    have h0 : y 0 ∈ {x : Point | ∀ k, 0 < bary v k x} := fun k => by
      have := h.inside 0 k
      rwa [h.zero] at this
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen _ h0
    exact ⟨r, hr, fun x hx => hsub hx⟩
  have hτ1 : 0 < τ 1 := by
    have := h.mono 0
    rwa [h.zero] at this
  have hτm : τ m < L := by
    have h1 := h.time_period 0
    rw [zero_add, h.zero, zero_add, hm] at h1
    rw [← h1]
    exact h.mono m
  set δ := min (min (τ 1) (L - τ m)) (rint / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hτ1 (sub_pos.mpr hτm)) (half_pos hrint)
  have hstraight (b : ℝ) (hb : |b| < ρ) (hb' : |b| < rint / 2) (u : ℝ) (hu : |u| < δ) :
      Y (b • e) u = y 0 + b • e + u • d 0 := by
    have hz := (hYb b hb).2.2.1
    have h0 := (hYb b hb).2.2.2.1
    have h1 : |u| ≤ τ 1 := hu.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |u| ≤ L - τ m := hu.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 := unfolding_straight hv hz hm h1 h2 (fun k => hball _ (by
      rw [h0, dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [hnorm, norm_smul, h.norm, mul_one, Real.norm_eq_abs]
      linarith [hu.trans_le (min_le_right (min (τ 1) (L - τ m)) (rint/2))]) k)
    rw [h3, h0]
  -- injectivity for small displacements
  obtain ⟨r, hr, hinj⟩ : ∃ r > 0, ∀ b t θ : ℝ, |b| < r → |t| < r →
      timeShift (Y (b • e)) θ = Y (t • e) → b = t := by
    by_contra hcon
    push Not at hcon
    have hseq (k : ℕ) := hcon (min (min ρ (rint/2)) (1/(k+1)))
      (lt_min (lt_min hρ (half_pos hrint)) (by positivity))
    choose b t θ hb ht heq hne using hseq
    have hbρ (k) : |b k| < ρ := (hb k).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have htρ (k) : |t k| < ρ := (ht k).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hbr (k) : |b k| < rint/2 := (hb k).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have htr (k) : |t k| < rint/2 := (ht k).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlim (a : ℕ → ℝ) (ha : ∀ k : ℕ, |a k| < 1/((k:ℝ)+1)) : Tendsto a atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (ha k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hb0 := hlim b (fun k => (hb k).trans_le (min_le_right _ _))
    have ht0 := hlim t (fun k => (ht k).trans_le (min_le_right _ _))
    -- reduce the shifts to one period
    set φ : ℕ → ℝ := fun k => toIcoMod hL 0 (θ k) with hφ
    have hφmem (k) : φ k ∈ Icc (0:ℝ) L := by
      have := toIcoMod_mem_Ico hL 0 (θ k)
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    have hper (k) : Function.Periodic (Y (b k • e)) L := (hYb _ (hbρ k)).2.2.1.periodic
    have heqφ (k) (u : ℝ) : Y (b k • e) (u + φ k) = Y (t k • e) u := by
      have h1 := congrArg (fun p : Path => p u) (heq k)
      change Y (b k • e) (u + θ k) = Y (t k • e) u at h1
      rw [← h1]
      have h2 : θ k = φ k + (toIcoDiv hL 0 (θ k) : ℝ) * L := by
        rw [← zsmul_eq_mul]
        exact (toIcoMod_add_toIcoDiv_zsmul hL 0 (θ k)).symm
      conv_rhs => rw [h2, ← add_assoc]
      exact ((hper k).int_mul _ _).symm
    obtain ⟨θ', hθ', σ, hσ, hσlim⟩ := isCompact_Icc.tendsto_subseq hφmem
    have hσat := hσ.tendsto_atTop
    have hunif (a : ℕ → ℝ) (ha : ∀ k, |a k| < ρ) (ha0 : Tendsto a atTop (𝓝 0))
        (u : ℕ → ℝ) (u0 : ℝ) (hu : Tendsto u atTop (𝓝 u0)) :
        Tendsto (fun k => Y (a k • e) (u k)) atTop (𝓝 (y u0)) := by
      have h1 : Tendsto (fun k => y (u k)) atTop (𝓝 (y u0)) :=
        (y.continuous.tendsto _).comp hu
      refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
        (by simpa using ha0.abs))
      have h2 := hlipb 0 (a k) (by simpa using hρ) (ha k) (u k)
      rwa [hzero, zero_sub, abs_neg] at h2
    have hperiod : ∀ u, y (u + θ') = y u := by
      intro u
      have h1 := hunif (b ∘ σ) (fun k => hbρ _) (hb0.comp hσat) (fun k => u + φ (σ k)) (u + θ')
        (tendsto_const_nhds.add hσlim)
      have h2 := hunif (t ∘ σ) (fun k => htρ _) (ht0.comp hσat) (fun _ => u) u tendsto_const_nhds
      exact tendsto_nhds_unique (h1.congr fun k => heqφ (σ k) u) h2
    obtain ⟨K, hK⟩ := hprim θ' hperiod
    have hsmall : Tendsto (fun k => φ (σ k) - θ') atTop (𝓝 0) := by
      simpa using hσlim.sub_const θ'
    obtain ⟨k, hk⟩ := ((tendsto_order.mp (by simpa using hsmall.abs :
      Tendsto (fun k => |φ (σ k) - θ'|) atTop (𝓝 0))).2 δ hδ0).exists
    set j := σ k with hj
    set u := φ j - θ' with hu
    have h1 : Y (b j • e) u = y 0 + t j • e := by
      have h2 := heqφ j 0
      rw [zero_add] at h2
      have h3 : φ j = u + (K:ℝ) * L := by rw [hu, hK]; ring
      rw [h3, (hper j).int_mul K u] at h2
      rw [h2, hstraight _ (htρ j) (htr j) 0 (by simpa using hδ0), zero_smul, add_zero]
    rw [hstraight _ (hbρ j) (hbr j) u hk, add_assoc] at h1
    have h4 := congrArg (fun x => ⟪x, e⟫) (add_left_cancel h1)
    simp only [inner_add_left, real_inner_smul_left] at h4
    rw [real_inner_comm e (d 0), horth, mul_zero, add_zero, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, mul_one] at h4
    exact hne j h4
  -- the chart
  set s₀ := min (min (min ρ r) (min r₀ (rint/2))) 1 with hs₀
  have hs0 : 0 < s₀ :=
    lt_min (lt_min (lt_min hρ hr) (lt_min hr₀ (half_pos hrint))) one_pos
  have hsρ : s₀ ≤ ρ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsr : s₀ ≤ r := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsr₀ : s₀ ≤ r₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) : |s * s₀| < s₀ := by
    rw [abs_mul, abs_of_pos hs0]
    exact mul_lt_of_lt_one_left hs0 (abs_lt.mpr hs)
  refine ⟨fun s => Y ((s * s₀) • e), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hLip : LipschitzWith (Real.toNNReal s₀ + 1)
        (fun p : Ioo (-1:ℝ) 1 × ℝ => Y ((p.1.1 * s₀) • e) p.2) := by
      refine LipschitzWith.of_dist_le_mul fun p q => ?_
      have h1 := hlipb (p.1.1 * s₀) (q.1.1 * s₀) ((hsm _ p.1.2).trans_le hsρ)
        ((hsm _ q.1.2).trans_le hsρ) p.2
      have h2 := (lipschitz_of_periodicRay
        (hYb _ ((hsm _ q.1.2).trans_le hsρ)).1).dist_le_mul p.2 q.2
      rw [NNReal.coe_one, one_mul] at h2
      refine (dist_triangle _ (Y ((q.1.1 * s₀) • e) p.2) _).trans ((add_le_add h1 h2).trans ?_)
      have h3 : |p.1.1 * s₀ - q.1.1 * s₀| = s₀ * dist p.1 q.1 := by
        rw [← sub_mul, abs_mul, abs_of_pos hs0, mul_comm, Subtype.dist_eq, Real.dist_eq]
      rw [h3, NNReal.coe_add, Real.coe_toNNReal _ hs0.le, NNReal.coe_one, add_mul, one_mul,
        Prod.dist_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs0.le) (le_max_right _ _)
    exact hLip.continuous
  · rw [zero_mul, hzero]
  · exact fun s hs => (hYb _ ((hsm s hs).trans_le hsρ)).1
  · intro s hs t ht hmem
    obtain ⟨θ, hθ⟩ := hmem
    exact mul_right_cancel₀ hs0.ne'
      (hinj _ _ θ ((hsm s hs).trans_le hsr) ((hsm t ht).trans_le hsr) hθ)
  · rintro U hU s ⟨hsU, hsJ⟩
    have hb := hsm s hsJ
    have hb0 := (hYb _ (hb.trans_le hsρ)).2.2.2.1
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hU.inter isOpen_Ioo) s ⟨hsU, hsJ⟩
    filter_upwards [hnear _ (hYb _ (hb.trans_le hsρ)).2.2.1 _ (hb.trans_le hsr₀) hb0 (ε * s₀)
      (mul_pos hε hs0)] with z hz hzr
    obtain ⟨θ, b', hb', hunf, h0⟩ := hz hzr
    set t := b' / s₀ with ht
    have htb : t * s₀ = b' := div_mul_cancel₀ _ hs0.ne'
    have htmem : t ∈ U ∩ Ioo (-1) 1 := by
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq]
      refine lt_of_mul_lt_mul_right ?_ hs0.le
      have h1 : |t - s| * s₀ = |b' - s * s₀| := by
        rw [← htb, ← sub_mul, abs_mul, abs_of_pos hs0]
      rwa [h1]
    refine ⟨t, htmem, ?_⟩
    have hbt : |b'| < ρ := by
      rw [← htb]
      exact (hsm t htmem.2).trans_le hsρ
    have h1 := unfolding_unique hv hunf (hYb b' hbt).2.2.1 (by
      rw [h0, (hYb b' hbt).2.2.2.1])
    refine ⟨-θ, ?_⟩
    ext1 u
    have h2 := congrFun h1 (u - θ)
    change z (u - θ + θ) = Y (b' • e) (u - θ) at h2
    rw [sub_add_cancel] at h2
    change Y ((t * s₀) • e) (u + -θ) = z u
    rw [htb, h2, sub_eq_add_neg]

end HearingTetrahedra.Wave.OrbitCover
