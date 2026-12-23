import HearingTetrahedra.Wave.WedgeFrontKernel.FrontKernelTheorem
import HearingTetrahedra.Wave.WedgeFrontPole.AngleCutoff
import HearingTetrahedra.Wave.WedgeFrontPole.PoleReduction
import HearingTetrahedra.Wave.WedgeFrontPole.RegularOrders

/-!
# The wedge front at an optical azimuth

If one of the two relative azimuths is optical, the tested half-wave operator of the wedge modes
is the principal value of the front kernel plus one half of the optical wave, up to every power
of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- The conditions of the passage to broken lines hold near the reference points for an
adapted angle cutoff. -/
theorem eventually_sheetRegular {ψ φ σ : ℝ} {p₀ : FrontParam} {κ : Direction → ℝ}
    {d : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε) (had : DirectionAdapted σ κ d ε)
    {b : (Fin 3 → ℝ) → ℝ} (hbt : tsupport b ⊆ Metric.ball d ε)
    {x₀ y₀ : Point} (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ σ z.1 z.2) (x₀, y₀))
    (h0 : pairParam ψ φ σ x₀ y₀ = (p₀, ((0 : ℝ), (0 : ℝ)))) :
    ∀ᶠ z in 𝓝 (x₀, y₀), SheetRegular ψ φ σ κ b z.1 z.2 := by
  have k1 := eventually_small_azimuth p₀ (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  rw [← h0] at k1
  filter_upwards [hm.eventually k1] with z hz1
  obtain ⟨a1, a2⟩ := hz1
  refine ⟨a1.trans_le (min_le_right _ _), a2.trans_le (min_le_right _ _), ?_⟩
  intro θ hθ α hα α' hα' hne
  refine had θ hθ α hα α' hα' ?_ _ _ (a1.trans_le (min_le_left _ _))
    (a2.trans_le (min_le_left _ _))
  rw [← dist_eq_norm]
  exact Metric.mem_ball.mp (hbt (subset_tsupport b hne))

/-- The comparison of the sum over the orders of the free kernel along the circular paths
with an integral over the directions, near two reference points. -/
def ArmComparison (ν ψ φ σ : ℝ) (κ : Direction → ℝ) (χ ρ : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ)
    (x₀ y₀ : Point) : Prop :=
  RapidNear (x₀, y₀) fun z K =>
    orderSum ν (pairParam ψ φ σ z.1 z.2).1.2.2.2 (cutWave ρ χ (pairParam ψ φ σ z.1 z.2).1 K) -
      ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * orderSum ν (pairParam ψ φ σ z.1 z.2).1.2.2.2
        (fiberIntegral (phaseSlice κ (pairCutoff σ b) (pairParam ψ φ σ z.1 z.2) K))

/-- The comparison holds for cutoffs in small windows. -/
theorem OrdersDecay.comparison {ν ψ φ σ : ℝ} (hν : 0 < ν) {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) {κ : Direction → ℝ} (hdec : OrdersDecay ν p₀ ((0 : ℝ), (0 : ℝ)) κ)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : ∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1) {ε : ℝ}
    (hone : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, |directionPhase p q - straightLength p₀| < ε →
      κ q = 1) {χ ρ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-1) 1)
    (hχ1 : χ =ᶠ[𝓝 0] 1) (hρ : ContDiff ℝ ∞ ρ) (h0 : tsupport ρ ⊆ Ioi 0)
    (hρs : tsupport ρ ⊆ Ioo (straightLength p₀ - ε) (straightLength p₀ + ε))
    (hρ1 : ρ =ᶠ[𝓝 (straightLength p₀)] 1) {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb1 : b =ᶠ[𝓝 (sinePoint (straightLatitude p₀) 0 0)] 1) {x₀ y₀ : Point}
    (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ σ z.1 z.2) (x₀, y₀))
    (hbase : pairParam ψ φ σ x₀ y₀ = (p₀, ((0 : ℝ), (0 : ℝ)))) :
    ArmComparison ν ψ φ σ κ χ ρ b x₀ y₀ := by
  have hκ1 : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, directionPhase p q ∈ tsupport ρ → κ q = 1 := by
    filter_upwards [hone] with p hp q hq hpq
    refine hp q hq (abs_lt.mpr ?_)
    obtain ⟨a1, a2⟩ := hρs hpq
    exact ⟨by linarith, by linarith⟩
  have h := hdec.time_direction hν hr hr' hκ hc hs hχ hχs hχ1 hρ h0 hρ1 hκ1
    (contDiff_pairCutoff σ hb) (pairCutoff_eventuallyEq_one σ _ hb1)
  exact h.comp hm hbase

/-- The cosine kernel agrees with the front at an optical azimuth if both arms do. -/
theorem rapidNear_front {β ψ φ τ ℓ e₀ : ℝ} {κ κ' : Direction → ℝ} {χ ρ : ℝ → ℝ}
    {b : (Fin 3 → ℝ) → ℝ} {x₀ y₀ : Point}
    (h : ArmCutoffs (Real.pi / β) ψ φ τ ℓ e₀ κ κ' b)
    (hr : ∀ᶠ z in 𝓝 (x₀, y₀), ArmRegular (Real.pi / β) ψ φ τ ℓ e₀ κ κ' b z.1 z.2)
    (h1 : ArmComparison (Real.pi / β) ψ φ τ κ χ ρ b x₀ y₀)
    (h2 : ArmComparison (Real.pi / β) ψ φ (-τ) κ' χ ρ b x₀ y₀)
    (h3 : ∀ᶠ z in 𝓝 (x₀, y₀), ∀ K : ℝ,
      orderSum (Real.pi / β) (pairParam ψ φ (-τ) z.1 z.2).1.2.2.2
        (fiberIntegral (phaseSlice κ' (pairCutoff (-τ) b) (pairParam ψ φ (-τ) z.1 z.2) K)) =
          Complex.I * directionPiece (Real.pi / β) κ' (pairCutoff (-τ) b)
            (pairParam ψ φ (-τ) z.1 z.2) K)
    (h4 : RapidNear (x₀, y₀) fun z K =>
      spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ K)) z.1 z.2 -
        (orderSum (Real.pi / β) (pairParam ψ φ 1 z.1 z.2).1.2.2.2
          (cutWave ρ χ (pairParam ψ φ 1 z.1 z.2).1 K) -
        orderSum (Real.pi / β) (pairParam ψ φ (-1) z.1 z.2).1.2.2.2
          (cutWave ρ χ (pairParam ψ φ (-1) z.1 z.2).1 K))) :
    RapidNear (x₀, y₀) fun z K => spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ K)) z.1 z.2 -
      (principalFront τ (Real.pi / β) ψ φ b K z.1 z.2 + halfOptical τ ψ φ b K z.1 z.2) := by
  refine (h4.add ((h1.sub h2).const_mul (τ : ℂ))).congr ?_
  filter_upwards [hr, h3] with z hz hz3 K _
  rw [h.front_eq hz K, hz3 K]
  rcases h.sign with rfl | rfl
  · push_cast
    ring
  · rw [neg_neg]
    push_cast
    ring

/-- The direction of the straight path has positive radial components. -/
theorem radialRegion_mem_nhds {s : ℝ} (hs : s ^ 2 < 1) :
    radialRegion ∈ 𝓝 (![s, 0, 0] : Fin 3 → ℝ) := by
  have c1 : Continuous fun d : Fin 3 → ℝ => 1 - d 0 ^ 2 - d 1 ^ 2 := by fun_prop
  have c2 : Continuous fun d : Fin 3 → ℝ => 1 - d 0 ^ 2 - d 2 ^ 2 := by fun_prop
  have p1 : 0 < 1 - (![s, 0, 0] : Fin 3 → ℝ) 0 ^ 2 - (![s, 0, 0] : Fin 3 → ℝ) 1 ^ 2 := by
    simpa using hs
  have p2 : 0 < 1 - (![s, 0, 0] : Fin 3 → ℝ) 0 ^ 2 - (![s, 0, 0] : Fin 3 → ℝ) 2 ^ 2 := by
    simpa using hs
  exact ((isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)).mem_nhds ⟨p1, p2⟩

/-- If one relative azimuth is optical, the other one is regular. -/
theorem regular_other {β ψ φ τ : ℝ} (hβ : 0 < β) (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β)
    (hτ : τ = 1 ∨ τ = -1)
    (hopt : Real.cos (Real.pi / β * (ψ - τ * φ)) = Real.cos (Real.pi * (Real.pi / β))) :
    RegularAzimuth (Real.pi / β) (ψ - -τ * φ) := by
  intro h
  rcases hτ with rfl | rfl
  · rw [one_mul] at hopt
    rw [neg_one_mul, sub_neg_eq_add] at h
    exact not_both_optical hβ hψ hφ hopt h
  · rw [neg_one_mul, sub_neg_eq_add] at hopt
    rw [neg_neg, one_mul] at h
    exact not_both_optical hβ hψ hφ h hopt

/-- An even cutoff in the angle of the broken line. -/
theorem exists_even_cutoff : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Icc (-1) 1 ∧
    (∀ v, χ (-v) = χ v) ∧ χ =ᶠ[𝓝 0] 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨χ, χ.contDiff, ?_, χ.neg, χ.eventuallyEq_one⟩
  rw [χ.tsupport_eq]
  intro v hv
  rw [mem_closedBall_zero_iff] at hv
  have h3 : |v| ≤ 1 / 2 := hv
  exact abs_le.mp (h3.trans (by norm_num))

/-- For small windows of the time cutoff and of the direction cutoff, the cosine kernel
agrees with the front at an optical azimuth near the reference points. -/
theorem exists_pole_window {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    (hsin : Real.sin (Real.pi * (Real.pi / β)) ≠ 0) {ψ φ : ℝ} (hψ : ψ ∈ Ioo 0 β)
    (hφ : φ ∈ Ioo 0 β) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hopt : Real.cos (Real.pi / β * (ψ - τ * φ)) = Real.cos (Real.pi * (Real.pi / β)))
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {x₀ y₀ : Point}
    (hx : planePart x₀ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) {ℓ : ℝ}
    (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε → ∀ b : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 - y₀ 2) / ℓ, 0, 0]] 1 → HasCompactSupport b ∧
          tsupport b ⊆ radialRegion ∧
          RapidNear (x₀, y₀) fun z K =>
            spectralKernel β (cosineTransform (WedgeFrontKernel.timeTest ρ K)) z.1 z.2 -
              (principalFront τ (Real.pi / β) ψ φ b K z.1 z.2 +
                halfOptical τ ψ φ b K z.1 z.2) := by
  have hν : 0 < Real.pi / β := div_pos Real.pi_pos hβ.1
  obtain ⟨p1, w1, s1⟩ := polar_point hβ hr hψ hx
  obtain ⟨p2, w2, s2⟩ := polar_point hβ hr' hφ hy
  have hψ' : ψ ∈ Ioo 0 Real.pi := ⟨hψ.1, hψ.2.trans hβ.2⟩
  have hφ' : φ ∈ Ioo 0 Real.pi := ⟨hφ.1, hφ.2.trans hβ.2⟩
  have hbase (σ : ℝ) := pairParam_base σ hr hr' hψ' hφ' hx hy
  have hcont (σ : ℝ) := continuousAt_pairParam ψ φ σ s1 s2
  have hpos : 0 < (r + r') ^ 2 := by positivity
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hpos (sq_nonneg _))
  have hdir : ((x₀ 2 - y₀ 2) / ℓ) ^ 2 < 1 := by
    have hℓ2 : ℓ ^ 2 = (r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2 := by
      rw [hℓ, Real.sq_sqrt (add_pos_of_pos_of_nonneg hpos (sq_nonneg _)).le]
    rw [div_pow, div_lt_one (pow_pos hℓ0 2), hℓ2]
    linarith
  have hlen (σ : ℝ) : straightLength (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ) = ℓ := by
    rw [hℓ, straightLength_base]
  have hpt (σ : ℝ) : sinePoint (straightLatitude (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ)) 0 0 =
      ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] := by
    rw [sinePoint_base hr hr', hlen]
  have hreg := regular_other hβ.1 hψ hφ hτ hopt
  obtain ⟨m, hm, hiso⟩ := exists_isolatedOptical hν hsin hopt
  obtain ⟨χ, hχ, hχs, hχe, hχ1⟩ := exists_even_cutoff
  have hloc := exists_local_cutoff (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ τ) hr hr'
    (opticalRegion_mem_nhds (half_pos hm) hr hr') hτ
  have hang := exists_angle_cutoff (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ (-τ)) hr hr' hreg
    (neg_sign hτ)
  have hord := exists_order_window (ψ := ψ) (φ := φ) hβ hχ hχs hχe hχ1
    (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ 1) hr hr' w1 w2 p1 p2 (hcont 1)
      (congrArg Prod.fst (hbase 1))
  simp only [hpt] at hloc hang
  obtain ⟨κ, hκ, hκc, hκs, ε₁, hε₁, hone, had⟩ := hloc
  obtain ⟨κ', hκ', hκc', hκs', ε₂, hε₂, hone', had'⟩ := hang
  obtain ⟨ε₃, hε₃, hregion⟩ := Metric.mem_nhds_iff.mp (radialRegion_mem_nhds hdir)
  obtain ⟨ε₄, hε₄, hcos⟩ := hord
  obtain ⟨ε, hε, le1, le2, le3, le4, le5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε ≤ ε₄ ∧ ε ≤ ℓ :=
    ⟨min (min ε₁ ε₂) (min ε₃ (min ε₄ ℓ)),
      lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min hε₄ hℓ0)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ε, hε, fun ρ hw b hb hbt hb1 => ?_⟩
  have hρ : ContDiff ℝ ∞ ρ := contDiff_infty.mpr hw.smooth
  have hρ0 : tsupport ρ ⊆ Ioi 0 := fun t ht => by
    have h1 := (hw.support ht).1
    exact mem_Ioi.mpr (by linarith)
  have hwin (σ e : ℝ) (he : ε ≤ e) : tsupport ρ ⊆
      Ioo (straightLength (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ) - e)
        (straightLength (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ) + e) := by
    rw [hlen]
    exact hw.support.trans (Ioo_subset_Ioo (by linarith) (by linarith))
  have hnear (σ : ℝ) : ρ =ᶠ[𝓝 (straightLength (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ))] 1 := by
    rw [hlen]
    exact hw.near_one
  have hbnear (σ : ℝ) : b =ᶠ[𝓝 (sinePoint
      (straightLatitude (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ)) 0 0)] 1 := by
    rw [hpt]
    exact hb1
  have hbc : HasCompactSupport b := HasCompactSupport.intro
    (isCompact_closedBall ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε) fun d hd =>
      image_eq_zero_of_notMem_tsupport fun h => hd (Metric.ball_subset_closedBall (hbt h))
  have hbr : tsupport b ⊆ radialRegion :=
    (hbt.trans (Metric.ball_subset_ball le3)).trans hregion
  refine ⟨hbc, hbr, ?_⟩
  have hcut : ArmCutoffs (Real.pi / β) ψ φ τ m (m / 2) κ κ' b :=
    { pos := hν
      sine := hsin
      isolated := hiso
      sign := hτ
      smooth := hκ
      compact := hκc
      support := hκs
      compact' := hκc'
      support' := fun q hq => ⟨(hκs' hq).1, (hκs' hq).2.1, (hκs' hq).2.2.1⟩
      cutoff_smooth := hb
      cutoff_compact := hbc
      cutoff_support := hbr }
  have hc1 := (ordersDecay_optical (m₀ := ((0 : ℝ), (0 : ℝ))) hν hsin
    (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ τ) hr hr' (half_lt_self hm) hiso hκ hκc
      hκs).comparison hν hr hr' hκ hκc (fun q hq => ⟨(hκs hq).1, (hκs hq).2.1⟩) hone hχ hχs hχ1
        hρ hρ0 (hwin τ _ le1) (hnear τ) hb (hbnear τ) (hcont τ) (hbase τ)
  have hc2 := (ordersDecay_regular (m₀ := ((0 : ℝ), (0 : ℝ))) hν
    (p₀ := baseParam r r' (x₀ 2 - y₀ 2) ψ φ (-τ)) hr hr' hκ' hκc'
      hκs').comparison hν hr hr' hκ' hκc' (fun q hq => ⟨(hκs' hq).1, (hκs' hq).2.1⟩) hone' hχ hχs
        hχ1 hρ hρ0 (hwin (-τ) _ le2) (hnear (-τ)) hb (hbnear (-τ)) (hcont (-τ)) (hbase (-τ))
  have hsum := eventually_orderSum_piece hν ((0 : ℝ), (0 : ℝ)) hκ' hκc' hκs'
    (contDiff_pairCutoff (-τ) hb)
  rw [← hbase (-τ)] at hsum
  have hreg1 := eventually_sheetRegular hε₁ had (hbt.trans (Metric.ball_subset_ball le1))
    (hcont τ) (hbase τ)
  have hreg2 := eventually_sheet hκ' hκc' hκs' hε₂ had' hb
    (hbt.trans (Metric.ball_subset_ball le2)) (hcont (-τ)) (hbase (-τ))
  have haz : ∀ᶠ z in 𝓝 (x₀, y₀),
      |(ψ - τ * φ) - (pairParam ψ φ τ z.1 z.2).1.2.2.2| < m - m / 2 := by
    have c1 : ContinuousAt (fun z : Point × Point =>
        |(ψ - τ * φ) - (pairParam ψ φ τ z.1 z.2).1.2.2.2|) (x₀, y₀) :=
      (continuousAt_const.sub (hcont τ).fst.snd.snd.snd).abs
    refine c1.eventually_lt_const ?_
    have e : (pairParam ψ φ τ x₀ y₀).1.2.2.2 = ψ - τ * φ := by
      rw [hbase τ]
      rfl
    simp only [e, sub_self, abs_zero]
    linarith
  refine rapidNear_front hcut ?_ hc1 hc2 ((hcont (-τ)).eventually hsum)
    (hcos ρ hρ hw.compact hρ0 (hwin 1 _ le4) (hnear 1))
  filter_upwards [hreg1, hreg2, haz] with z z1 z2 z3
  exact ⟨z3.le, z1, z2.1, z2.2⟩

/-- The wave kernel of a wedge near its front when the difference or the sum of the azimuths of the
two points is optical, so that the diffracted front and the direct or reflected front meet. Tested
against a smooth function, the windowed kernel is the sum of a principal-value integral over the
front and one half of the direct or reflected wave, up to a rapidly decaying error. -/
theorem wedgeFrontPole : WedgeFrontPole := by
  intro β hβ hsin ψ hψ φ hφ τ hτ hopt r r' hr hr' x₀ y₀ hx₀ hy₀ ℓ hℓ
  obtain ⟨ε, hε, h⟩ := exists_pole_window hβ hsin hψ hφ hτ hopt hr hr' hx₀ hy₀ hℓ
  refine ⟨ε, hε, fun ρ hw b hb hbt hb1 => ?_⟩
  obtain ⟨hbc, hbr, hmain⟩ := h ρ hw b hb hbt hb1
  obtain ⟨p1, w1, -⟩ := polar_point hβ hr hψ hx₀
  obtain ⟨p2, w2, -⟩ := polar_point hβ hr' hφ hy₀
  exact tested_measurable hβ (contDiff_infty.mpr hw.smooth) hw.compact
    (wedgePairs_mem_nhds hβ w1 w2 p1 p2)
    (T := fun K x y => principalFront τ (Real.pi / β) ψ φ b K x y + halfOptical τ ψ φ b K x y)
    (fun K => measurable_front τ (Real.pi / β) ψ φ hb.continuous hbc hbr K) hmain

end HearingTetrahedra.Wave.WedgeFrontPole
