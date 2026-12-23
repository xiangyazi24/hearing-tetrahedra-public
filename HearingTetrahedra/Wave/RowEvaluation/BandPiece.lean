import HearingTetrahedra.Wave.RowEvaluation.BandPieceMark
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The trace of a glide band

The chains of a band have one glide as product of motions. Their trace is the glide profile times
the average weight per length, up to a rapidly decaying term. The weights of the single marks enter
only through the average of their sum.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ} {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
  {L : ℝ}

/-- **The closed lines of a glide.** A straight closed tuple with positive total delay lies on a ray
of the band. -/
theorem IsGlide.straight (h : IsGlide G E p L) (hL : 0 < L) {ν : Fin (m + 1) → Point}
    {z : MarkedPoint m} (hz : UnfoldsAlong (closedMotions m G) ν z) (hT : 0 < ∑ j, z.2 j) :
    ∑ j, z.2 j = L ∧ normalCoord E p (z.1 0) = 0 ∧
      ∀ j, z.1 j = p + bandShift E (bandCoord E p (z.1 0)) + markTime z.2 j • E 0 := by
  have h1 (j : Fin m) : ν j.succ = ν j.castSucc := by
    have h2 := (hz j.castSucc).2.2
    rw [closedMotions_castSucc, Fin.coeSucc_eq_succ] at h2
    exact h2
  have h2 (j : Fin (m + 1)) : ν j = ν 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [h1, ih]
  have h3 (j : Fin (m + 1)) : z.1 j = z.1 0 + markTime z.2 j • ν 0 := by
    induction j using Fin.induction with
    | zero =>
      have h4 : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
        ext i
        simp
      simp [markTime, h4]
    | succ j ih =>
      have h4 := (hz j.castSucc).2.1
      rw [gapVector, closedMotions_castSucc, Fin.coeSucc_eq_succ, h2] at h4
      have h5 : markTime z.2 j.succ = markTime z.2 j.castSucc + z.2 j.castSucc := by
        have h6 : Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
          ext i
          simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
            Fin.val_castSucc]
          omega
        rw [markTime, h6, Finset.sum_insert (by simp), markTime, add_comm]
      have h7 : z.1 j.succ = z.1 j.castSucc + z.2 j.castSucc • ν 0 := by
        rw [← h4]
        simp
      rw [h7, ih, h5, add_smul, add_assoc]
  have h4 : G (z.1 0) - z.1 0 = (∑ j, z.2 j) • ν 0 := by
    have h5 := (hz (Fin.last m)).2.1
    rw [gapVector, closedMotions_last, Fin.last_add_one, h2, h3 (Fin.last m)] at h5
    have h6 : ∑ j, z.2 j = markTime z.2 (Fin.last m) + z.2 (Fin.last m) := by
      have h7 : Finset.univ = insert (Fin.last m) (Finset.Iio (Fin.last m)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]
        exact (Fin.le_last i).eq_or_lt
      rw [h7, Finset.sum_insert (by simp), markTime, add_comm]
    rw [h6, add_smul, ← h5]
    abel
  have h5 : G.linearIsometryEquiv (ν 0) = ν 0 := by
    have h6 := (hz (Fin.last m)).2.2
    rwa [closedMotions_last, Fin.last_add_one, h2 (Fin.last m)] at h6
  have h6 : ⟪ν 0, E 2⟫ = 0 := by
    have h7 := G.linearIsometryEquiv.inner_map_map (ν 0) (E 2)
    rw [h5, h.normal, inner_neg_right] at h7
    linarith
  have h7 := h.displacement (z.1 0)
  rw [h4] at h7
  have h8 : normalCoord E p (z.1 0) = 0 := by
    have h9 := congrArg (fun y => ⟪y, E 2⟫) h7
    have h10 : ⟪E 0, E 2⟫ = 0 := E.inner_eq_zero (by decide)
    have h11 : ⟪E 2, E 2⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, E.norm_eq_one, one_pow]
    simp only [real_inner_smul_left, h6, inner_sub_left, h10, h11] at h9
    linarith
  rw [h8, mul_zero, zero_smul, sub_zero] at h7
  have hν : ‖ν 0‖ = 1 := (hz 0).1
  have h9 : ∑ j, z.2 j = L := by
    have h10 := congrArg norm h7
    rwa [norm_smul, norm_smul, hν, E.norm_eq_one, mul_one, mul_one, Real.norm_of_nonneg hT.le,
      Real.norm_of_nonneg hL.le] at h10
  rw [h9] at h7
  have h10 : ν 0 = E 0 := smul_right_injective _ hL.ne' h7
  refine ⟨h9, h8, fun j => ?_⟩
  have h11 := bandPoint_coord E p (z.1 0)
  rw [bandPoint, h8, zero_smul, add_zero] at h11
  rw [h11, ← h10]
  exact h3 j

/-- The times of the marks are bounded by the sum of the lengths of the delays. -/
theorem abs_markTime_le (t : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : |markTime t j| ≤ ∑ l, |t l| :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)

/-- The average keeps the positivity of the total delay. -/
theorem bandAverage_total_pos {W : MarkedPoint m → ℂ} (hW : HasCompactSupport W)
    (hpos : ∀ z ∈ tsupport W, 0 < ∑ j, z.2 j) (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point)
    (F : MarkedPoint m → ℂ) :
    ∀ z ∈ tsupport (fun z => F z * bandAverage E p W z), 0 < ∑ j, z.2 j := by
  have hc : Continuous fun z : MarkedPoint m => ∑ j, z.2 j := by fun_prop
  let K := (fun z : MarkedPoint m => ∑ j, z.2 j) '' tsupport W
  have hK : IsClosed K := (hW.isCompact.image hc).isClosed
  intro z hz
  have h1 : z ∈ (fun z : MarkedPoint m => ∑ j, z.2 j) ⁻¹' K := by
    refine closure_minimal (fun y hy => ?_) (hK.preimage hc) hz
    by_contra hne
    have h2 (x : Fin (m + 1) → Point) : W (x, y.2) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h3 => hne ⟨_, h3, rfl⟩
    refine hy ?_
    simp [bandAverage, mirrorAverage, h2]
  obtain ⟨y, hy, h4⟩ := h1
  have h5 : (∑ j, y.2 j) = ∑ j, z.2 j := h4
  rw [← h5]
  exact hpos y hy

/-- **The trace of a glide band.** The sum of the chains is the average weight per length times the
glide profile, up to a rapidly decaying term. -/
theorem BandWeights.rapidDecay_band {ι : Type*} [Fintype ι]
    {M : ι → Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {w : ι → MarkedPoint m → ℂ}
    {Θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {c : ℂ} (h : BandWeights M w G E p L Θ c)
    (hΘ : BandLaw Θ ρ L) (hL : 0 < L) :
    RapidDecay fun k => ∑ i, freeChain (M i) (w i) k -
      c / ((4 * Real.pi * L : ℝ) : ℂ) * glideProfile L k := by
  have hG := h.glide
  let W : MarkedPoint m → ℂ := fun z => ∑ i, unfoldWeight (M i) (w i) z
  have hui (i : ι) : JointTest (unfoldWeight (M i) (w i)) := jointTest_unfoldWeight (h.test i) (M i)
  have hW : JointTest W := jointTest_sum _ fun i _ => hui i
  have hsumc : Continuous fun z : MarkedPoint m => ∑ j, z.2 j := by fun_prop
  have hWpos : ∀ z ∈ tsupport W, 0 < ∑ j, z.2 j := by
    let K : Set ℝ := ⋃ i, (fun z : MarkedPoint m => ∑ j, z.2 j) '' tsupport (w i)
    have hK : IsClosed K :=
      isClosed_iUnion_of_finite fun i => ((h.test i).2.isCompact.image hsumc).isClosed
    intro z hz
    have h1 : z ∈ (fun z : MarkedPoint m => ∑ j, z.2 j) ⁻¹' K := by
      refine closure_minimal (fun y hy => ?_) (hK.preimage hsumc) hz
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact mem_iUnion.mpr ⟨i, _, subset_tsupport _ hi, rfl⟩
    obtain ⟨i, y, hy, h2⟩ := mem_iUnion.mp h1
    have h3 : (∑ j, y.2 j) = ∑ j, z.2 j := h2
    rw [← h3]
    exact h.positive i y hy
  -- the cutoffs
  let B : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let a : ℝ × ℝ → ℂ := fun v => (B.normed volume v : ℂ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp B.contDiff_normed
  have hac : HasCompactSupport a := B.hasCompactSupport_normed.comp_left (g := Complex.ofReal) rfl
  have ha1 : ∫ v, a v = 1 := by
    simp only [a]
    rw [integral_complex_ofReal, B.integral_normed, Complex.ofReal_one]
  let Z : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ζ : ℝ → ℂ := fun s => (Z s : ℂ)
  have hζ : ContDiff ℝ ∞ ζ := Complex.ofRealCLM.contDiff.comp Z.contDiff
  have hζc : HasCompactSupport ζ := Z.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have hζ1 : ζ =ᶠ[𝓝 0] 1 := by
    filter_upwards [Z.eventuallyEq_one] with s hs
    simp only [ζ, hs, Pi.one_apply, Complex.ofReal_one]
  let A := bandWeight E p c a ζ
  obtain ⟨hA, hAc⟩ := bandWeight_facts E p c ha hac hζ hζc
  obtain ⟨r₁, hr₁⟩ := hAc.isCompact.isBounded.exists_norm_le
  obtain ⟨r₂, hr₂⟩ := (hAc.isCompact.image G.continuous).isBounded.exists_norm_le
  obtain ⟨s₁, hs₁⟩ := (hΘ.compact.isCompact.image
    (f := fun t : Fin (m + 1) → ℝ => ∑ j, |t j|) (by fun_prop)).isBounded.exists_norm_le
  let r₀ := max (max r₁ r₂) 0
  let S := max s₁ 0
  have hr₀ : 0 ≤ r₀ := le_max_right _ _
  have hS : 0 ≤ S := le_max_right _ _
  have hΘS (t : Fin (m + 1) → ℝ) (ht : t ∈ tsupport Θ) : ∑ j, |t j| ≤ S :=
    (le_abs_self _).trans ((hs₁ _ ⟨t, ht, rfl⟩).trans (le_max_left _ _))
  let X : ContDiffBump (0 : Point) := ⟨r₀ + S + 1, r₀ + S + 2, by positivity, by linarith⟩
  let χ : Point → ℂ := fun y => (X y : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp X.contDiff
  have hχc : HasCompactSupport χ := X.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have hone (y : Point) (hy : ‖y‖ < r₀ + S + 1) : χ y = 1 := by
    simp only [χ]
    rw [X.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy.le), Complex.ofReal_one]
  -- the two weights
  obtain ⟨hW₁, he⟩ := hG.freeChain_bandAverage ha hac ha1 hW
  let W₁ : MarkedPoint m → ℂ := fun z => a (bandCoord E p (z.1 0)) * bandAverage E p W z
  let W₂ : MarkedPoint m → ℂ := plateauWeight A χ Θ
  have hW₂ : JointTest W₂ := jointTest_plateauWeight hA hAc hχ hχc hΘ.smooth hΘ.compact
  have hW₂' : JointTest fun z => (-1 : ℂ) * W₂ z := jointTest_const_mul _ hW₂
  have hD : JointTest fun z => W₁ z + (-1 : ℂ) * W₂ z := jointTest_add hW₁ hW₂'
  have hpos₂ : ∀ z ∈ tsupport W₂, 0 < ∑ j, z.2 j := fun z hz => by
    refine hΘ.positive z.2 ?_
    refine closure_minimal (t := (fun z : MarkedPoint m => z.2) ⁻¹' tsupport Θ) (fun y hy => ?_)
      ((isClosed_tsupport Θ).preimage continuous_snd) hz
    exact subset_tsupport _ fun h0 => right_ne_zero_of_mul hy (by simp [h0])
  have hcoord : Continuous fun z : MarkedPoint m => bandCoord E p (z.1 0) :=
    (contDiff_bandCoord E p).continuous.comp (by fun_prop)
  have hnormal : Continuous fun z : MarkedPoint m => normalCoord E p (z.1 0) := by
    unfold normalCoord
    fun_prop
  have hD0 : RapidDecay (freeChain (closedMotions m G) fun z => W₁ z + (-1 : ℂ) * W₂ z) := by
    refine rapidDecay_freeChain _ hD fun z hz ν hν => ?_
    have hT : 0 < ∑ j, z.2 j := by
      rcases tsupport_add W₁ (fun z => (-1 : ℂ) * W₂ z) hz with h1 | h1
      · exact bandAverage_total_pos hW.2 hWpos E p _ z h1
      · exact hpos₂ z (tsupport_mul_subset_right h1)
    obtain ⟨h1, h2, h3⟩ := hG.straight hL hν hT
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    -- the average near the tuple
    have h4 : ∀ᶠ y in 𝓝 z, bandAverage E p W y = c * Θ y.2 := by
      let v := bandCoord E p (z.1 0)
      let τ : MarkedPoint m → MarkedPoint m := fun y => (shiftTuple E y.1 (-v), y.2)
      have hneg : bandShift E (-v) = -bandShift E v := by
        simp only [bandShift, Prod.fst_neg, Prod.snd_neg, neg_smul]
        abel
      have hτ : Continuous τ := by
        change Continuous fun y : MarkedPoint m => ((fun j => y.1 j + bandShift E (-v), y.2) :
          MarkedPoint m)
        fun_prop
      have h5 := h.average (τ z) (fun j => by
        simp only [τ, shiftTuple, hneg]
        rw [h3 j]
        abel) h1
      filter_upwards [hτ.continuousAt.eventually h5] with y hy
      rw [← bandAverage_shift E p hW y (-v)]
      exact hy
    have h6 : ∀ᶠ y : MarkedPoint m in 𝓝 z, ζ (normalCoord E p (y.1 0)) = 1 := by
      have h7 : Tendsto (fun y : MarkedPoint m => normalCoord E p (y.1 0)) (𝓝 z) (𝓝 0) := by
        rw [← h2]
        exact hnormal.continuousAt
      exact h7.eventually hζ1
    by_cases h8 : z.2 ∈ tsupport Θ
    · by_cases h9 : z.1 0 ∈ tsupport A
      · have h10 (j : Fin (m + 1)) : ‖z.1 j‖ < r₀ + S + 1 := by
          have h11 : z.1 j = z.1 0 + markTime z.2 j • E 0 := by
            have h12 := bandPoint_coord E p (z.1 0)
            rw [bandPoint, h2, zero_smul, add_zero] at h12
            rw [h3 j, h12]
          have h13 : ‖markTime z.2 j • E 0‖ ≤ S := by
            rw [norm_smul, E.norm_eq_one, mul_one]
            exact (abs_markTime_le z.2 j).trans (hΘS z.2 h8)
          have h14 : ‖z.1 0‖ ≤ r₀ :=
            (hr₁ _ h9).trans ((le_max_left _ _).trans (le_max_left _ _))
          rw [h11]
          exact (norm_add_le _ _).trans_lt (by linarith)
        have h15 : ∀ᶠ y : MarkedPoint m in 𝓝 z, ∀ j, ‖y.1 j‖ < r₀ + S + 1 := by
          refine eventually_all.mpr fun j => ?_
          exact (by fun_prop : Continuous fun y : MarkedPoint m => ‖y.1 j‖).continuousAt.eventually
            (gt_mem_nhds (h10 j))
        filter_upwards [h4, h6, h15] with y h16 h17 h18
        have h19 : ∏ j : Fin m, χ (y.1 j.succ) = 1 :=
          Finset.prod_eq_one fun j _ => hone _ (h18 _)
        simp only [W₁, W₂, plateauWeight, A, bandWeight, h16, h17, h19, Pi.zero_apply]
        ring
      · have h10 : ∀ᶠ y : MarkedPoint m in 𝓝 z, A (y.1 0) = 0 :=
          (by fun_prop : Continuous fun y : MarkedPoint m => y.1 0).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp h9)
        filter_upwards [h4, h6, h10] with y h16 h17 h18
        have h19 : c * a (bandCoord E p (y.1 0)) = 0 := by
          simpa only [A, bandWeight, h17, mul_one] using h18
        simp only [W₁, W₂, plateauWeight, h16, h18, Pi.zero_apply]
        linear_combination (Θ y.2 : ℂ) * h19
    · have h10 : ∀ᶠ y : MarkedPoint m in 𝓝 z, Θ y.2 = 0 :=
        (continuous_snd.continuousAt (x := z)).eventually (notMem_tsupport_iff_eventuallyEq.mp h8)
      filter_upwards [h4, h10] with y h16 h17
      simp only [W₁, W₂, plateauWeight, h16, h17, Pi.zero_apply, Complex.ofReal_zero]
      ring
  have hmain := hG.rapidDecay_plateau hL c ha hac ha1 hζ hζc hζ1 hχ hχc hr₀ hS
    (by linarith : r₀ + S < r₀ + S + 1) hone (fun x hx =>
      (hr₂ _ ⟨x, subset_tsupport _ hx, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
    hΘ.window_smooth hΘ.window_compact hΘ.window_positive hΘ.window_one m Θ hΘ.smooth hΘ.compact
    hΘS hΘ.law
  refine rapidDecay_of_eq (hD0.add hmain) fun k => ?_
  have h20 : ∑ i, freeChain (M i) (w i) k = freeChain (closedMotions m G) W₁ k := by
    rw [← he k, freeChain_sum _ _ fun i _ => hui i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [freeChain_unfold, h.closing i]
  rw [h20, freeChain_add _ hW₁ hW₂', freeChain_const_mul]
  ring

end HearingTetrahedra.Wave.RowEvaluation
