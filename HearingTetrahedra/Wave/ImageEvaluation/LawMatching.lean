import HearingTetrahedra.Wave.RowEvaluation.PlateauMatching

/-!
# Exact pairing of a longitudinal frequency with the total delay

The integral over the length `u` of the covectors and over the delays of the oscillation
`exp (i k (ℓ + (1 - u) (S - ℓ)))`, where `S` is the total delay, equals a constant multiple of
`exp (i k ℓ) / k` up to rapid decay, for every smooth amplitude of the delays.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

/-- The delays with total delay `ℓ + σ` and later delays `c`. -/
def totalDelays (ℓ : ℝ) (p : ℝ × (Fin m → ℝ)) : Fin (m + 1) → ℝ :=
  Fin.cons (ℓ + p.1 - ∑ i, p.2 i) p.2

private theorem sum_totalDelays (ℓ : ℝ) (p : ℝ × (Fin m → ℝ)) :
    ∑ j, totalDelays ℓ p j = ℓ + p.1 := by
  simp [totalDelays, Fin.sum_univ_succ]

private theorem contDiff_totalDelays (ℓ : ℝ) : ContDiff ℝ ∞ (totalDelays (m := m) ℓ) := by
  refine contDiff_pi.mpr fun j => Fin.cases ?_ (fun j => ?_) j
  · simp only [totalDelays, Fin.cons_zero]
    fun_prop
  · simp only [totalDelays, Fin.cons_succ]
    fun_prop

/-- Integration over all delays with the total delay as a variable. -/
theorem integral_totalDelays {h : (Fin (m + 1) → ℝ) → ℂ} (hh : Integrable h) (ℓ : ℝ) :
    ∫ s, h s = ∫ c : Fin m → ℝ, ∫ σ : ℝ, h (totalDelays ℓ (σ, c)) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have h2 (p : ℝ × (Fin m → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [MeasurableEquiv.piFinSuccAbove]
  have hi := (h1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hh
  rw [← h1.integral_comp (MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod,
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  beta_reduce
  simp only [h2]
  have h3 := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => h (Fin.cons x c)) (ℓ - ∑ i, c i)
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [totalDelays]
  congr 2
  ring

/-- Exact pairing of the longitudinal frequency with the total delay. -/
theorem rapidDecay_law_matching {h : (Fin (m + 1) → ℝ) → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) {b : ℝ → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b)
    {δ : ℝ} (hδ : 0 < δ) (hb1 : ∀ u, |u - 1| < δ → b u = 1) (ℓ : ℝ) :
    ∃ C : ℂ, RapidDecay fun k => (∫ q : ℝ × (Fin (m + 1) → ℝ),
      wave k (ℓ + (1 - q.1) * (∑ j, q.2 j - ℓ)) * (b q.1 * h q.2)) -
        ((2 * Real.pi / k : ℝ) : ℂ) * (C * wave k ℓ) := by
  let G : ℝ × (Fin m → ℝ) → ℂ := fun p => h (totalDelays ℓ p)
  have hG : ContDiff ℝ ∞ G := hh.comp (contDiff_totalDelays ℓ)
  have hGc : HasCompactSupport G := by
    have h1 : Continuous fun s : Fin (m + 1) → ℝ => (∑ j, s j - ℓ, fun i : Fin m => s i.succ) := by
      fun_prop
    refine HasCompactSupport.intro (hc.isCompact.image h1) fun p hp => ?_
    have h3 : h (totalDelays ℓ p) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h2 => hp ⟨_, h2, ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [sum_totalDelays]
        ring
      · funext i
        simp [totalDelays]
    exact h3
  let a : ℝ → ℂ := fun v => b (1 - v)
  have ha : Continuous a := hb.comp (by fun_prop)
  have hac : HasCompactSupport a := hbc.comp_homeomorph (Homeomorph.subLeft 1)
  have h1 := rapidDecay_plateau_matching (V := ℝ) (U := Fin m → ℝ) (μ := volume)
    (Φ := fun _ => 0) (G := G) (a := a) contDiff_const hG hGc ha hac le_rfl hδ (by simp)
    (fun v hv => hb1 _ (by
      rw [show (1 - v - 1 : ℝ) = -v by ring, abs_neg]
      exact hv))
  refine ⟨∫ c, G (0, c), ?_⟩
  intro N
  obtain ⟨D, hD⟩ := h1 N
  refine ⟨D, hD.mono fun k hk => ?_⟩
  refine le_trans (le_of_eq ?_) hk
  have hwc : Continuous fun q : ℝ × (Fin (m + 1) → ℝ) =>
      wave k ((1 - q.1) * (∑ j, q.2 j - ℓ)) * (b q.1 * h q.2) :=
    ((contDiff_wave k).continuous.comp (by fun_prop)).mul
      ((hb.comp continuous_fst).mul (hh.continuous.comp continuous_snd))
  have hws : HasCompactSupport fun q : ℝ × (Fin (m + 1) → ℝ) =>
      wave k ((1 - q.1) * (∑ j, q.2 j - ℓ)) * (b q.1 * h q.2) := by
    refine HasCompactSupport.intro (hbc.isCompact.prod hc.isCompact) fun q hq => ?_
    rw [mem_prod, not_and_or] at hq
    rcases hq with hq | hq <;> simp [image_eq_zero_of_notMem_tsupport hq]
  have h2 : ∫ q : ℝ × (Fin (m + 1) → ℝ), wave k (ℓ + (1 - q.1) * (∑ j, q.2 j - ℓ)) *
      (b q.1 * h q.2) = wave k ℓ * ∫ c : Fin m → ℝ, ∫ v, a v * planeSum (fun _ => 0) G k v c := by
    simp only [wave_add, mul_assoc]
    rw [integral_const_mul]
    congr 1
    have h3 := hwc.integrable_of_hasCompactSupport (μ := volume) hws
    rw [Measure.volume_eq_prod] at h3 ⊢
    rw [integral_prod _ h3]
    have h4 (u : ℝ) : ∫ s : Fin (m + 1) → ℝ, wave k ((1 - u) * (∑ j, s j - ℓ)) * (b u * h s) =
        ∫ c : Fin m → ℝ, b u * planeSum (fun _ => 0) G k (1 - u) c := by
      have h5 : Integrable fun s : Fin (m + 1) → ℝ =>
          wave k ((1 - u) * (∑ j, s j - ℓ)) * (b u * h s) :=
        (((contDiff_wave k).continuous.comp (by fun_prop)).mul (continuous_const.mul
          hh.continuous)).integrable_of_hasCompactSupport (hc.mul_left.mul_left)
      rw [integral_totalDelays h5 ℓ]
      refine integral_congr_ae (ae_of_all _ fun c => ?_)
      beta_reduce
      rw [planeSum, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [sum_totalDelays, G, add_sub_cancel_left, add_zero, RCLike.inner_apply,
        conj_trivial]
      ring_nf
    simp only [h4]
    rw [← integral_sub_left_eq_self (fun u => ∫ c : Fin m → ℝ,
      b u * planeSum (fun _ => 0) G k (1 - u) c) volume 1]
    simp only [sub_sub_cancel]
    refine integral_integral_swap (f := fun (v : ℝ) (c : Fin m → ℝ) =>
      a v * planeSum (fun _ => 0) G k v c) ?_
    refine Continuous.integrable_of_hasCompactSupport ((ha.comp continuous_fst).mul
      (continuous_planeSum continuous_const hG.continuous hGc k)) ?_
    refine HasCompactSupport.intro (hac.isCompact.prod (hGc.isCompact.image continuous_snd))
      fun p hp => ?_
    rw [mem_prod, not_and_or] at hp
    simp only [Function.uncurry]
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · have h6 : planeSum (fun _ => 0) G k p.1 p.2 = 0 := by
        rw [planeSum]
        refine integral_eq_zero_of_ae (ae_of_all _ fun σ => ?_)
        have h7 : G (σ, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, rfl⟩
        simp [h7]
      rw [h6, mul_zero]
  have h8 : wave k 0 = 1 := by simp [wave]
  beta_reduce
  rw [h2]
  simp only [h8, one_mul, finrank_self, pow_one]
  rw [← one_mul ‖(∫ c : Fin m → ℝ, _) - _‖, ← RowEvaluation.norm_wave k ℓ, ← norm_mul]
  congr 1
  ring

end HearingTetrahedra.Wave.ImageEvaluation
