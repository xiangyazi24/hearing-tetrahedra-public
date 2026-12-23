import HearingTetrahedra.Wave.PeriodicTrace.Carriers

/-!
# Fine samplings of a time window

A window in the total time is lifted to a smooth density on arbitrarily many positive delays
with arbitrarily small gaps, whose total delay has the original law. The lift is the window
times the unit-mass simplex density in the free delays.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.ForbiddenArc

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- The delays after the first one. -/
private def freeGaps (s : Fin (m + 1) → ℝ) : Fin m → ℝ := fun i => s i.succ

private theorem gaps_free (s : Fin (m + 1) → ℝ) : simplexGaps (∑ j, s j) (freeGaps s) = s := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [simplexGaps, Fin.cons_zero, freeGaps]
    rw [Fin.sum_univ_succ]
    ring
  · rfl

/-- The lifted density. -/
private def liftDensity (ρ : ℝ → ℝ) (b : (Fin m → ℝ) → ℝ) (s : Fin (m + 1) → ℝ) : ℝ :=
  ρ (∑ j, s j) * simplexDensity b (∑ j, s j) (freeGaps s)

/-- Splitting the delays into the free ones and the total preserves volume. -/
private theorem measurePreserving_split :
    MeasurePreserving (fun s : Fin (m + 1) → ℝ => (freeGaps s, ∑ j, s j))
      volume ((volume : Measure (Fin m → ℝ)).prod volume) := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h2 : MeasurePreserving (Prod.swap : ℝ × (Fin m → ℝ) → (Fin m → ℝ) × ℝ)
      ((volume : Measure ℝ).prod volume) ((volume : Measure (Fin m → ℝ)).prod volume) :=
    Measure.measurePreserving_swap
  have h3 := (measurePreserving_simplexGapShear m).comp (h2.comp h1)
  have hm : Measurable (fun s : Fin (m + 1) → ℝ => (freeGaps s, ∑ j, s j)) :=
    (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ).prodMk (by fun_prop)
  refine h3.congr hm (.of_forall fun s => ?_)
  refine Prod.ext rfl ?_
  exact (Fin.sum_univ_succ s).symm

private theorem liftDensity_smooth {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hpos : tsupport ρ ⊆ Ioi 0) {b : (Fin m → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (liftDensity ρ b) := by
  have hsum : ContDiff ℝ ∞ (fun s : Fin (m + 1) → ℝ => ∑ j, s j) := by fun_prop
  have hfree : ContDiff ℝ ∞ (freeGaps (m := m)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases h : ∑ j, s j ∈ tsupport ρ
  · have h0 : ∑ j, s j ≠ 0 := (hpos h).ne'
    have hinv : ContDiffAt ℝ ∞ (fun s : Fin (m + 1) → ℝ => (∑ j, s j)⁻¹) s :=
      hsum.contDiffAt.inv h0
    have hp : ContDiffAt ℝ ∞ (fun s : Fin (m + 1) → ℝ => ((∑ j, s j) ^ m)⁻¹) s :=
      (hsum.contDiffAt.pow m).inv (pow_ne_zero _ h0)
    exact (hρ.contDiffAt.comp s hsum.contDiffAt).mul
      (hp.mul (hb.contDiffAt.comp s (hinv.smul hfree.contDiffAt)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hsum.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport ρ).isOpen_compl.mem_nhds h)] with t ht
    rw [liftDensity, image_eq_zero_of_notMem_tsupport ht, zero_mul]

private theorem liftDensity_support {ρ : ℝ → ℝ} (hpos : tsupport ρ ⊆ Ioi 0)
    {b : (Fin m → ℝ) → ℝ} {s : Fin (m + 1) → ℝ} (hs : s ∈ tsupport (liftDensity ρ b)) :
    ∑ j, s j ∈ tsupport ρ ∧ (∑ j, s j)⁻¹ • freeGaps s ∈ tsupport b := by
  have hsum : Continuous (fun s : Fin (m + 1) → ℝ => ∑ j, s j) := by fun_prop
  have hfree : Continuous (freeGaps (m := m)) := continuous_pi fun i => continuous_apply i.succ
  let D : Set (Fin (m + 1) → ℝ) := {s | ∑ j, s j ∈ tsupport ρ}
  have hD : IsClosed D := (isClosed_tsupport ρ).preimage hsum
  have hc : ContinuousOn (fun s : Fin (m + 1) → ℝ => (∑ j, s j)⁻¹ • freeGaps s) D :=
    (hsum.continuousOn.inv₀ fun s hs => (hpos hs).ne').smul hfree.continuousOn
  have hC := hc.preimage_isClosed_of_isClosed hD (isClosed_tsupport b)
  have hsub : tsupport (liftDensity ρ b) ⊆
      D ∩ (fun s : Fin (m + 1) → ℝ => (∑ j, s j)⁻¹ • freeGaps s) ⁻¹' tsupport b := by
    apply closure_minimal _ hC
    intro s hs
    constructor
    · exact subset_tsupport ρ fun h => hs (by simp [liftDensity, h])
    · exact subset_tsupport b fun h => hs (by simp [liftDensity, simplexDensity, h])
  exact hsub hs

/-- Every window at a positive time has samplings with arbitrarily small gaps. -/
theorem exists_sampling {ρ : ℝ → ℝ} {L ε η : ℝ} (hρ : WindowCutoff ρ L ε) (hε : ε ≤ L)
    (hη : 0 < η) :
    ∃ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), Sampling θ ρ η := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * L / η)
  have hmesh : 4 * L < η * (m + 1) := by
    rw [div_lt_iff₀ hη] at hm
    nlinarith
  obtain ⟨b, hb, hbc, _, hbs, hb1⟩ := exists_simplex_bump m
  have hpos : tsupport ρ ⊆ Ioi 0 := fun t ht => by
    have := (hρ.support ht).1
    exact mem_Ioi.mpr (by linarith)
  have hsm : ContDiff ℝ ∞ (liftDensity ρ b) :=
    liftDensity_smooth (contDiff_infty.mpr hρ.smooth) hpos hb
  have hgap : ∀ s ∈ tsupport (liftDensity ρ b), ∀ j, 0 < s j ∧ s j < η := by
    intro s hs j
    obtain ⟨h1, h2⟩ := liftDensity_support hpos hs
    have hT : 0 < ∑ j, s j := hpos h1
    have hT2 : ∑ j, s j < 2 * L := by linarith [(hρ.support h1).2]
    have h3 := mem_iInter.mp (hbs h2) j
    have h4 : simplexGaps 1 ((∑ j, s j)⁻¹ • freeGaps s) j = (∑ j, s j)⁻¹ * s j := by
      have h := simplexGaps_smul (∑ j, s j)⁻¹ (∑ j, s j) (freeGaps s) j
      rwa [inv_mul_cancel₀ hT.ne', gaps_free] at h
    change simplexGaps 1 ((∑ j, s j)⁻¹ • freeGaps s) j ∈
      Ioo (equalProportion m / 2) (2 * equalProportion m) at h3
    rw [h4, equalProportion] at h3
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h5 : 0 < (∑ j, s j)⁻¹ * s j := lt_trans (by positivity) h3.1
    have h6 : s j = (∑ j, s j) * ((∑ j, s j)⁻¹ * s j) := by
      rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    refine ⟨by rw [h6]; exact mul_pos hT h5, ?_⟩
    rw [h6]
    calc
      _ < (∑ j, s j) * (2 * ((m : ℝ) + 1)⁻¹) := mul_lt_mul_of_pos_left h3.2 hT
      _ < 2 * L * (2 * ((m : ℝ) + 1)⁻¹) := mul_lt_mul_of_pos_right hT2 (by positivity)
      _ < η := by
        rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hm1]
        linarith
  have hcomp : HasCompactSupport (liftDensity ρ b) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := fun _ : Fin (m + 1) => (0 : ℝ)) (b := fun _ => η)) fun s hs => ?_
    have h := hgap s (subset_tsupport _ hs)
    exact ⟨fun j => (h j).1.le, fun j => (h j).2.le⟩
  refine ⟨m, liftDensity ρ b, hsm, hcomp, hgap, fun s hs => (liftDensity_support hpos hs).1, ?_⟩
  intro F hF
  let G : (Fin m → ℝ) × ℝ → ℂ := fun p => ((ρ p.2 * simplexDensity b p.2 p.1 : ℝ) : ℂ) * F p.2
  have hGm : Measurable G := by
    have h1 : Measurable ρ := (hρ.smooth 0).continuous.measurable
    have h2 : Measurable b := hb.continuous.measurable
    have h3 : Measurable (fun p : (Fin m → ℝ) × ℝ => simplexDensity b p.2 p.1) := by
      unfold simplexDensity
      exact ((measurable_snd.pow_const m).inv).mul
        (h2.comp (measurable_snd.inv.smul measurable_fst))
    exact (Complex.measurable_ofReal.comp ((h1.comp measurable_snd).mul h3)).mul
      (hF.measurable.comp measurable_snd)
  have hsplit := measurePreserving_split (m := m)
  have hint : Integrable (fun s : Fin (m + 1) → ℝ => (liftDensity ρ b s : ℂ) * F (∑ j, s j)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Complex.continuous_ofReal.comp hsm.continuous).mul (hF.comp (by fun_prop))
    · exact (hcomp.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  have hGi : Integrable G ((volume : Measure (Fin m → ℝ)).prod volume) :=
    (hsplit.integrable_comp hGm.aestronglyMeasurable).mp hint
  calc
    _ = ∫ s : Fin (m + 1) → ℝ, G (freeGaps s, ∑ j, s j) := rfl
    _ = ∫ p, G p ∂((volume : Measure (Fin m → ℝ)).prod volume) := by
      rw [← hsplit.map_eq, integral_map hsplit.measurable.aemeasurable
        hGm.aestronglyMeasurable]
    _ = ∫ t, ∫ x, G (x, t) := integral_prod_symm _ hGi
    _ = _ := by
      congr 1
      funext t
      by_cases ht : t ∈ tsupport ρ
      · have h1 := integral_simplexDensity b (hpos ht)
        have h2 : (fun x => G (x, t)) =
            fun x => ((ρ t : ℂ) * F t) * ((simplexDensity b t x : ℝ) : ℂ) := by
          funext x
          simp only [G]
          push_cast
          ring
        rw [h2, integral_const_mul, integral_complex_ofReal, h1, hb1]
        simp
      · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [G, h0]

end HearingTetrahedra.Wave.PeriodicTrace
