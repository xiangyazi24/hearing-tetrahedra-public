import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkLimit
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndMatch

/-!
# The reading of the value at a tied end

The closed directions of a tied perpendicular are those of two mirrors with the horizontal
constant equal to the skew of the row. The row has unit weight, so the running part of the value
is read as the whole circle of the row.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The circle of a row with unit weight, with the sine of the angle as parameter. -/
theorem rowCircle_single_sine {r : Row} (ho : r.owner.amplitude = 1) {χ : ℝ → ℝ}
    {δ : ℝ} (hδ : δ ≤ 1)
    (hχ : CircleCutoff χ δ) (L k : ℝ) :
    rowCircle χ L r k = Complex.I * L / (4 * Real.pi * (r.key.Q * r.key.skew)) *
      ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (((χ (Real.arcsin u) : ℝ) : ℂ) *
          ((waveVaryingFn r.key (circleTangent u ^ 2) - r.fixed.value : ℝ) : ℂ)) := by
  have hp := Real.pi_gt_three
  let E : ℝ → ℝ := fun u => waveVaryingFn r.key (circleTangent u ^ 2) - r.fixed.value
  let m : ℝ := 1 / (r.key.Q * r.key.skew)
  let g : ℝ → ℂ := fun u => wave k (L * Real.sqrt (1 - u ^ 2)) *
    (((χ (Real.arcsin u) : ℝ) : ℂ) * ((m * E u : ℝ) : ℂ))
  let s : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hzero : ∀ φ, φ ∉ s → χ φ = 0 := by
    intro φ hφ
    by_contra h
    have h1 := hχ.support (subset_tsupport χ h)
    exact hφ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have himage : ∀ u, u ∉ Real.sin '' s → g u = 0 := by
    intro u hu
    have h1 : χ (Real.arcsin u) = 0 := by
      by_contra h
      have h2 : Real.arcsin u ∈ s := by
        by_contra h3
        exact h (hzero _ h3)
      exact hu ⟨_, h2, Real.sin_arcsin (Real.neg_pi_div_two_lt_arcsin.mp h2.1).le
        (Real.arcsin_lt_pi_div_two.mp h2.2).le⟩
    simp [g, h1]
  have h := integral_image_eq_integral_abs_deriv_smul (s := s) measurableSet_Ioo
    (fun φ _ => (Real.hasDerivAt_sin φ).hasDerivWithinAt)
    (Real.injOn_sin.mono Ioo_subset_Icc_self) g
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero himage] at h
  have h1 : ∫ φ : ℝ, Complex.exp (Complex.I * ((k * L * Real.cos φ : ℝ) : ℂ)) *
      ((Real.cos φ * χ φ * r.term waveVaryingFn waveOneFn (Real.tan φ ^ 2) : ℝ) : ℂ) =
      ∫ u, g u := by
    rw [h, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) fun φ hφ => by
      simp [hzero φ hφ]]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have h2 : Real.sqrt (1 - Real.sin φ ^ 2) = Real.cos φ :=
      (Real.cos_eq_sqrt_one_sub_sin_sq hφ.1.le hφ.2.le).symm
    have h3 : circleTangent (Real.sin φ) = Real.tan φ := by
      rw [circleTangent, h2, Real.tan_eq_sin_div_cos]
    have h4 : r.term waveVaryingFn waveOneFn (Real.tan φ ^ 2) = m * E (Real.sin φ) := by
      simp only [Row.term, Row.coeff, ho, waveOneFn, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        mul_one, m, E, h3]
    simp only [g, h2, h4, Real.arcsin_sin hφ.1.le hφ.2.le,
      abs_of_pos (Real.cos_pos_of_mem_Ioo hφ), wave, Complex.real_smul]
    push_cast
    ring_nf
  have h4 : ∫ u, g u = (m : ℂ) * ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
      (((χ (Real.arcsin u) : ℝ) : ℂ) * ((E u : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [g]
    push_cast
    ring
  have hQ : (r.key.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.key.Qpos.ne'
  have hσ : (r.key.skew : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.key.skewPos.ne'
  rw [rowCircle, h1, h4]
  simp only [m, E]
  push_cast
  field_simp

/-- **The integral over the closed directions of a tied end** is the whole circle of the row, up
to rapid decay. -/
theorem exists_single_running_read {r : Row} (ho : r.owner.amplitude = 1)
    (hc : r.key.den r.key.c₀ ≠ 0)
    {L : ℝ} (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β →
      tsupport β ⊆ Metric.ball 0 δ → β =ᶠ[𝓝 0] 1 →
        RapidDecay fun k => Complex.I * L / (4 * Real.pi * (r.key.Q * r.key.skew)) *
          (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
            (β u * ((mirrorRunning r.key r.fixed.value u : ℝ) : ℂ))) - rowCircle χ L r k := by
  obtain ⟨ε, hε, hF⟩ :=
    exists_contDiffOn_ball (contDiffAt_mirrorRunning r.key r.fixed.value hc)
  refine ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, fun χ hχ β hβ hβs hβ1 => ?_⟩
  obtain ⟨hα, hαs, hα1⟩ := circleCutoff_arcsin (min_le_left _ _) hχ
  let α : ℝ → ℂ := fun u => ((χ (Real.arcsin u) : ℝ) : ℂ)
  let O : Set ℝ := Metric.ball 0 (min 1 ε)
  let D : ℝ → ℂ := fun u => ((mirrorRunning r.key r.fixed.value u : ℝ) : ℂ)
  let E : ℝ → ℂ := fun u =>
    ((waveVaryingFn r.key (circleTangent u ^ 2) - r.fixed.value : ℝ) : ℂ)
  have hnegO : ∀ u ∈ O, -u ∈ O := fun u hu => by simpa [O] using hu
  have hD : ContDiffOn ℝ ∞ D O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hF.mono (Metric.ball_subset_ball (min_le_right _ _))).of_le (by simp))
  have hDn : ContDiffOn ℝ ∞ (fun u => D (-u)) O := hD.comp contDiff_neg.contDiffOn hnegO
  have hDE : ∀ u, D u + D (-u) = 2 * E u := fun u => by
    simp only [D, E]
    exact_mod_cast mirrorRunning_even r.key r.fixed.value u
  have hE : ContDiffOn ℝ ∞ E O := by
    refine ((hD.add hDn).div_const 2).congr fun u _ => ?_
    change E u = (D u + D (-u)) / 2
    linear_combination (-1 / 2 : ℂ) * hDE u
  have hcomp : ∀ f : ℝ → ℂ, tsupport f ⊆ O → HasCompactSupport f := fun f hf =>
    (isCompact_closedBall (0 : ℝ) (min 1 ε)).of_isClosed_subset (isClosed_tsupport _)
      (hf.trans Metric.ball_subset_closedBall)
  have hsm : ∀ f g : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ O → ContDiffOn ℝ ∞ g O →
      ContDiff ℝ ∞ (fun u => f u * g u) := fun f g h1 h2 h3 =>
    contDiff_mul_of_support Metric.isOpen_ball h1 h2 h3
  have hwave (k : ℝ) : Continuous fun u : ℝ => wave k (L * Real.sqrt (1 - u ^ 2)) :=
    (contDiff_wave k).continuous.comp (by fun_prop)
  have hint : ∀ f g : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ O → ContDiffOn ℝ ∞ g O → ∀ k : ℝ,
      Integrable fun u => wave k (L * Real.sqrt (1 - u ^ 2)) * (f u * g u) :=
    fun f g h1 h2 h3 k => ((hwave k).mul
      (hsm f g h1 h2 h3).continuous).integrable_of_hasCompactSupport
        ((hcomp f h2).mul_right.mul_left)
  -- the reflected cutoff
  let βn : ℝ → ℂ := fun u => β (-u)
  have hβn : ContDiff ℝ ∞ βn := hβ.comp contDiff_neg
  have hβns : tsupport βn ⊆ O := by
    have h1 : tsupport βn ⊆ Neg.neg ⁻¹' tsupport β :=
      closure_minimal (fun u hu => subset_tsupport β hu)
        ((isClosed_tsupport β).preimage continuous_neg)
    intro u hu
    simpa using hnegO _ (hβs (h1 hu))
  let g : ℝ → ℂ := fun u => (β u + βn u) / 2 * E u - α u * E u +
    (β u - βn u) / 2 * ((D u - D (-u)) / 2)
  let S : Set ℝ := tsupport β ∪ tsupport βn ∪ tsupport α
  have hSc : IsClosed S := ((isClosed_tsupport _).union (isClosed_tsupport _)).union
    (isClosed_tsupport _)
  have hSO : S ⊆ O := union_subset (union_subset hβs hβns) hαs
  have hgS : tsupport g ⊆ S := by
    refine closure_minimal (fun u hu => ?_) hSc
    by_contra h
    simp only [S, mem_union, not_or] at h
    exact hu (by simp only [g, image_eq_zero_of_notMem_tsupport h.1.1,
      image_eq_zero_of_notMem_tsupport h.1.2, image_eq_zero_of_notMem_tsupport h.2,
      add_zero, sub_zero, zero_div, zero_mul])
  have hg : ContDiff ℝ ∞ g := by
    refine ((ContDiff.sub ?_ ?_).add ?_)
    · have h1 := hsm (fun u => (β u + βn u)) (fun u => E u / 2) (hβ.add hβn) ?_ (hE.div_const 2)
      · exact (congrArg (ContDiff ℝ ∞) (funext fun u => by ring)).mp h1
      · refine (closure_minimal (fun u hu => ?_)
          ((isClosed_tsupport β).union (isClosed_tsupport βn))).trans (union_subset hβs hβns)
        by_contra h
        rw [mem_union, not_or] at h
        exact hu (by simp only [image_eq_zero_of_notMem_tsupport h.1,
          image_eq_zero_of_notMem_tsupport h.2, add_zero])
    · exact hsm α E hα hαs hE
    · have h1 := hsm (fun u => (β u - βn u)) (fun u => (D u - D (-u)) / 4) (hβ.sub hβn) ?_
        ((hD.sub hDn).div_const 4)
      · exact (congrArg (ContDiff ℝ ∞) (funext fun u => by ring)).mp h1
      · refine (closure_minimal (fun u hu => ?_)
          ((isClosed_tsupport β).union (isClosed_tsupport βn))).trans (union_subset hβs hβns)
        by_contra h
        rw [mem_union, not_or] at h
        exact hu (by simp only [image_eq_zero_of_notMem_tsupport h.1,
          image_eq_zero_of_notMem_tsupport h.2, sub_zero])
  have hg0 : ∀ u ∈ tsupport g, u ≠ 0 := by
    rintro _ hu rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hu
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), βn u = 1 := by
      have h2 : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact h2.eventually hβ1
    filter_upwards [hβ1, hα1, h1] with u h3 h4 h5
    simp only [g, α]
    rw [h3, h4, h5]
    simp only [Pi.one_apply, Pi.zero_apply]
    ring
  have hu1 : ∀ u ∈ O, |u| < 1 := fun u hu => by
    have : |u| < min 1 ε := by simpa [O] using hu
    exact this.trans_le (min_le_left _ _)
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ => L * Real.sqrt (1 - u ^ 2)) O := by
    refine contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
    have := (sq_lt_one_iff_abs_lt_one u).mpr (hu1 u hu)
    linarith
  have h := rapidDecay_nonstationary (volume : Measure ℝ) Metric.isOpen_ball hφ hg
    (hcomp g (hgS.trans hSO)) (hgS.trans hSO) 1 (fun u hu => by
      have h1 := hu1 u (hSO (hgS hu))
      have h3 : 0 < 1 - u ^ 2 := by
        have := (sq_lt_one_iff_abs_lt_one u).mpr h1
        linarith
      have h4 := (Real.sqrt_pos.mpr h3).ne'
      have h5 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
        simpa using ((hasDerivAt_id u).pow 2).const_sub 1
      have h2 := ((h5.sqrt h3.ne').const_mul L).hasFDerivAt.fderiv
      rw [h2]
      simpa using ⟨hL.ne', hg0 u hu, h4⟩)
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    (rapidDecay_const_mul (Complex.I * L / (4 * Real.pi * (r.key.Q * r.key.skew))) h)
  -- reflect the integral
  have hrefl : (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u)) =
      ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (βn u * D (-u)) := by
    rw [← integral_neg_eq_self (fun u : ℝ => wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u))
      volume]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [βn, neg_sq]
  have hI1 := hint β D hβ hβs hD k
  have hI2 := hint βn (fun u => D (-u)) hβn hβns hDn k
  have hI3 := hint α E hα hαs hE k
  have hsum : (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * g u) =
      (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u)) -
        ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (α u * E u) := by
    have h2 : (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u)) =
        ∫ u : ℝ, (wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u) +
          wave k (L * Real.sqrt (1 - u ^ 2)) * (βn u * D (-u))) / 2 := by
      rw [integral_div, integral_add hI1 hI2, ← hrefl]
      ring
    have hI12 : Integrable fun u => (wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u) +
        wave k (L * Real.sqrt (1 - u ^ 2)) * (βn u * D (-u))) / 2 := (hI1.add hI2).div_const 2
    rw [h2, ← integral_sub hI12 hI3]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h3 : E u = (D u + D (-u)) / 2 := by linear_combination (-1 / 2 : ℂ) * hDE u
    simp only [g]
    rw [h3]
    ring
  rw [hsum, rowCircle_single_sine ho (min_le_left _ _) hχ]
  change _ = _ * (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u)) -
    _ * (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (α u * E u))
  ring

/-- **The reading of the value at a tied end.** For the numerator and the density on the hyperplane
that belong to a cutoff with support near the central direction, the delay reads the value as
`-M / (8 π)` times the glide profile plus the whole circle of the row, where `M` is the integral of
the transverse profile. -/
theorem exists_tied_value_reading {r : Row} (hw : r.owner.amplitude = 1) (hQ : r.key.Q = 1)
    (hpole : r.fixed.isPole) {φ c L : ℝ} (hL : 0 < L) (hφ : |φ| < Real.pi / 2)
    (hden : r.key.den (Real.tan φ) = 0) (hsin : Real.sin (Real.pi * r.key.nu) ≠ 0)
    (hc : MirrorConstants 0 r.key.skew c 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ (bc : Dir → ℝ) (n : Dir → ℂ),
      ContDiff ℝ ∞ n → ContDiff ℝ ∞ (poleHalf (-1) bc) →
      tsupport bc ⊆ Metric.ball ![0, 0, 0] r.key.skew → bc =ᶠ[𝓝 ![0, 0, 0]] 1 →
      (∀ u, poleCoord (-1) u ≠ 0 → n u =
        twoDensity r.key.nu φ φ bc u * (poleCoord (-1) u : ℂ)) →
      ∀ (M : ℝ) (ρ : ℝ → ℝ) (ε : ℝ), WindowCutoff ρ L ε →
        RapidDecay fun k => delayReading (fun T => ((T * ρ T : ℝ) : ℂ))
          (endSum L 0 r.key.skew c 1 n (poleHalf (-1) bc) M) k -
            (((-(M / (8 * Real.pi)) : ℝ) : ℂ) * glideProfile L k + rowCircle χ L r k) := by
  have hc₀0 : r.key.c₀ = 0 := by simp [Key.c₀, hQ]
  have hc₁ : r.key.c₁ = r.key.skew := by simp [Key.c₁, hQ]
  have hc₀ : r.key.den r.key.c₀ ≠ 0 := by
    intro h1
    rw [hc₀0, Key.den, Real.arctan_zero, mul_zero, Real.cos_zero, sub_eq_zero,
      mul_comm] at h1
    have h2 := Real.sin_sq_add_cos_sq (r.key.nu * Real.pi)
    rw [← h1] at h2
    rw [mul_comm] at hsin
    exact hsin (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h2))
  have h0 : (0 : ℝ) * c / r.key.skew = 1 * r.key.c₀ := by rw [hc₀0]; ring
  have h1 : (1 - c ^ 2) / r.key.skew = r.key.c₁ := by
    have h2 : 1 - c ^ 2 = r.key.skew ^ 2 := by
      have h3 := hc.split
      linear_combination h3
    rw [hc₁, h2, sq, mul_div_assoc, div_self r.key.skewPos.ne', mul_one]
  have hb : r.key.skew = r.key.Q * r.key.skew := by rw [hQ, one_mul]
  obtain ⟨δ, hδ, hδ1, read⟩ := exists_single_running_read hw hc₀ hL
  refine ⟨δ, hδ, fun χ hχ bc n hn hq hbs hb1 hnum M ρ ε hρ => ?_⟩
  have hbs' : tsupport bc ⊆ Metric.ball ![0, 0, 0] (r.key.skew / 1) := by rwa [div_one]
  have hnum' : ∀ u, poleCoord (-1) u ≠ 0 → n u =
      twoDensity r.key.nu (φ + Real.arctan (1 * r.key.c₀)) (φ - Real.arctan (1 * r.key.c₀)) bc u *
        (poleCoord (-1) u : ℂ) := by
    simpa only [hc₀0, mul_zero, Real.arctan_zero, add_zero, sub_zero] using hnum
  obtain ⟨A1, A2⟩ := hc.endFirst_facts hn le_rfl ((tsupport_numer hn.continuous hnum).trans hbs')
  obtain ⟨B1, B2⟩ := hc.endPlane_facts hq le_rfl hbs' ((M / (2 * Real.pi) : ℝ) : ℂ)
  have hA0 := hc.endFirst_near hpole hφ hden (Or.inl rfl) hsin hc₀ hb h0 h1 hn hb1 hnum'
  refine end_value_of_read (C := fun k => rowCircle χ L r k) hL A1 B1 A2 B2
    (hc.endPlane_near hb1 M) (fun γ hγ hγc hγ1 => ?_) hρ
  refine circle_part_of_read (F := mirrorRunning r.key r.fixed.value)
    (m := r.key.Q * r.key.skew) hL (Or.inl rfl) (contDiffAt_mirrorRunning r.key r.fixed.value hc₀)
    (mul_pos r.key.Qpos r.key.skewPos).ne' hδ hδ1 (fun β hβ hβs hβ1 => ?_) hγ hγc hγ1 A1 A2 hA0
  simpa only [Complex.ofReal_mul] using read χ hχ β hβ hβs hβ1

end HearingTetrahedra.Wave.RowEvaluation
