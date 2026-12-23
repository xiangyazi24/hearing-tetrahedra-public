import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorRegular
import HearingTetrahedra.Wave.RowEvaluation.CircleRead

/-!
# The integral over the closed directions of one directed two-mirror orbit

On the closed directions one directed orbit sees one of the two running wedge terms. The
integral with any small cutoff is half of the circle integral of the row, up to rapid decay. The
reverse orbit gives the other half.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The running wedge term of one directed orbit minus the frozen value, on the closed
directions, in the sine coordinate. -/
def mirrorRunning (K : Key) (H u : ℝ) : ℝ := K.wedge (K.c₀ - K.c₁ * circleTangent u) - H

/-- The even part of the running term is the even wedge function of the row. -/
theorem mirrorRunning_even (K : Key) (H u : ℝ) :
    mirrorRunning K H u + mirrorRunning K H (-u) =
      2 * (waveVaryingFn K (circleTangent u ^ 2) - H) := by
  have h : circleTangent (-u) = -circleTangent u := by
    rw [circleTangent, circleTangent, neg_sq, neg_div]
  rw [mirrorRunning, mirrorRunning, h, waveVarying_twoMirror_sq, mul_neg, sub_neg_eq_add]
  ring

/-- The running term is analytic at the centre if the centre is not optical. -/
theorem contDiffAt_mirrorRunning (K : Key) (H : ℝ) (hc : K.den K.c₀ ≠ 0) :
    ContDiffAt ℝ ω (mirrorRunning K H) 0 := by
  have h1 : ContDiffAt ℝ ω (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 0 :=
    ContDiffAt.sqrt (by fun_prop) (by norm_num)
  have h2 : ContDiffAt ℝ ω circleTangent 0 := contDiffAt_id.div h1 (by norm_num)
  have h3 : ContDiffAt ℝ ω (fun u => K.c₀ - K.c₁ * circleTangent u) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul h2)
  have h4 : ContDiffAt ℝ ω (fun u => K.den (K.c₀ - K.c₁ * circleTangent u)) 0 := by
    unfold Key.den
    have h5 : ContDiffAt ℝ ω (fun u => Real.arctan (K.c₀ - K.c₁ * circleTangent u)) 0 :=
      Real.contDiff_arctan.contDiffAt.comp 0 h3
    exact ((contDiffAt_const.mul h5).cos).sub contDiffAt_const
  have h6 : K.den (K.c₀ - K.c₁ * circleTangent 0) ≠ 0 := by
    simpa [circleTangent] using hc
  exact (contDiffAt_const.div h4 h6).sub contDiffAt_const

/-- The row circle of a two-mirror row as an integral over the sine. -/
theorem rowCircle_twoMirror_sine {r : Row} (ho : r.owner = .c3) {χ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    (hχ : CircleCutoff χ δ) (L k : ℝ) :
    rowCircle χ L r k = Complex.I * L / (2 * Real.pi * (r.key.Q * r.key.skew)) *
      ∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
        (((χ (Real.arcsin u) : ℝ) : ℂ) *
          ((waveVaryingFn r.key (circleTangent u ^ 2) - r.fixed.value : ℝ) : ℂ)) := by
  have hp := Real.pi_gt_three
  let E : ℝ → ℝ := fun u => waveVaryingFn r.key (circleTangent u ^ 2) - r.fixed.value
  let m : ℝ := 2 / (r.key.Q * r.key.skew)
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
      rw [twoMirrorDensity_term ho hφ, twoMirrorAngularDensity_eq r.key r.fixed.value hφ]
      simp only [m, E, h3]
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
  ring

/-- **The integral over the closed directions of one directed orbit** is half of the row circle,
up to rapid decay, if the centre of the running term is not optical. -/
theorem exists_mirrorRunning_read {r : Row} (ho : r.owner = .c3) (hc : r.key.den r.key.c₀ ≠ 0)
    {L : ℝ} (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β →
      tsupport β ⊆ Metric.ball 0 δ → β =ᶠ[𝓝 0] 1 →
        RapidDecay fun k => Complex.I * L / (4 * Real.pi * (r.key.Q * r.key.skew)) *
          (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) *
            (β u * ((mirrorRunning r.key r.fixed.value u : ℝ) : ℂ))) - rowCircle χ L r k / 2 := by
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
  let g : ℝ → ℂ := fun u => (β u + βn u) / 2 * E u - α u * E u + (β u - βn u) / 2 * ((D u - D (-u)) / 2)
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
  rw [hsum, rowCircle_twoMirror_sine ho (min_le_left _ _) hχ]
  change _ = _ * (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (β u * D u)) -
    _ * (∫ u : ℝ, wave k (L * Real.sqrt (1 - u ^ 2)) * (α u * E u)) / 2
  ring

end HearingTetrahedra.Wave.RowEvaluation
