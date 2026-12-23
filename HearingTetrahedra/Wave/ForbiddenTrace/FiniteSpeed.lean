import HearingTetrahedra.Wave.LocalModel.Comparison
import HearingTetrahedra.Wave.LocalModel.EigenRepresentation
import HearingTetrahedra.Wave.ForbiddenTrace.ConicMark
import HearingTetrahedra.Wave.ForbiddenTrace.SpareSheet
import Mathlib.MeasureTheory.Function.Holder

/-!
# Finite speed for a half wave between two separated marks

The cosine pairing of an eigenbasis vanishes for functions whose supports are farther
apart than the time: restrict the domain to a neighborhood of the first support and use
`sameWaves_of_represents`. A time-smoothed half wave between two separated position
marks is therefore minus the half wave of the opposite sheet, whose symbol decays
rapidly for a positive frequency shift.
-/

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace ContDiff ComplexConjugate SchwartzMap ENNReal
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace

open PeriodicTrace LocalModel
open ForbiddenArc
open PhysicalWaveModes

variable {U : Opens Point}

/-- Finite speed for the Dirichlet cosine of one eigenbasis: the pairing vanishes up to
time `τ` if the second function vanishes within a distance `ρ > τ` of a compact set
containing the support of the first one. -/
theorem cosinePairing_eq_zero_of_far (hU : Bornology.IsBounded (U : Set Point))
    (B : DirichletEigenbasis U) {C : Set Point} (hC : IsCompact C) {τ ρ : ℝ} (hτ : 0 ≤ τ)
    (hτρ : τ < ρ) {u v : Point → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huC : Function.support u ⊆ C) (hv0 : ∀ y ∈ Metric.thickening ρ C, v y = 0)
    (hvR : ∃ R, Function.support v ⊆ Metric.closedBall 0 R) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    (eigenGap B).cosinePairing s u v = 0 := by
  have hρ : 0 < ρ := lt_of_le_of_lt hτ hτρ
  have hCO : C ⊆ Metric.thickening ρ C := Metric.self_subset_thickening hρ C
  by_cases hne : ((U : Set Point) ∩ Metric.thickening ρ C).Nonempty
  · let U' : Opens Point :=
      ⟨(U : Set Point) ∩ Metric.thickening ρ C, U.isOpen.inter Metric.isOpen_thickening⟩
    have hU' : Bornology.IsBounded (U' : Set Point) := hU.subset inter_subset_left
    obtain ⟨B'⟩ := exists_dirichletEigenbasis (U := U') hU' hne
    have hsame : SameWaves (eigenGap B) (eigenGap B') C τ :=
      sameWaves_of_represents (represents_eigenGap B hU) (represents_eigenGap B' hU')
        (O := Metric.thickening ρ C) Metric.isOpen_thickening
        (by
          change (U : Set Point) ∩ _ = ((U : Set Point) ∩ Metric.thickening ρ C) ∩ _
          rw [inter_assoc, inter_self])
        hC hτ (Metric.cthickening_subset_thickening' hρ hτρ C)
    rw [hsame s hs u v hu hv huC hvR]
    have h0 (a : ModeIndex) : (eigenGap B').coefficient v a = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [physical_ae_zero (B'.basis a.2)] with y hy
      by_cases h : y ∈ (U' : Set Point)
      · rw [hv0 y h.2, mul_zero]
        rfl
      · have h1 : (eigenGap B').mode a y = 0 := hy h
        rw [h1, map_zero, zero_mul]
        rfl
    simp [GapModes.cosinePairing, h0]
  · have h0 (a : ModeIndex) : (eigenGap B).coefficient u a = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [physical_ae_zero (B.basis a.2)] with y hy
      by_cases h : u y = 0
      · rw [h, mul_zero]
        rfl
      · have h1 : y ∉ (U : Set Point) := fun hyU => hne ⟨y, hyU, hCO (huC h)⟩
        have h2 : (eigenGap B).mode a y = 0 := hy h1
        rw [h2, map_zero, zero_mul]
        rfl
    simp [GapModes.cosinePairing, h0]

private theorem scalarFactor_coeFn {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hb : ∀ x, ‖c x‖ ≤ 1)
    (g : Physical U) :
    ((physicalScalarFactor U c g : Ambient ℂ) : Point → ℂ) =ᵐ[volume]
      fun x => c x * (g : Ambient ℂ) x := by
  have hcm : MemLp c ∞ (volume : Measure Point) :=
    memLp_top_of_bound hc.continuous.aestronglyMeasurable 1 (.of_forall hb)
  let M : Ambient ℂ →L[ℂ] Ambient ℂ :=
    (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (hcm.toLp c)
  have hM (u : Ambient ℂ) : (M u : Point → ℂ) =ᵐ[volume] fun x => c x * u x := by
    have h : (M u : Point → ℂ) =ᵐ[volume]
        fun x => (ContinuousLinearMap.lsmul ℂ ℂ) ((hcm.toLp c : Point → ℂ) x) (u x) :=
      (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hcm.toLp c) u
    filter_upwards [h, hcm.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl
  have heq : (fun g : Physical U => (physicalScalarFactor U c g : Ambient ℂ)) =
      fun g : Physical U => M (g : Ambient ℂ) := by
    refine (dense_toClosedRange _).equalizer
      (continuous_subtype_val.comp (physicalScalarFactor U c).continuous)
      (M.continuous.comp continuous_subtype_val) (funext fun f => ?_)
    change (physicalScalarFactor U c (testValue U f) : Ambient ℂ) = M (testLp U f)
    rw [(physicalScalarFactor_spec U c hc 1 zero_le_one hb).1]
    change testLp U (smoothScalarTests U c f) = M (testLp U f)
    refine Lp.ext ?_
    have h1 : (testLp U (smoothScalarTests U c f) : Point → ℂ) =ᵐ[volume]
        (smoothScalarTests U c f : Point → ℂ) :=
      MemLp.coeFn_toLp ((smoothScalarTests U c f).continuous.memLp_of_hasCompactSupport
        (smoothScalarTests U c f).hasCompactSupport)
    have h2 : (testLp U f : Point → ℂ) =ᵐ[volume] (f : Point → ℂ) :=
      MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
    filter_upwards [h1, h2, hM (testLp U f)] with x e1 e2 e3
    rw [e1, e3, e2, smoothScalarTests_apply U hc]
  rw [congrFun heq g]
  exact hM _

-- The physical space stays opaque below, which keeps instance comparisons cheap.
attribute [local irreducible] testLp physicalScalarFactor

/-- The two sheets of one time-smoothed wave cancel between functions that are farther
apart than the support of the time window. -/
private theorem two_sheets_eq_zero (hU : Bornology.IsBounded (U : Set Point))
    (B : DirichletEigenbasis U) (η : 𝓢(ℝ, ℂ)) (c : ℝ) {τ ρ : ℝ} (hτ : 0 ≤ τ) (hτρ : τ < ρ)
    (hη : tsupport η ⊆ Icc (-τ) τ) {C : Set Point} (hC : IsCompact C) (x z : Physical U)
    {u v : Point → ℂ} (hu : ((x : Ambient ℂ) : Point → ℂ) =ᵐ[volume] u)
    (hv : ((z : Ambient ℂ) : Point → ℂ) =ᵐ[volume] v)
    (huC : Function.support u ⊆ C) (hv0 : ∀ y ∈ Metric.thickening ρ C, v y = 0)
    (hvR : ∃ R, Function.support v ⊆ Metric.closedBall 0 R) :
    ⟪z, diagMultiplier B.basis (spareSymbol B η c (-1)) x⟫_ℂ +
      ⟪z, diagMultiplier B.basis (spareSymbol B η c 1) x⟫_ℂ = 0 := by
  let p : ℕ → ℂ := fun n => ⟪z, B.basis n⟫_ℂ * ⟪B.basis n, x⟫_ℂ
  have hp : Summable p := B.basis.summable_inner_mul_inner z x
  have humem : MemLp u 2 volume := (Lp.memLp (x : Ambient ℂ)).ae_eq hu
  have hvmem : MemLp v 2 volume := (Lp.memLp (z : Ambient ℂ)).ae_eq hv
  -- the coefficients of the representatives are the basis coefficients
  have hcoef (f : Physical U) (g : Point → ℂ) (hg : ((f : Ambient ℂ) : Point → ℂ) =ᵐ[volume] g)
      (n : ℕ) : (eigenGap B).coefficient g (0, n) = ⟪B.basis n, f⟫_ℂ := by
    rw [Submodule.coe_inner, L2.inner_def, GapModes.coefficient]
    refine integral_congr_ae ?_
    filter_upwards [hg] with y hy
    rw [RCLike.inner_apply', hy]
    rfl
  -- the cosine pairing is the series of the basis coefficients
  have hpair (t : ℝ) : (eigenGap B).cosinePairing t u v =
      ∑' n, (Real.cos (eigenFrequency B n * t) : ℂ) * p n := by
    have hterm (n : ℕ) : (Real.cos ((eigenGap B).frequency (0, n) * t) : ℂ) *
        ((eigenGap B).coefficient u (0, n) * conj ((eigenGap B).coefficient v (0, n))) =
        (Real.cos (eigenFrequency B n * t) : ℂ) * p n := by
      rw [hcoef x u hu, hcoef z v hv]
      exact congrArg (fun y => (Real.cos (eigenFrequency B n * t) : ℂ) * y)
        ((mul_comm _ _).trans (congrArg (· * ⟪B.basis n, x⟫_ℂ)
          (inner_conj_symm (𝕜 := ℂ) z (B.basis n))))
    have hint : Integrable (fun a => (Real.cos ((eigenGap B).frequency a * t) : ℂ) *
        ((eigenGap B).coefficient u a * conj ((eigenGap B).coefficient v a)))
        (eigenGap B).measure := by
      refine (integrable_norm_iff ?_).mp ((integrable_eigenGap B _).mpr ?_)
      · exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp
          ((eigenGap B).measurable_frequency.mul_const t))).aestronglyMeasurable.mul
          ((measurable_coefficient (eigenGap B) humem).mul
            (Complex.continuous_conj.comp_aestronglyMeasurable
              (measurable_coefficient (eigenGap B) hvmem)))
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hp.norm
        rw [norm_norm, hterm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    rw [GapModes.cosinePairing, integral_eigenGap B hint]
    exact tsum_congr hterm
  -- the cosine pairing vanishes on the support of the window
  have hzero (t : ℝ) (ht : η t ≠ 0) : (eigenGap B).cosinePairing t u v = 0 := by
    have h1 : t ∈ Icc (-τ) τ := hη (subset_tsupport _ ht)
    have h2 : (eigenGap B).cosinePairing |t| u v = 0 :=
      cosinePairing_eq_zero_of_far hU B hC hτ hτρ humem hvmem huC hv0 hvR
        ⟨abs_nonneg t, abs_le.mpr h1⟩
    rw [hpair] at h2 ⊢
    refine Eq.trans (tsum_congr fun n => ?_) h2
    rw [← Real.cos_abs, abs_mul, abs_of_nonneg (show 0 ≤ eigenFrequency B n from
      Real.sqrt_nonneg _)]
  -- the two sheets as time integrals
  let F : ℕ → ℝ → ℂ := fun n t =>
    (PhysicalWaveModes.oscillation c t * η t) * (2 * (Real.cos (eigenFrequency B n * t) : ℂ)) * p n
  have hosc (s t : ℝ) : ‖PhysicalWaveModes.oscillation s t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hcont : Continuous fun t => PhysicalWaveModes.oscillation c t := by
    unfold PhysicalWaveModes.oscillation
    fun_prop
  have hFn (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ ‖η t‖ * (2 * ‖p n‖) := by
    have h1 : ‖(2 * (Real.cos (eigenFrequency B n * t) : ℂ))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right zero_le_two (Real.abs_cos_le_one _)
    simp only [F, norm_mul (PhysicalWaveModes.oscillation c t * η t * _), norm_mul (PhysicalWaveModes.oscillation c t * η t),
      norm_mul (PhysicalWaveModes.oscillation c t), hosc, one_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (norm_nonneg _)
  have hFint (n : ℕ) : Integrable (F n) := by
    refine (η.integrable.norm.mul_const (2 * ‖p n‖)).mono' ?_ (.of_forall (hFn n))
    have h1 : Continuous (F n) := by
      have := η.continuous
      fun_prop
    exact h1.aestronglyMeasurable
  have hFsum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) ((hp.norm.mul_left 2).mul_left (∫ t, ‖η t‖))
    rw [← integral_mul_const]
    exact integral_mono (hFint n).norm (η.integrable.norm.mul_const _) (hFn n)
  have htot (n : ℕ) : (spareSymbol B η c (-1) n + spareSymbol B η c 1 n) * p n =
      ∫ t, F n t := by
    have hW (s : ℝ) : Integrable fun t => PhysicalWaveModes.oscillation s t * η t := by
      refine η.integrable.norm.mono' ?_ (.of_forall fun t => ?_)
      · have h1 : Continuous fun t => PhysicalWaveModes.oscillation s t * η t := by
          have := η.continuous
          unfold PhysicalWaveModes.oscillation
          fun_prop
        exact h1.aestronglyMeasurable
      · rw [norm_mul, hosc, one_mul]
    have hW' (s : ℝ) : angularWindow η s = ∫ t, PhysicalWaveModes.oscillation s t * η t :=
      angularWindow_eq_integral η s
    rw [spareSymbol_apply, spareSymbol_apply, hW', hW', ← integral_add (hW _) (hW _),
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h1 : PhysicalWaveModes.oscillation (c + -1 * Real.sqrt (B.value n)) t +
        PhysicalWaveModes.oscillation (c + 1 * Real.sqrt (B.value n)) t =
        PhysicalWaveModes.oscillation c t * (2 * (Real.cos (eigenFrequency B n * t) : ℂ)) := by
      unfold PhysicalWaveModes.oscillation eigenFrequency
      rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
        add_comm]
      congr 2 <;> · push_cast; ring
    dsimp only
    change (_ * η t + _ * η t) * p n = F n t
    simp only [F]
    rw [← add_mul, h1]
    ring
  have hseries (ε : ℝ) : HasSum (fun n => spareSymbol B η c ε n * p n)
      ⟪z, diagMultiplier B.basis (spareSymbol B η c ε) x⟫_ℂ := by
    refine (B.basis.hasSum_inner_mul_inner z
      (diagMultiplier B.basis (spareSymbol B η c ε) x)).congr_fun fun n => ?_
    have h1 : ⟪B.basis n, diagMultiplier B.basis (spareSymbol B η c ε) x⟫_ℂ =
        spareSymbol B η c ε n * ⟪B.basis n, x⟫_ℂ := by
      simpa only [B.basis.repr_apply_apply] using repr_diagMultiplier B.basis _ x n
    rw [h1]
    simp only [p]
    ring
  have hsum := (hseries (-1)).add (hseries 1)
  have h2 := hasSum_integral_of_summable_integral_norm hFint hFsum
  have h3 : (∫ t, ∑' n, F n t) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    change (∑' n, F n t) = 0
    by_cases ht : η t = 0
    · simp [F, ht]
    · have h4 : (∑' n, F n t) =
          (PhysicalWaveModes.oscillation c t * η t * 2) * (eigenGap B).cosinePairing t u v := by
        rw [hpair, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        simp only [F]
        ring
      rw [h4, hzero t ht, mul_zero]
  rw [h3] at h2
  exact hsum.unique (h2.congr_fun fun n => by rw [← htot n]; ring)

/-- A time-smoothed half wave between two position marks that are farther apart than the
support of the time window is as small as the symbol of the opposite sheet. -/
theorem norm_mark_halfWave_mark_le (hU : Bornology.IsBounded (U : Set Point))
    (B : DirichletEigenbasis U) (η : 𝓢(ℝ, ℂ)) {τ ρ : ℝ} (hτ : 0 ≤ τ) (hτρ : τ < ρ)
    (hη : tsupport η ⊆ Icc (-τ) τ) {a b : Point → ℂ} (ha : ContDiff ℝ ∞ a)
    (ha1 : ∀ x, ‖a x‖ ≤ 1) (hac : HasCompactSupport a) (hb : ContDiff ℝ ∞ b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hbc : HasCompactSupport b)
    (hab : ∀ x y, a x ≠ 0 → b y ≠ 0 → ρ ≤ dist x y) {c : ℝ} (hc : 0 ≤ c) (M : ℕ) :
    ‖(physicalScalarFactor U b).comp ((diagMultiplier B.basis (spareSymbol B η c (-1))).comp
        (physicalScalarFactor U a))‖ ≤ angularBound η 0 M / (1 + c) ^ M := by
  have hbudget : 0 ≤ angularBound η 0 M :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay η M 0)
  have hplus : ‖diagMultiplier B.basis (spareSymbol B η c 1)‖ ≤
      angularBound η 0 M / (1 + c) ^ M := by
    refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun n => ?_)
    have hs : 0 ≤ c + 1 * Real.sqrt (B.value n) := by
      rw [one_mul]
      exact add_nonneg hc (Real.sqrt_nonneg _)
    have h := angularWindow_decay η M (c + 1 * Real.sqrt (B.value n))
    rw [abs_of_nonneg hs] at h
    rw [spareSymbol_apply, le_div_iff₀ (pow_pos (by linarith) _), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ?_ M)
      (norm_nonneg _)) h
    rw [one_mul]
    linarith [Real.sqrt_nonneg (B.value n)]
  have hb' : ContDiff ℝ ∞ (fun x => conj (b x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hb
  have hb1' (x : Point) : ‖conj (b x)‖ ≤ 1 := by
    rw [RCLike.norm_conj]
    exact hb1 x
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hbudget (by positivity)) fun g => ?_
  let x : Physical U := physicalScalarFactor U a g
  -- moving the second mark to the left of the inner product
  have hadj (h w : Physical U) :
      ⟪h, physicalScalarFactor U b w⟫_ℂ =
        ⟪physicalScalarFactor U (fun y => conj (b y)) h, w⟫_ℂ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [scalarFactor_coeFn hb hb1 w, scalarFactor_coeFn hb' hb1' h] with y h1 h2
    rw [h1, h2, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_conj]
    ring
  have hcancel (h : Physical U) :
      ⟪h, physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c (-1)) x)⟫_ℂ =
      -⟪h, physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c 1) x)⟫_ℂ := by
    rw [hadj, hadj]
    refine eq_neg_of_add_eq_zero_left ?_
    let h' : Physical U := physicalScalarFactor U (fun y => conj (b y)) h
    let u : Point → ℂ := fun y => a y * (g : Ambient ℂ) y
    let v : Point → ℂ := fun y => conj (b y) * (h : Ambient ℂ) y
    have huC : Function.support u ⊆ tsupport a := fun y hy =>
      subset_tsupport _ (left_ne_zero_of_mul hy)
    have hv0 : ∀ y ∈ Metric.thickening ρ (tsupport a), v y = 0 := by
      intro y hy
      obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy
      obtain ⟨w', hw', hww⟩ := Metric.mem_closure_iff.mp hw (ρ - dist y w) (by linarith)
      have h1 : dist w' y < ρ := by
        have h2 := dist_triangle y w w'
        rw [dist_comm w' y]
        linarith
      have h3 : b y = 0 := by
        by_contra h4
        exact absurd (hab w' y hw' h4) (not_le.mpr h1)
      simp [v, h3]
    have hvR : ∃ R, Function.support v ⊆ Metric.closedBall 0 R := by
      obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall (0 : Point)
      refine ⟨R, fun y hy => hR (subset_tsupport _ fun h0 => hy ?_)⟩
      simp [v, h0]
    exact two_sheets_eq_zero hU B η c hτ hτρ hη hac.isCompact x h'
      (scalarFactor_coeFn ha ha1 g) (scalarFactor_coeFn hb' hb1' h) huC hv0 hvR
  have hnorm : ‖physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c (-1)) x)‖ ≤
      ‖physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c 1) x)‖ := by
    have h1 : physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c (-1)) x) =
        -physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c 1) x) :=
      ext_inner_left ℂ fun h => by rw [inner_neg_right]; exact hcancel h
    rw [h1, norm_neg]
  have hM1 (d : Point → ℂ) (hd : ContDiff ℝ ∞ d) (hd1 : ∀ y, ‖d y‖ ≤ 1) (w : Physical U) :
      ‖physicalScalarFactor U d w‖ ≤ ‖w‖ :=
    ((physicalScalarFactor U d).le_of_opNorm_le
      (physicalScalarFactor_spec U d hd 1 zero_le_one hd1).2 w).trans_eq (one_mul _)
  calc
    _ ≤ ‖physicalScalarFactor U b (diagMultiplier B.basis (spareSymbol B η c 1) x)‖ := hnorm
    _ ≤ ‖diagMultiplier B.basis (spareSymbol B η c 1) x‖ := hM1 b hb hb1 _
    _ ≤ angularBound η 0 M / (1 + c) ^ M * ‖x‖ :=
      (diagMultiplier B.basis (spareSymbol B η c 1)).le_of_opNorm_le hplus x
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM1 a ha ha1 g)
      (div_nonneg hbudget (by positivity))

end HearingTetrahedra.Wave.ForbiddenTrace
