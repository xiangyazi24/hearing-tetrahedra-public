import HearingTetrahedra.Wave.PeriodicTrace.DelayTransform
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# Marked traces with one wave kernel in each gap

A wave model is given by its spectral modes: a measure space of modes with frequencies. A chain
of models, one for each gap, has a marked trace with the same joint weights as the Dirichlet
trace. The trace converges absolutely. Adding the backward half-wave in every gap changes it
only by a rapidly decaying term.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- Labels of modes: three continuous parameters and one integer. -/
abbrev ModeIndex := Point × ℕ

/-- The spectral modes of a wave operator with their frequencies and their
spectral measure. -/
structure GapModes where
  /-- The spectral measure. -/
  measure : Measure ModeIndex
  /-- The spectral measure is sigma-finite. -/
  sigmaFinite : SigmaFinite measure
  /-- The mode functions, zero off the domain. -/
  mode : ModeIndex → Point → ℂ
  /-- The frequencies. -/
  frequency : ModeIndex → ℝ
  /-- Joint measurability of the modes. -/
  measurable_mode : Measurable (Function.uncurry mode)
  /-- Measurability of the frequencies. -/
  measurable_frequency : Measurable frequency
  /-- Frequencies are nonnegative. -/
  frequency_nonneg : ∀ a, 0 ≤ frequency a

attribute [instance] GapModes.sigmaFinite

/-- The squared mass of a mode in a ball about the origin. -/
def GapModes.mass (F : GapModes) (R : ℝ) (a : ModeIndex) : ℝ :=
  ∫ x in Metric.closedBall (0 : Point) R, ‖F.mode a x‖ ^ 2

/-- The analytic conditions on a family of modes: local square integrability, a
locally finite trace of the third power of the resolvent, and Bessel's inequality in
qualitative form. -/
structure GapModes.Regular (F : GapModes) : Prop where
  /-- Local square integrability. -/
  local_sq : ∀ a R, IntegrableOn (fun x => ‖F.mode a x‖ ^ 2) (Metric.closedBall (0 : Point) R)
  /-- The third power of the resolvent is locally of trace class. -/
  trace : ∀ R, Integrable (fun a => F.mass R a * ((1 + F.frequency a ^ 2) ^ 3)⁻¹) F.measure
  /-- The coefficients of a compactly supported function are square integrable. -/
  bessel : ∀ u : Point → ℂ, MemLp u 2 volume →
    (∃ R, Function.support u ⊆ Metric.closedBall 0 R) →
    Integrable (fun a => ‖∫ y, conj (F.mode a y) * u y‖ ^ 2) F.measure

/-- The mass of a mode is nonnegative. -/
theorem GapModes.mass_nonneg (F : GapModes) (R : ℝ) (a : ModeIndex) : 0 ≤ F.mass R a :=
  integral_nonneg fun _ => by positivity

/-- The spatial factor of a mode vector for a chain of models. -/
def chainKernel (F : Fin (m + 1) → GapModes) (n : Fin (m + 1) → ModeIndex)
    (x : Fin (m + 1) → Point) : ℂ :=
  ∏ j, (F j).mode (n j) (x (j + 1)) * conj ((F j).mode (n j) (x j))

/-- One term of the marked trace of a chain, with given delay frequencies. -/
def chainMode (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (l : Fin (m + 1) → ℝ)
    (n : Fin (m + 1) → ModeIndex) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ x, chainKernel F n x * delayTransform w l x

/-- The product of the spectral measures of a chain. -/
def chainMeasure (F : Fin (m + 1) → GapModes) : Measure (Fin (m + 1) → ModeIndex) :=
  Measure.pi fun j => (F j).measure

/-- The delay frequencies with the backward half-wave in the gaps of `T` and the
forward half-wave in the other gaps. -/
def signedFrequency (F : Fin (m + 1) → GapModes) (T : Finset (Fin (m + 1))) (k : ℝ)
    (n : Fin (m + 1) → ModeIndex) (j : Fin (m + 1)) : ℝ :=
  if j ∈ T then k + (F j).frequency (n j) else k - (F j).frequency (n j)

/-- The marked trace of a chain with the backward half-wave in the gaps of `T`. -/
def signedTrace (F : Fin (m + 1) → GapModes) (T : Finset (Fin (m + 1)))
    (w : MarkedPoint m → ℂ) (k : ℝ) : ℂ :=
  ∫ n, chainMode F w (signedFrequency F T k n) n ∂chainMeasure F

/-- The marked trace of a chain of forward half-waves. -/
def chainTrace (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (k : ℝ) : ℂ :=
  signedTrace F ∅ w k

/-- The marked trace of a chain with twice the wave cosine in every gap. -/
def cosineTrace (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (k : ℝ) : ℂ :=
  ∑ T : Finset (Fin (m + 1)), signedTrace F T w k

/-- The factor of the chain kernel at one mark. -/
def chainFactor (F : Fin (m + 1) → GapModes) (n : Fin (m + 1) → ModeIndex) (i : Fin (m + 1))
    (x : Point) : ℂ :=
  (F (i - 1)).mode (n (i - 1)) x * conj ((F i).mode (n i) x)

/-- The chain kernel is a product over the marks. -/
theorem chainKernel_eq (F : Fin (m + 1) → GapModes) (n : Fin (m + 1) → ModeIndex)
    (x : Fin (m + 1) → Point) : chainKernel F n x = ∏ i, chainFactor F n i (x i) := by
  simp only [chainKernel, chainFactor, Finset.prod_mul_distrib]
  congr 1
  rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1)))
    (fun i => (F (i - 1)).mode (n (i - 1)) (x i))]
  simp

/-- The chain kernel is jointly measurable. -/
theorem measurable_chainKernel (F : Fin (m + 1) → GapModes) :
    Measurable fun p : (Fin (m + 1) → ModeIndex) × (Fin (m + 1) → Point) =>
      chainKernel F p.1 p.2 := by
  unfold chainKernel
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  have h1 : Measurable fun p : (Fin (m + 1) → ModeIndex) × (Fin (m + 1) → Point) =>
      (F j).mode (p.1 j) (p.2 (j + 1)) :=
    (F j).measurable_mode.comp
      (f := fun p : (Fin (m + 1) → ModeIndex) × (Fin (m + 1) → Point) => (p.1 j, p.2 (j + 1)))
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply (j + 1)).comp measurable_snd))
  have h2 : Measurable fun p : (Fin (m + 1) → ModeIndex) × (Fin (m + 1) → Point) =>
      (F j).mode (p.1 j) (p.2 j) :=
    (F j).measurable_mode.comp
      (f := fun p : (Fin (m + 1) → ModeIndex) × (Fin (m + 1) → Point) => (p.1 j, p.2 j))
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  exact h1.mul (Complex.continuous_conj.measurable.comp h2)

/-- Each mode is a measurable function. -/
theorem GapModes.measurable_apply (F : GapModes) (a : ModeIndex) : Measurable (F.mode a) :=
  F.measurable_mode.comp measurable_prodMk_left

/-- Modes are square integrable on balls. -/
theorem GapModes.Regular.memLp {F : GapModes} (hF : F.Regular) (a : ModeIndex) (R : ℝ) :
    MemLp (F.mode a) 2 (volume.restrict (Metric.closedBall (0 : Point) R)) :=
  (memLp_two_iff_integrable_sq_norm (F.measurable_apply a).aestronglyMeasurable).mpr
    (hF.local_sq a R)

private theorem factor_integrable {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (n : Fin (m + 1) → ModeIndex) (i : Fin (m + 1)) (R : ℝ) :
    Integrable (chainFactor F n i) (volume.restrict (Metric.closedBall (0 : Point) R)) :=
  ((hF _).memLp _ R).integrable_mul ((hF _).memLp _ R).star

private theorem integral_norm_factor {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (n : Fin (m + 1) → ModeIndex) (i : Fin (m + 1)) (R : ℝ) :
    ∫ x in Metric.closedBall (0 : Point) R, ‖chainFactor F n i x‖ ≤
      Real.sqrt ((F (i - 1)).mass R (n (i - 1))) * Real.sqrt ((F i).mass R (n i)) := by
  have h1 := (hF (i - 1)).memLp (n (i - 1)) R
  have h2 := (hF i).memLp (n i) R
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Metric.closedBall (0 : Point) R))
    (f := (F (i - 1)).mode (n (i - 1))) (g := (F i).mode (n i)) Real.HolderConjugate.two_two
    (by simpa using h1) (by simpa using h2)
  have he : ∀ x, ‖chainFactor F n i x‖ =
      ‖(F (i - 1)).mode (n (i - 1)) x‖ * ‖(F i).mode (n i) x‖ := fun x => by
    rw [chainFactor, norm_mul, RCLike.norm_conj]
  simp only [he]
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, GapModes.mass] using h

/-- The product of balls that contains all position tuples of size at most `R`. -/
def positionBox (m : ℕ) (R : ℝ) : Set (Fin (m + 1) → Point) :=
  Set.univ.pi fun _ => Metric.closedBall 0 R

private theorem restrict_box (R : ℝ) :
    (volume : Measure (Fin (m + 1) → Point)).restrict (positionBox m R) =
      Measure.pi fun _ => volume.restrict (Metric.closedBall (0 : Point) R) :=
  Measure.restrict_pi_pi _ _

/-- The chain kernel is integrable on every box. -/
theorem integrableOn_chainKernel {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (n : Fin (m + 1) → ModeIndex) (R : ℝ) :
    IntegrableOn (chainKernel F n) (positionBox m R) := by
  rw [IntegrableOn, restrict_box]
  exact (Integrable.fintype_prod (fun i => factor_integrable hF n i R)).congr
    (.of_forall fun x => (chainKernel_eq F n x).symm)

/-- The chain kernel on a box is bounded by the masses of its modes. -/
theorem integral_norm_chainKernel {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (n : Fin (m + 1) → ModeIndex) (R : ℝ) :
    ∫ x in positionBox m R, ‖chainKernel F n x‖ ≤ ∏ j, (F j).mass R (n j) := by
  rw [restrict_box]
  simp only [chainKernel_eq, norm_prod]
  rw [integral_fintype_prod_eq_prod (fun i x => ‖chainFactor F n i x‖)]
  calc
    _ ≤ ∏ i, (Real.sqrt ((F (i - 1)).mass R (n (i - 1))) * Real.sqrt ((F i).mass R (n i))) :=
      Finset.prod_le_prod (fun i _ => integral_nonneg fun x => norm_nonneg _)
        (fun i _ => integral_norm_factor hF n i R)
    _ = (∏ i, Real.sqrt ((F i).mass R (n i))) * ∏ i, Real.sqrt ((F i).mass R (n i)) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1)))
        (fun i => Real.sqrt ((F (i - 1)).mass R (n (i - 1))))]
      simp
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt ((F i).mass_nonneg R _)

/-- A bounded amplitude supported in a box is integrated against the chain kernel
with a bound by the masses. -/
theorem norm_integral_chainKernel_le {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (n : Fin (m + 1) → ModeIndex) {R D : ℝ} (hD : 0 ≤ D)
    {q : (Fin (m + 1) → Point) → ℂ} (hq : ∀ x, ‖q x‖ ≤ D) (h0 : ∀ x ∉ positionBox m R, q x = 0) :
    ‖∫ x, chainKernel F n x * q x‖ ≤ D * ∏ j, (F j).mass R (n j) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := positionBox m R)
    (fun x hx => by rw [h0 x hx, mul_zero])]
  calc
    _ ≤ ∫ x in positionBox m R, ‖chainKernel F n x‖ * D := by
      apply norm_integral_le_of_norm_le ((integrableOn_chainKernel hF n R).norm.mul_const D)
      exact .of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hq x) (norm_nonneg _)
    _ = (∫ x in positionBox m R, ‖chainKernel F n x‖) * D := integral_mul_const _ _
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (integral_norm_chainKernel hF n R) hD

/-- The positions of a joint test lie in a box. -/
theorem JointTest.exists_box {w : MarkedPoint m → ℂ} (h : JointTest w) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : MarkedPoint m, w z ≠ 0 → z.1 ∈ positionBox m R := by
  have hK : IsCompact (Prod.fst '' tsupport w) := h.2.isCompact.image continuous_fst
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ Prod.fst '' tsupport w, ‖x‖ ≤ R :=
    hK.isBounded.exists_norm_le
  have hR0 : (0 : ℝ) ≤ |R| := abs_nonneg R
  refine ⟨|R|, hR0, fun z hz => ?_⟩
  have h1 : ‖z.1‖ ≤ R := hR z.1 ⟨z, subset_tsupport w hz, rfl⟩
  rw [positionBox, Set.mem_univ_pi]
  intro j
  rw [mem_closedBall_zero_iff]
  exact (norm_le_pi_norm z.1 j).trans (h1.trans (le_abs_self R))

/-- Outside the box of the positions the delay transform vanishes. -/
theorem delayTransform_eq_zero {w : MarkedPoint m → ℂ} {R : ℝ}
    (hR : ∀ z : MarkedPoint m, w z ≠ 0 → z.1 ∈ positionBox m R) (l : Fin (m + 1) → ℝ)
    {x : Fin (m + 1) → Point} (hx : x ∉ positionBox m R) : delayTransform w l x = 0 := by
  have h (s) : w (x, s) = 0 := by
    by_contra h
    exact hx (hR (x, s) h)
  simp [delayTransform, h]

/-- Every term of a chain trace is bounded by the masses of its modes and by an
arbitrary power of its delay frequencies. -/
theorem chainMode_bound {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (P : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧
      ∀ (l : Fin (m + 1) → ℝ) (n : Fin (m + 1) → ModeIndex), ‖chainMode F w l n‖ ≤
        C * ∏ j, ((F j).mass R (n j) * ((1 + l j ^ 2) ^ P)⁻¹) := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h P
  obtain ⟨R, _, hR⟩ := h.exists_box
  have hc : (0 : ℝ) ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ := norm_nonneg _
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * C, R, mul_nonneg hc hC, ?_⟩
  intro l n
  have hD : 0 ≤ C * ∏ j, ((1 + l j ^ 2) ^ P)⁻¹ :=
    mul_nonneg hC (Finset.prod_nonneg fun j _ => by positivity)
  have h1 : ‖∫ x, chainKernel F n x * delayTransform w l x‖ ≤
      (C * ∏ j, ((1 + l j ^ 2) ^ P)⁻¹) * ∏ j, (F j).mass R (n j) :=
    norm_integral_chainKernel_le hF n hD (hb l) fun x hx => delayTransform_eq_zero hR l hx
  have h2 : ∏ j, ((F j).mass R (n j) * ((1 + l j ^ 2) ^ P)⁻¹) =
      (∏ j, (F j).mass R (n j)) * ∏ j, ((1 + l j ^ 2) ^ P)⁻¹ := Finset.prod_mul_distrib
  rw [chainMode, norm_mul, h2]
  refine (mul_le_mul_of_nonneg_left h1 hc).trans (le_of_eq ?_)
  ring

/-- The delay frequencies depend measurably on the modes. -/
theorem measurable_signedFrequency (F : Fin (m + 1) → GapModes) (T : Finset (Fin (m + 1)))
    (k : ℝ) : Measurable (signedFrequency F T k) := by
  refine measurable_pi_lambda _ fun j => ?_
  have hj : Measurable fun n : Fin (m + 1) → ModeIndex => (F j).frequency (n j) :=
    (F j).measurable_frequency.comp (measurable_pi_apply j)
  unfold signedFrequency
  split_ifs
  · exact measurable_const.add hj
  · exact measurable_const.sub hj

/-- The terms of a signed trace depend measurably on the modes. -/
theorem measurable_chainMode (F : Fin (m + 1) → GapModes) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (T : Finset (Fin (m + 1))) (k : ℝ) :
    StronglyMeasurable fun n => chainMode F w (signedFrequency F T k n) n := by
  apply StronglyMeasurable.const_mul
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  exact (measurable_chainKernel F).mul ((continuous_delayTransform h).measurable.comp
    (((measurable_signedFrequency F T k).comp measurable_fst).prodMk measurable_snd))

/-- A shifted resolvent weight is controlled by the unshifted one. -/
theorem shifted_weight_le (k ν : ℝ) :
    ((1 + (k - ν) ^ 2) ^ 3)⁻¹ ≤ 8 * (1 + k ^ 2) ^ 3 * ((1 + ν ^ 2) ^ 3)⁻¹ := by
  have h : 1 + ν ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + (k - ν) ^ 2) := by
    nlinarith [sq_nonneg (ν - 2 * k), sq_nonneg (k * (k - ν)), sq_nonneg k]
  have h3 : (1 + ν ^ 2) ^ 3 ≤ (2 * (1 + k ^ 2) * (1 + (k - ν) ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h 3
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := h3
    _ = _ := by ring

/-- The same control for both signs of the frequency. -/
theorem signed_weight_le (F : Fin (m + 1) → GapModes) (T : Finset (Fin (m + 1))) (k : ℝ)
    (n : Fin (m + 1) → ModeIndex) (j : Fin (m + 1)) :
    ((1 + signedFrequency F T k n j ^ 2) ^ 3)⁻¹ ≤
      8 * (1 + k ^ 2) ^ 3 * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹ := by
  unfold signedFrequency
  split_ifs
  · simpa using shifted_weight_le k (-(F j).frequency (n j))
  · exact shifted_weight_le k _

private theorem integrable_masses {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (R : ℝ) : Integrable (fun n : Fin (m + 1) → ModeIndex =>
      ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) (chainMeasure F) :=
  Integrable.fintype_prod fun j => (hF j).trace R

private theorem masses_nonneg (F : Fin (m + 1) → GapModes) (R : ℝ)
    (n : Fin (m + 1) → ModeIndex) :
    0 ≤ ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) :=
  Finset.prod_nonneg fun j _ => mul_nonneg ((F j).mass_nonneg R _) (by positivity)

private theorem weights_le (F : Fin (m + 1) → GapModes) (T : Finset (Fin (m + 1))) (k R : ℝ)
    (n : Fin (m + 1) → ModeIndex) :
    ∏ j, ((F j).mass R (n j) * ((1 + signedFrequency F T k n j ^ 2) ^ 3)⁻¹) ≤
      (8 * (1 + k ^ 2) ^ 3) ^ (m + 1) *
        ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) := by
  calc
    _ ≤ ∏ j, (8 * (1 + k ^ 2) ^ 3 *
        ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) := by
      apply Finset.prod_le_prod
      · exact fun j _ => mul_nonneg ((F j).mass_nonneg R _) (by positivity)
      · intro j _
        calc
          _ ≤ (F j).mass R (n j) * (8 * (1 + k ^ 2) ^ 3 *
              ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left (signed_weight_le F T k n j) ((F j).mass_nonneg R _)
          _ = _ := by ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A uniform integrable bound for a bounded amplitude of the modes: masses times
resolvent weights. -/
theorem integrable_signed_weights {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (T : Finset (Fin (m + 1))) (k R : ℝ) : Integrable (fun n : Fin (m + 1) → ModeIndex =>
      ∏ j, ((F j).mass R (n j) * ((1 + signedFrequency F T k n j ^ 2) ^ 3)⁻¹))
        (chainMeasure F) := by
  apply ((integrable_masses hF R).const_mul ((8 * (1 + k ^ 2) ^ 3) ^ (m + 1))).mono'
  · apply Measurable.aestronglyMeasurable
    refine Finset.measurable_fun_prod _ fun j _ => ?_
    have h1 : Measurable ((F j).mass R) := by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
        (f := fun a x => ‖(F j).mode a x‖ ^ 2)
      exact ((F j).measurable_mode.norm.pow_const 2).stronglyMeasurable
    have h2 : Measurable fun n => signedFrequency F T k n j :=
      (measurable_pi_apply j).comp (measurable_signedFrequency F T k)
    exact (h1.comp (measurable_pi_apply j)).mul (((h2.pow_const 2).const_add 1).pow_const 3).inv
  · refine .of_forall fun n => ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ =>
      mul_nonneg ((F j).mass_nonneg R _) (by positivity))]
    exact weights_le F T k R n

/-- Signed traces converge absolutely. -/
theorem integrable_chainMode {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (T : Finset (Fin (m + 1))) (k : ℝ) :
    Integrable (fun n => chainMode F w (signedFrequency F T k n) n) (chainMeasure F) := by
  obtain ⟨C, R, _, hb⟩ := chainMode_bound hF h 3
  exact ((integrable_signed_weights hF T k R).const_mul C).mono'
    (measurable_chainMode F h T k).aestronglyMeasurable (.of_forall fun n => hb _ n)

/-- A signed trace with at least one backward half-wave decays rapidly. -/
theorem rapidDecay_signedTrace {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {w : MarkedPoint m → ℂ} (h : JointTest w) {T : Finset (Fin (m + 1))} (hT : T.Nonempty) :
    RapidDecay (signedTrace F T w) := by
  intro N
  obtain ⟨i, hi⟩ := hT
  let Q := 3 * (m + 1) + N
  obtain ⟨C, R, hC, hb⟩ := chainMode_bound hF h (3 + Q)
  let I := ∫ n, (∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹))
    ∂chainMeasure F
  have hI : 0 ≤ I := integral_nonneg fun n => masses_nonneg F R n
  refine ⟨C * 8 ^ (m + 1) * I, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hp (n : Fin (m + 1) → ModeIndex) : ‖chainMode F w (signedFrequency F T k n) n‖ ≤
      (C * 8 ^ (m + 1) * ((1 + k ^ 2) ^ N)⁻¹) *
        ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) := by
    let l := signedFrequency F T k n
    have h1 : ∏ j, ((1 + l j ^ 2) ^ Q)⁻¹ ≤ ((1 + k ^ 2) ^ Q)⁻¹ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc
        _ ≤ ((1 + k ^ 2) ^ Q)⁻¹ * 1 := by
          apply mul_le_mul _ _ (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
          · apply inv_anti₀ (by positivity)
            apply pow_le_pow_left₀ (by positivity)
            have : l i = k + (F i).frequency (n i) := by simp [l, signedFrequency, hi]
            rw [this]
            nlinarith [(F i).frequency_nonneg (n i)]
          · exact Finset.prod_le_one (fun j _ => by positivity) fun j _ =>
              inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (l j)]))
        _ = _ := mul_one _
    have h2 := weights_le F T k R n
    have h3 : ∏ j, ((F j).mass R (n j) * ((1 + l j ^ 2) ^ (3 + Q))⁻¹) =
        (∏ j, ((F j).mass R (n j) * ((1 + l j ^ 2) ^ 3)⁻¹)) * ∏ j, ((1 + l j ^ 2) ^ Q)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [pow_add, mul_inv]
      ring
    calc
      _ ≤ C * ∏ j, ((F j).mass R (n j) * ((1 + l j ^ 2) ^ (3 + Q))⁻¹) := hb l n
      _ ≤ C * (((8 * (1 + k ^ 2) ^ 3) ^ (m + 1) *
          ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) *
            ((1 + k ^ 2) ^ Q)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ hC
        rw [h3]
        exact mul_le_mul h2 h1 (Finset.prod_nonneg fun j _ => by positivity)
          (mul_nonneg (by positivity) (masses_nonneg F R n))
      _ = _ := by
        have he : (8 * (1 + k ^ 2) ^ 3) ^ (m + 1) * ((1 + k ^ 2) ^ Q)⁻¹ =
            8 ^ (m + 1) * ((1 + k ^ 2) ^ N)⁻¹ := by
          have h0 : (1 + k ^ 2) ≠ 0 := by positivity
          have h1 : (1 + k ^ 2) ^ (3 * (m + 1)) ≠ 0 := pow_ne_zero _ h0
          rw [mul_pow, ← pow_mul, show Q = 3 * (m + 1) + N from rfl,
            pow_add (1 + k ^ 2) (3 * (m + 1)) N, mul_inv]
          calc
            _ = 8 ^ (m + 1) * ((1 + k ^ 2) ^ (3 * (m + 1)) *
                ((1 + k ^ 2) ^ (3 * (m + 1)))⁻¹) * ((1 + k ^ 2) ^ N)⁻¹ := by ring
            _ = _ := by rw [mul_inv_cancel₀ h1, mul_one]
        linear_combination (C * ∏ j, ((F j).mass R (n j) *
          ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹)) * he
  calc
    _ ≤ ∫ n, (C * 8 ^ (m + 1) * ((1 + k ^ 2) ^ N)⁻¹) *
        ∏ j, ((F j).mass R (n j) * ((1 + (F j).frequency (n j) ^ 2) ^ 3)⁻¹) ∂chainMeasure F :=
      norm_integral_le_of_norm_le ((integrable_masses hF R).const_mul _) (.of_forall hp)
    _ = (C * 8 ^ (m + 1) * I) * ((1 + k ^ 2) ^ N)⁻¹ := by
      rw [integral_const_mul]
      ring
    _ ≤ (C * 8 ^ (m + 1) * I) * (k ^ N)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hk0 (by nlinarith) N
    _ = _ := (div_eq_mul_inv _ _).symm

/-- The chain of forward half-waves and the chain of doubled wave cosines have the
same trace up to rapid decay. -/
theorem rapidDecay_cosine_sub_chain {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {w : MarkedPoint m → ℂ} (h : JointTest w) :
    RapidDecay fun k => cosineTrace F w k - chainTrace F w k := by
  classical
  have he : (fun k => cosineTrace F w k - chainTrace F w k) = fun k =>
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).erase ∅, signedTrace F T w k := by
    funext k
    rw [cosineTrace, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), chainTrace,
      add_sub_cancel_left]
  rw [he]
  intro N
  have hr : ∀ T : Finset (Fin (m + 1)), ∃ C : ℝ, T ≠ ∅ → ∀ᶠ k : ℝ in atTop,
      ‖signedTrace F T w k‖ ≤ C / k ^ N := by
    intro T
    by_cases hT : T = ∅
    · exact ⟨0, fun h => absurd hT h⟩
    · obtain ⟨C, hC⟩ := rapidDecay_signedTrace hF h (Finset.nonempty_iff_ne_empty.mpr hT) N
      exact ⟨C, fun _ => hC⟩
  choose C hC using hr
  refine ⟨∑ T ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).erase ∅, C T, ?_⟩
  have hall : ∀ᶠ k : ℝ in atTop, ∀ T : Finset (Fin (m + 1)), T ≠ ∅ →
      ‖signedTrace F T w k‖ ≤ C T / k ^ N :=
    eventually_all.mpr fun T => by
      by_cases hT : T = ∅
      · exact .of_forall fun _ h => absurd hT h
      · filter_upwards [hC T hT] with k hk _ using hk
  filter_upwards [hall] with k hk
  rw [Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T hT => hk T (Finset.ne_of_mem_erase hT))

end HearingTetrahedra.Wave.PeriodicTrace
