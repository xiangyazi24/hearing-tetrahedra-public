import HearingTetrahedra.Wave.PeriodicTrace.ChainTrace
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Exchange of the wave kernels of a chain

If in every gap the wave cosines of two models agree on functions supported in the position set
of the gap, for all delays of the gap, then the two chains have the same cosine trace. Together
with the removal of the backward half-wave this compares the half-wave traces up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- The coefficient of a function in a mode. -/
def GapModes.coefficient (F : GapModes) (u : Point → ℂ) (a : ModeIndex) : ℂ :=
  ∫ y, conj (F.mode a y) * u y

/-- The pairing of the wave cosine at time `s`, applied to `u`, with `v`. -/
def GapModes.cosinePairing (F : GapModes) (s : ℝ) (u v : Point → ℂ) : ℂ :=
  ∫ a, (Real.cos (F.frequency a * s) : ℂ) * (F.coefficient u a * conj (F.coefficient v a))
    ∂F.measure

/-- The wave cosines of two models agree up to time `r` on square-integrable functions
supported in `C`. -/
def SameWaves (F G : GapModes) (C : Set Point) (r : ℝ) : Prop :=
  ∀ s ∈ Icc 0 r, ∀ u v : Point → ℂ, MemLp u 2 volume → MemLp v 2 volume →
    Function.support u ⊆ C → (∃ R, Function.support v ⊆ Metric.closedBall 0 R) →
    F.cosinePairing s u v = G.cosinePairing s u v

/-- The sum of the delay transforms over all choices of half-waves. -/
def cosineAmplitude (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (k : ℝ)
    (n : Fin (m + 1) → ModeIndex) (x : Fin (m + 1) → Point) : ℂ :=
  ∑ T : Finset (Fin (m + 1)), delayTransform w (signedFrequency F T k n) x

private theorem sum_delayPhase (ν s : Fin (m + 1) → ℝ) (k : ℝ) :
    ∑ T : Finset (Fin (m + 1)), delayPhase (fun j => if j ∈ T then k + ν j else k - ν j) s =
      ∏ j, (Complex.exp (Complex.I * ((k * s j : ℝ) : ℂ)) * (2 * (Real.cos (ν j * s j) : ℂ))) := by
  classical
  have hfac (l : Fin (m + 1) → ℝ) :
      delayPhase l s = ∏ j, Complex.exp (Complex.I * ((l j * s j : ℝ) : ℂ)) := by
    rw [delayPhase, ← Complex.exp_sum, ← Finset.mul_sum]
    push_cast
    rfl
  have hsum (j : Fin (m + 1)) :
      Complex.exp (Complex.I * ((k * s j : ℝ) : ℂ)) * (2 * (Real.cos (ν j * s j) : ℂ)) =
        Complex.exp (Complex.I * (((k + ν j) * s j : ℝ) : ℂ)) +
          Complex.exp (Complex.I * (((k - ν j) * s j : ℝ) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  simp only [hsum]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hfac, ← Finset.prod_mul_prod_compl T]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp only [if_pos hj]
  · exact Finset.prod_congr rfl fun j hj => by simp only [if_neg (Finset.mem_compl.mp hj)]

/-- The cosine amplitude tests the product of the doubled cosines of the gaps. -/
theorem cosineAmplitude_eq (F : Fin (m + 1) → GapModes) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) (n : Fin (m + 1) → ModeIndex) (x : Fin (m + 1) → Point) :
    cosineAmplitude F w k n x = ∫ s, w (x, s) *
      ∏ j, (Complex.exp (Complex.I * ((k * s j : ℝ) : ℂ)) *
        (2 * (Real.cos ((F j).frequency (n j) * s j) : ℂ))) := by
  unfold cosineAmplitude delayTransform
  rw [← integral_finsetSum _ fun T _ => integrable_delay h _ x]
  congr 1
  funext s
  rw [← Finset.mul_sum, ← sum_delayPhase (fun j => (F j).frequency (n j)) s k]
  rfl

/-- The resolvent weights of all choices of half-waves. -/
def signedWeight (F : Fin (m + 1) → GapModes) (k : ℝ) (n : Fin (m + 1) → ModeIndex) : ℝ :=
  ∑ T : Finset (Fin (m + 1)), ∏ j, ((1 + signedFrequency F T k n j ^ 2) ^ 3)⁻¹

private theorem signedWeight_nonneg (F : Fin (m + 1) → GapModes) (k : ℝ)
    (n : Fin (m + 1) → ModeIndex) : 0 ≤ signedWeight F k n :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

/-- Amplitudes on modes and positions with a bounded position set and with enough
decay in the modes. -/
structure IsAmplitude (F : Fin (m + 1) → GapModes) (k C R : ℝ)
    (A : (Fin (m + 1) → ModeIndex) → (Fin (m + 1) → Point) → ℂ) : Prop where
  /-- Joint measurability. -/
  meas : Measurable (Function.uncurry A)
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ C
  /-- Decay in the modes. -/
  bound : ∀ n x, ‖A n x‖ ≤ C * signedWeight F k n
  /-- The positions stay in a box. -/
  box : ∀ n, ∀ x ∉ positionBox m R, A n x = 0

/-- The trace of a chain with a given amplitude. -/
def amplitudeTrace (F : Fin (m + 1) → GapModes)
    (A : (Fin (m + 1) → ModeIndex) → (Fin (m + 1) → Point) → ℂ) : ℂ :=
  ∫ n, (∫ x, chainKernel F n x * A n x) ∂chainMeasure F

section Amplitudes

variable {F : Fin (m + 1) → GapModes} {k C R : ℝ}
  {A : (Fin (m + 1) → ModeIndex) → (Fin (m + 1) → Point) → ℂ}

private theorem kernel_integrable (hF : ∀ j, (F j).Regular) (hA : IsAmplitude F k C R A)
    (n : Fin (m + 1) → ModeIndex) : Integrable fun x => chainKernel F n x * A n x := by
  have h1 : IntegrableOn (fun x => chainKernel F n x * A n x) (positionBox m R) := by
    apply Integrable.mul_bdd (c := C * signedWeight F k n) (integrableOn_chainKernel hF n R)
    · exact (hA.meas.comp measurable_prodMk_left).aestronglyMeasurable
    · exact .of_forall (hA.bound n)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h1
  by_contra h
  exact hx (by simp only [hA.box n x h, mul_zero])

/-- The bound for the position integral of an amplitude. -/
def massWeight (F : Fin (m + 1) → GapModes) (k R : ℝ) (n : Fin (m + 1) → ModeIndex) : ℝ :=
  ∑ T : Finset (Fin (m + 1)),
    ∏ j, ((F j).mass R (n j) * ((1 + signedFrequency F T k n j ^ 2) ^ 3)⁻¹)

private theorem massWeight_eq (F : Fin (m + 1) → GapModes) (k R : ℝ)
    (n : Fin (m + 1) → ModeIndex) :
    massWeight F k R n = signedWeight F k n * ∏ j, (F j).mass R (n j) := by
  rw [massWeight, signedWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, mul_comm]

private theorem integrable_massWeight (hF : ∀ j, (F j).Regular) (k R : ℝ) :
    Integrable (massWeight F k R) (chainMeasure F) :=
  integrable_finsetSum _ fun T _ => integrable_signed_weights hF T k R

private theorem inner_bound (hF : ∀ j, (F j).Regular) (hA : IsAmplitude F k C R A)
    (n : Fin (m + 1) → ModeIndex) :
    ‖∫ x, chainKernel F n x * A n x‖ ≤ C * massWeight F k R n := by
  have h := norm_integral_chainKernel_le hF n
    (mul_nonneg hA.nonneg (signedWeight_nonneg F k n)) (hA.bound n) (hA.box n)
  rwa [mul_assoc, ← massWeight_eq] at h

private theorem inner_measurable (F : Fin (m + 1) → GapModes)
    (hA : Measurable (Function.uncurry A)) :
    StronglyMeasurable fun n => ∫ x, chainKernel F n x * A n x := by
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_chainKernel F).mul hA).stronglyMeasurable

/-- The position integral of an amplitude is integrable over the modes. -/
theorem IsAmplitude.integrable (hF : ∀ j, (F j).Regular) (hA : IsAmplitude F k C R A) :
    Integrable (fun n => ∫ x, chainKernel F n x * A n x) (chainMeasure F) :=
  ((integrable_massWeight hF k R).const_mul C).mono'
    (inner_measurable F hA.meas).aestronglyMeasurable (.of_forall (inner_bound hF hA))

/-- The trace is continuous under pointwise convergence of amplitudes with common
bounds. -/
theorem tendsto_amplitudeTrace (hF : ∀ j, (F j).Regular)
    {B : ℕ → (Fin (m + 1) → ModeIndex) → (Fin (m + 1) → Point) → ℂ}
    (hB : ∀ N, IsAmplitude F k C R (B N))
    (hlim : ∀ n x, Tendsto (fun N => B N n x) atTop (𝓝 (A n x))) :
    Tendsto (fun N => amplitudeTrace F (B N)) atTop (𝓝 (amplitudeTrace F A)) := by
  apply tendsto_integral_of_dominated_convergence (fun n => C * massWeight F k R n)
  · exact fun N => (inner_measurable F (hB N).meas).aestronglyMeasurable
  · exact (integrable_massWeight hF k R).const_mul C
  · exact fun N => .of_forall (inner_bound hF (hB N))
  · refine .of_forall fun n => ?_
    apply tendsto_integral_of_dominated_convergence (fun x => (positionBox m R).indicator
      (fun x => ‖chainKernel F n x‖ * (C * signedWeight F k n)) x)
    · exact fun N => (kernel_integrable hF (hB N) n).aestronglyMeasurable
    · apply (integrable_indicator_iff ?_).mpr
      · exact (integrableOn_chainKernel hF n R).norm.mul_const _
      · exact MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
    · refine fun N => .of_forall fun x => ?_
      by_cases hx : x ∈ positionBox m R
      · rw [indicator_of_mem hx, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB N).bound n x) (norm_nonneg _)
      · rw [indicator_of_notMem hx, (hB N).box n x hx, mul_zero, norm_zero]
    · exact .of_forall fun x => (hlim n x).const_mul _

/-- The trace is additive over finite sums of amplitudes. -/
theorem amplitudeTrace_sum {ι : Type*} (s : Finset ι) (hF : ∀ j, (F j).Regular)
    {B : ι → (Fin (m + 1) → ModeIndex) → (Fin (m + 1) → Point) → ℂ}
    (hB : ∀ i ∈ s, IsAmplitude F k C R (B i)) :
    amplitudeTrace F (fun n x => ∑ i ∈ s, B i n x) = ∑ i ∈ s, amplitudeTrace F (B i) := by
  unfold amplitudeTrace
  rw [← integral_finsetSum _ fun i hi => (hB i hi).integrable hF]
  congr 1
  funext n
  rw [← integral_finsetSum _ fun i hi => kernel_integrable hF (hB i hi) n]
  simp only [Finset.mul_sum]

end Amplitudes

private theorem measurable_cosineAmplitude (F : Fin (m + 1) → GapModes) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) : Measurable (Function.uncurry (cosineAmplitude F w k)) := by
  unfold cosineAmplitude Function.uncurry
  refine Finset.measurable_fun_sum _ fun T _ => ?_
  exact (continuous_delayTransform h).measurable.comp
    (((measurable_signedFrequency F T k).comp measurable_fst).prodMk measurable_snd)

private theorem cosineAmplitude_bound {w : MarkedPoint m → ℂ} (h : JointTest w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin (m + 1) → GapModes) (k : ℝ) (n : Fin (m + 1) → ModeIndex)
      (x : Fin (m + 1) → Point), ‖cosineAmplitude F w k n x‖ ≤ C * signedWeight F k n := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h 3
  refine ⟨C, hC, fun F k n x => ?_⟩
  rw [cosineAmplitude, signedWeight, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => hb _ x)

/-- The cosine trace is the trace with the cosine amplitude. -/
theorem cosineTrace_eq {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    cosineTrace F w k =
      (1 / (2 * Real.pi) : ℂ) * amplitudeTrace F (cosineAmplitude F w k) := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay h 3
  obtain ⟨R, _, hR⟩ := h.exists_box
  have hA (T : Finset (Fin (m + 1))) : IsAmplitude F k C R
      (fun n x => delayTransform w (signedFrequency F T k n) x) := by
    refine ⟨?_, hC, fun n x => (hb _ x).trans ?_, fun n x hx => delayTransform_eq_zero hR _ hx⟩
    · exact (continuous_delayTransform h).measurable.comp
        (((measurable_signedFrequency F T k).comp measurable_fst).prodMk measurable_snd)
    · apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.single_le_sum (f := fun T : Finset (Fin (m + 1)) =>
        ∏ j, ((1 + signedFrequency F T k n j ^ 2) ^ 3)⁻¹)
        (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (Finset.mem_univ T)
  have h1 := amplitudeTrace_sum Finset.univ hF fun T _ => hA T
  change amplitudeTrace F (cosineAmplitude F w k) = _ at h1
  rw [h1, Finset.mul_sum, cosineTrace]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [signedTrace, amplitudeTrace, ← integral_const_mul]
  rfl

/-- The indicator of a cylinder is an indicator in the second variable. -/
theorem indicator_univ_prod {α β : Type*} (S : Set β) (f : α × β → ℂ) (p : α × β) :
    ((Set.univ : Set α) ×ˢ S).indicator f p = S.indicator (fun y => f (p.1, y)) p.2 := by
  by_cases h : p.2 ∈ S
  · rw [indicator_of_mem h, indicator_of_mem (mk_mem_prod (mem_univ _) h : (p.1, p.2) ∈ _)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h h'.2]

section OneGap

variable {C : Fin (m + 1) → Set Point} {D : Fin (m + 1) → Set Point}

/-- The amplitude with constant positions `c` on a product of measurable sets. -/
private def cellAmplitude (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (k : ℝ)
    (D : Fin (m + 1) → Set Point) (c : Fin (m + 1) → Point)
    (n : Fin (m + 1) → ModeIndex) (x : Fin (m + 1) → Point) : ℂ :=
  (Set.univ.pi D).indicator (fun _ => cosineAmplitude F w k n c) x

private theorem cell_integral (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (k : ℝ)
    (hD : ∀ i, MeasurableSet (D i)) (c : Fin (m + 1) → Point) (n : Fin (m + 1) → ModeIndex) :
    ∫ x, chainKernel F n x * cellAmplitude F w k D c n x =
      cosineAmplitude F w k n c * ∏ i, ∫ x in D i, chainFactor F n i x := by
  have h (x : Fin (m + 1) → Point) : chainKernel F n x * cellAmplitude F w k D c n x =
      cosineAmplitude F w k n c * ∏ i, (D i).indicator (chainFactor F n i) (x i) := by
    rw [cellAmplitude, chainKernel_eq]
    by_cases hx : x ∈ Set.univ.pi D
    · rw [indicator_of_mem hx, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx, mul_zero]
      have : ∃ i, x i ∉ D i := by simpa [Set.mem_pi] using hx
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero]
  simp only [h]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun i => (D i).indicator (chainFactor F n i))]
  congr 1
  exact Finset.prod_congr rfl fun i _ => integral_indicator (hD i)

private theorem coefficient_measurable (H : GapModes) {u : Point → ℂ} (hu : Measurable u) :
    StronglyMeasurable (H.coefficient u) := by
  apply StronglyMeasurable.integral_prod_right (f := fun a y => conj (H.mode a y) * u y)
  exact ((Complex.continuous_conj.measurable.comp H.measurable_mode).mul
    (hu.comp measurable_snd)).stronglyMeasurable

private theorem coefficient_integrable {H : GapModes} (hH : H.Regular) {u v : Point → ℂ}
    (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hus : ∃ R, Function.support u ⊆ Metric.closedBall 0 R)
    (hvs : ∃ R, Function.support v ⊆ Metric.closedBall 0 R) :
    Integrable (fun a => H.coefficient u a * conj (H.coefficient v a)) H.measure := by
  apply ((hH.bessel u hu hus).add (hH.bessel v hv hvs)).mono'
  · exact ((coefficient_measurable H hum).measurable.mul (Complex.continuous_conj.measurable.comp
      (coefficient_measurable H hvm).measurable)).aestronglyMeasurable
  · refine .of_forall fun a => ?_
    change ‖H.coefficient u a * conj (H.coefficient v a)‖ ≤
      ‖H.coefficient u a‖ ^ 2 + ‖H.coefficient v a‖ ^ 2
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖H.coefficient u a‖ - ‖H.coefficient v a‖),
      sq_nonneg (‖H.coefficient u a‖), sq_nonneg (‖H.coefficient v a‖)]

/-- The time factor of all gaps except one. -/
private def otherTime (F : Fin (m + 1) → GapModes) (w : MarkedPoint m → ℂ) (k : ℝ)
    (n : Fin (m + 1) → ModeIndex) (c : Fin (m + 1) → Point) (j : Fin (m + 1))
    (s : Fin (m + 1) → ℝ) : ℂ :=
  w (c, s) * (Complex.exp (Complex.I * ((k * s j : ℝ) : ℂ)) * 2 *
    ∏ i ∈ Finset.univ.erase j, (Complex.exp (Complex.I * ((k * s i : ℝ) : ℂ)) *
      (2 * (Real.cos ((F i).frequency (n i) * s i) : ℂ))))

private theorem otherTime_integrable (F : Fin (m + 1) → GapModes) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) (n : Fin (m + 1) → ModeIndex) (c : Fin (m + 1) → Point)
    (j : Fin (m + 1)) : Integrable (otherTime F w k n c j) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold otherTime
    exact (h.1.continuous.comp (by fun_prop)).mul (by fun_prop)
  · exact HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun s hs => by
      rw [otherTime, weight_eq_zero hs, zero_mul]

private theorem amplitude_update (F : Fin (m + 1) → GapModes) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) (n : Fin (m + 1) → ModeIndex) (c : Fin (m + 1) → Point)
    (j : Fin (m + 1)) (H : GapModes) (a : ModeIndex) :
    cosineAmplitude (Function.update F j H) w k (Function.update n j a) c =
      ∫ s, otherTime F w k n c j s * (Real.cos (H.frequency a * s j) : ℂ) := by
  rw [cosineAmplitude_eq _ h]
  congr 1
  funext s
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), otherTime]
  simp only [Function.update_self]
  have he : ∏ i ∈ Finset.univ.erase j, (Complex.exp (Complex.I * ((k * s i : ℝ) : ℂ)) *
      (2 * (Real.cos ((Function.update F j H i).frequency (Function.update n j a i) * s i) : ℂ))) =
      ∏ i ∈ Finset.univ.erase j, (Complex.exp (Complex.I * ((k * s i : ℝ) : ℂ)) *
        (2 * (Real.cos ((F i).frequency (n i) * s i) : ℂ))) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [he]
  ring

private theorem add_one_ne (hm : 1 ≤ m) (j : Fin (m + 1)) : j + 1 ≠ j := by
  intro h
  have h1 : (1 : Fin (m + 1)) = 0 := by simpa using h
  rw [Fin.one_eq_zero_iff] at h1
  omega

private theorem sub_one_ne (hm : 1 ≤ m) (j : Fin (m + 1)) : j - 1 ≠ j := by
  intro h
  have h2 : j - 1 + 1 = j := sub_add_cancel j 1
  rw [h] at h2
  exact add_one_ne hm j h2

private theorem factors_update (hm : 1 ≤ m) (F : Fin (m + 1) → GapModes)
    (hD : ∀ i, MeasurableSet (D i)) (n : Fin (m + 1) → ModeIndex) (j : Fin (m + 1))
    (H : GapModes) (a : ModeIndex) :
    ∏ i, ∫ x in D i, chainFactor (Function.update F j H) (Function.update n j a) i x =
      H.coefficient ((D j).indicator ((F (j - 1)).mode (n (j - 1)))) a *
        conj (H.coefficient ((D (j + 1)).indicator ((F (j + 1)).mode (n (j + 1)))) a) *
        ∏ i ∈ (Finset.univ.erase j).erase (j + 1), ∫ x in D i, chainFactor F n i x := by
  have h1 := add_one_ne hm j
  have h2 := sub_one_ne hm j
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ (j + 1)⟩), ← mul_assoc]
  congr 1
  · congr 1
    · rw [GapModes.coefficient, ← integral_indicator (hD j)]
      congr 1
      funext x
      by_cases hx : x ∈ D j
      · rw [indicator_of_mem hx, indicator_of_mem hx, chainFactor, Function.update_self,
          Function.update_self, Function.update_of_ne h2, Function.update_of_ne h2, mul_comm]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    · rw [GapModes.coefficient, ← integral_conj, ← integral_indicator (hD (j + 1))]
      congr 1
      funext x
      by_cases hx : x ∈ D (j + 1)
      · rw [indicator_of_mem hx, indicator_of_mem hx, chainFactor, add_sub_cancel_right,
          Function.update_self, Function.update_self, Function.update_of_ne h1,
          Function.update_of_ne h1, map_mul, Complex.conj_conj]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, map_zero]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 : i ≠ j + 1 := Finset.ne_of_mem_erase hi
    have hi2 : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hi3 : i - 1 ≠ j := fun h => hi1 (by rw [← h, sub_add_cancel])
    simp only [chainFactor, Function.update_of_ne hi2, Function.update_of_ne hi3]

private theorem indicator_memLp {F : GapModes} (hF : F.Regular) (a : ModeIndex) {S : Set Point}
    (hS : MeasurableSet S) {R : ℝ} (hSR : S ⊆ Metric.closedBall 0 R) :
    MemLp (S.indicator (F.mode a)) 2 volume :=
  (memLp_indicator_iff_restrict hS).mpr
    ((hF.memLp a R).mono_measure (Measure.restrict_mono hSR le_rfl))

/-- The integral over the modes of one gap depends only on the wave cosine of that gap. -/
private theorem gap_integral (hm : 1 ≤ m) {F : Fin (m + 1) → GapModes}
    (hF : ∀ j, (F j).Regular) {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ)
    (hD : ∀ i, MeasurableSet (D i)) {R : ℝ} (hDR : ∀ i, D i ⊆ Metric.closedBall 0 R)
    (c : Fin (m + 1) → Point) (n : Fin (m + 1) → ModeIndex) (j : Fin (m + 1))
    {H : GapModes} (hH : H.Regular) :
    ∫ a, cosineAmplitude (Function.update F j H) w k (Function.update n j a) c *
        ∏ i, (∫ x in D i, chainFactor (Function.update F j H) (Function.update n j a) i x)
        ∂H.measure =
      (∫ s, otherTime F w k n c j s * H.cosinePairing (s j)
        ((D j).indicator ((F (j - 1)).mode (n (j - 1))))
        ((D (j + 1)).indicator ((F (j + 1)).mode (n (j + 1))))) *
        ∏ i ∈ (Finset.univ.erase j).erase (j + 1), ∫ x in D i, chainFactor F n i x := by
  set u := (D j).indicator ((F (j - 1)).mode (n (j - 1))) with hu
  set v := (D (j + 1)).indicator ((F (j + 1)).mode (n (j + 1))) with hv
  set E := ∏ i ∈ (Finset.univ.erase j).erase (j + 1), ∫ x in D i, chainFactor F n i x with hE
  have hi : Integrable (fun a => H.coefficient u a * conj (H.coefficient v a)) H.measure :=
    coefficient_integrable hH (((F (j - 1)).measurable_apply _).indicator (hD j))
      (((F (j + 1)).measurable_apply _).indicator (hD (j + 1)))
      (indicator_memLp (hF _) _ (hD j) (hDR j)) (indicator_memLp (hF _) _ (hD _) (hDR _))
      ⟨R, (support_indicator_subset).trans (hDR j)⟩
      ⟨R, (support_indicator_subset).trans (hDR (j + 1))⟩
  have hW := otherTime_integrable F h k n c j
  have hprod : Integrable (Function.uncurry fun (a : ModeIndex) (s : Fin (m + 1) → ℝ) =>
      otherTime F w k n c j s * ((Real.cos (H.frequency a * s j) : ℂ) *
        (H.coefficient u a * conj (H.coefficient v a)))) (H.measure.prod volume) := by
    have h1 := (hi.mul_prod hW).mul_bdd (c := 1)
      (g := fun p : ModeIndex × (Fin (m + 1) → ℝ) => (Real.cos (H.frequency p.1 * p.2 j) : ℂ))
      (by
        apply Measurable.aestronglyMeasurable
        exact Complex.measurable_ofReal.comp (Real.measurable_cos.comp
          ((H.measurable_frequency.comp measurable_fst).mul
            ((measurable_pi_apply j).comp measurable_snd))))
      (.of_forall fun p => by
        rw [Complex.norm_real]
        exact Real.abs_cos_le_one _)
    refine h1.congr (.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  calc
    _ = ∫ a, (∫ s, otherTime F w k n c j s * ((Real.cos (H.frequency a * s j) : ℂ) *
        (H.coefficient u a * conj (H.coefficient v a)))) * E ∂H.measure := by
      congr 1
      funext a
      rw [amplitude_update F h, factors_update hm F hD, ← mul_assoc, ← integral_mul_const]
      congr 2
      funext s
      ring
    _ = (∫ s, ∫ a, otherTime F w k n c j s * ((Real.cos (H.frequency a * s j) : ℂ) *
        (H.coefficient u a * conj (H.coefficient v a))) ∂H.measure) * E := by
      rw [integral_mul_const, integral_integral_swap hprod]
    _ = _ := by
      congr 2
      funext s
      rw [integral_const_mul]
      rfl

private theorem update_regular {F : Fin (m + 1) → GapModes} (hF : ∀ j, (F j).Regular)
    (j : Fin (m + 1)) {G : GapModes} (hG : G.Regular) (i : Fin (m + 1)) :
    (Function.update F j G i).Regular := by
  by_cases h : i = j
  · subst h
    simpa using hG
  · simpa [h] using hF i

private theorem cell_isAmplitude (F : Fin (m + 1) → GapModes) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ (n : Fin (m + 1) → ModeIndex) (x : Fin (m + 1) → Point),
      ‖cosineAmplitude F w k n x‖ ≤ C₀ * signedWeight F k n)
    (hD : ∀ i, MeasurableSet (D i)) {R : ℝ} (hDR : ∀ i, D i ⊆ Metric.closedBall 0 R)
    (c : Fin (m + 1) → Point) : IsAmplitude F k C₀ R (cellAmplitude F w k D c) := by
  refine ⟨?_, hC₀, fun n x => ?_, fun n x hx => ?_⟩
  · have h1 : Function.uncurry (cellAmplitude F w k D c) =
        ((Set.univ : Set (Fin (m + 1) → ModeIndex)) ×ˢ Set.univ.pi D).indicator
          (fun p => cosineAmplitude F w k p.1 c) := by
      funext p
      rw [indicator_univ_prod]
      rfl
    rw [h1]
    exact ((measurable_cosineAmplitude F h k).comp (measurable_id.prodMk measurable_const)
      |>.comp measurable_fst).indicator (MeasurableSet.univ.prod (MeasurableSet.univ_pi hD))
  · exact (norm_indicator_le_norm_self _ _).trans (hb n c)
  · exact indicator_of_notMem (fun h : x ∈ Set.univ.pi D => hx fun i hi => hDR i (h i hi)) _

/-- Exchange of one gap for one cell of positions. -/
private theorem cell_exchange (hm : 1 ≤ m) {F : Fin (m + 1) → GapModes}
    (hF : ∀ j, (F j).Regular) {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ)
    (j : Fin (m + 1)) {G : GapModes} (hG : G.Regular) {S : Set Point} {r : ℝ}
    (hsame : SameWaves (F j) G S r) (hr : ∀ z : MarkedPoint m, w z ≠ 0 → z.2 j ∈ Icc 0 r)
    (hD : ∀ i, MeasurableSet (D i)) (hDS : D j ⊆ S) {R : ℝ}
    (hDR : ∀ i, D i ⊆ Metric.closedBall 0 R) (c : Fin (m + 1) → Point) :
    amplitudeTrace F (cellAmplitude F w k D c) =
      amplitudeTrace (Function.update F j G)
        (cellAmplitude (Function.update F j G) w k D c) := by
  obtain ⟨C₀, hC₀, hb⟩ := cosineAmplitude_bound h
  have hsplit (H : GapModes) (hH : H.Regular) :
      amplitudeTrace (Function.update F j H) (cellAmplitude (Function.update F j H) w k D c) =
        ∫ q : Fin m → ModeIndex, ((∫ s, otherTime F w k (j.insertNth default q) c j s *
          H.cosinePairing (s j)
            ((D j).indicator ((F (j - 1)).mode ((j.insertNth default q :
              Fin (m + 1) → ModeIndex) (j - 1))))
            ((D (j + 1)).indicator ((F (j + 1)).mode ((j.insertNth default q :
              Fin (m + 1) → ModeIndex) (j + 1))))) *
          ∏ i ∈ (Finset.univ.erase j).erase (j + 1),
            ∫ x in D i, chainFactor F (j.insertNth default q) i x)
          ∂Measure.pi fun i => (F (j.succAbove i)).measure := by
    have hreg := update_regular hF j hH
    have hint := (cell_isAmplitude (Function.update F j H) h k hC₀ (hb _ k) hD hDR
      c).integrable hreg
    have hpres := (measurePreserving_piFinSuccAbove
      (fun i => (Function.update F j H i).measure) j).symm
    have hmeas : (fun i => (Function.update F j H (j.succAbove i)).measure) =
        fun i => (F (j.succAbove i)).measure := by
      funext i
      rw [Function.update_of_ne (Fin.succAbove_ne j i)]
    simp only [Function.update_self, hmeas] at hpres
    have hint2 := (hpres.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).mpr hint
    rw [amplitudeTrace, chainMeasure, ← hpres.integral_comp']
    refine (integral_prod_symm _ hint2).trans ?_
    congr 1
    funext q
    rw [← gap_integral hm hF h k hD hDR c _ j hH]
    congr 1
    funext a
    have hn : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ModeIndex) j).symm (a, q) =
        Function.update (j.insertNth default q : Fin (m + 1) → ModeIndex) j a := by
      rw [Fin.update_insertNth]
      rfl
    simp only [Function.comp]
    rw [hn, cell_integral _ w k hD c]
  have h1 := hsplit (F j) (hF j)
  rw [Function.update_eq_self] at h1
  rw [h1, hsplit G hG]
  congr 1
  funext q
  congr 2
  funext s
  by_cases hs : w (c, s) = 0
  · simp only [otherTime, hs, zero_mul]
  · congr 1
    exact hsame (s j) (hr _ hs) _ _ (indicator_memLp (hF _) _ (hD j) (hDR j))
      (indicator_memLp (hF _) _ (hD _) (hDR _)) (support_indicator_subset.trans hDS)
      ⟨R, support_indicator_subset.trans (hDR (j + 1))⟩

/-- Exchange of the model in one gap leaves the cosine trace unchanged. -/
theorem cosineTrace_update (hm : 1 ≤ m) {F : Fin (m + 1) → GapModes}
    (hF : ∀ j, (F j).Regular) {w : MarkedPoint m → ℂ} (h : JointTest w)
    (hC : ∀ i, IsCompact (C i)) (hw : ∀ z : MarkedPoint m, w z ≠ 0 → ∀ i, z.1 i ∈ C i)
    (j : Fin (m + 1)) {G : GapModes} (hG : G.Regular) {r : ℝ}
    (hsame : SameWaves (F j) G (C j) r)
    (hr : ∀ z : MarkedPoint m, w z ≠ 0 → z.2 j ∈ Icc 0 r) (k : ℝ) :
    cosineTrace (Function.update F j G) w k = cosineTrace F w k := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i, C i ⊆ Metric.closedBall 0 R := by
    choose ρ hρ using fun i => (hC i).isBounded.subset_closedBall (0 : Point)
    refine ⟨∑ i, |ρ i|, fun i => (hρ i).trans (Metric.closedBall_subset_closedBall ?_)⟩
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |ρ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨C₀, hC₀, hb⟩ := cosineAmplitude_bound h
  let q : ℕ → SimpleFunc Point Point := SimpleFunc.nearestPt (TopologicalSpace.denseSeq Point)
  have hq (x : Point) : Tendsto (fun N => q N x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_nearestPt (TopologicalSpace.denseRange_denseSeq Point x)
  let box : Set (Fin (m + 1) → Point) := Set.univ.pi C
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun i => (hC i).measurableSet
  let A (H : Fin (m + 1) → GapModes) (N : ℕ) (n : Fin (m + 1) → ModeIndex)
      (x : Fin (m + 1) → Point) : ℂ :=
    box.indicator (fun x => cosineAmplitude H w k n fun i => q N (x i)) x
  have hA (H : Fin (m + 1) → GapModes) (N : ℕ) : IsAmplitude H k C₀ R (A H N) := by
    refine ⟨?_, hC₀, fun n x => (norm_indicator_le_norm_self _ _).trans (hb H k n _), ?_⟩
    · have h1 : Function.uncurry (A H N) =
          ((Set.univ : Set (Fin (m + 1) → ModeIndex)) ×ˢ box).indicator
            (fun p => cosineAmplitude H w k p.1 fun i => q N (p.2 i)) := by
        funext p
        rw [indicator_univ_prod]
        rfl
      rw [h1]
      refine Measurable.indicator ?_ (MeasurableSet.univ.prod hboxm)
      exact (measurable_cosineAmplitude H h k).comp (measurable_fst.prodMk
        (measurable_pi_lambda _ fun i =>
          (q N).measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
    · exact fun n x hx =>
        indicator_of_notMem (fun h : x ∈ box => hx fun i hi => hR i (h i hi)) _
  have hlim (H : Fin (m + 1) → GapModes) (n : Fin (m + 1) → ModeIndex)
      (x : Fin (m + 1) → Point) :
      Tendsto (fun N => A H N n x) atTop (𝓝 (cosineAmplitude H w k n x)) := by
    by_cases hx : x ∈ box
    · simp only [A, indicator_of_mem hx]
      have hc : Continuous (cosineAmplitude H w k n) := by
        unfold cosineAmplitude
        exact continuous_finsetSum _ fun T _ =>
          (continuous_delayTransform h).comp (continuous_const.prodMk continuous_id)
      exact (hc.tendsto x).comp (tendsto_pi_nhds.mpr fun i => hq (x i))
    · simp only [A, indicator_of_notMem hx]
      have h0 : cosineAmplitude H w k n x = 0 := by
        refine Finset.sum_eq_zero fun T _ => ?_
        have hz (s) : w (x, s) = 0 := by
          by_contra h
          exact hx fun i _ => hw _ h i
        simp [delayTransform, hz]
      rw [h0]
      exact tendsto_const_nhds
  let D (N : ℕ) (c : Fin (m + 1) → Point) (i : Fin (m + 1)) : Set Point := C i ∩ q N ⁻¹' {c i}
  have hD (N c i) : MeasurableSet (D N c i) :=
    (hC i).measurableSet.inter ((q N).measurableSet_preimage _)
  have hDR (N c i) : D N c i ⊆ Metric.closedBall 0 R := inter_subset_left.trans (hR i)
  have hcells (H : Fin (m + 1) → GapModes) (N : ℕ) : A H N = fun n x =>
      ∑ c ∈ Fintype.piFinset fun _ : Fin (m + 1) => (q N).range,
        cellAmplitude H w k (D N c) c n x := by
    funext n x
    rw [Finset.sum_eq_single fun i => q N (x i)]
    · simp only [A, cellAmplitude]
      by_cases hx : x ∈ box
      · rw [indicator_of_mem hx, indicator_of_mem]
        exact fun i hi => ⟨hx i hi, rfl⟩
      · rw [indicator_of_notMem hx, indicator_of_notMem]
        exact fun h => hx fun i hi => (h i hi).1
    · intro c _ hc
      apply indicator_of_notMem
      exact fun h => hc (funext fun i => ((h i (mem_univ i)).2).symm)
    · intro hc
      exact absurd (Fintype.mem_piFinset.mpr fun i => (q N).mem_range_self (x i)) hc
  have hreg := update_regular hF j hG
  have heq (N : ℕ) : amplitudeTrace F (A F N) =
      amplitudeTrace (Function.update F j G) (A (Function.update F j G) N) := by
    rw [hcells, hcells,
      amplitudeTrace_sum _ hF fun c _ => cell_isAmplitude F h k hC₀ (hb F k) (hD N c) (hDR N c) c,
      amplitudeTrace_sum _ hreg fun c _ =>
        cell_isAmplitude _ h k hC₀ (hb _ k) (hD N c) (hDR N c) c]
    exact Finset.sum_congr rfl fun c _ => cell_exchange hm hF h k j hG hsame hr (hD N c)
      inter_subset_left (hDR N c) c
  have h1 := tendsto_amplitudeTrace hF (hA F) (hlim F)
  have h2 := tendsto_amplitudeTrace hreg (hA (Function.update F j G))
    (hlim (Function.update F j G))
  rw [cosineTrace_eq hF h, cosineTrace_eq hreg h,
    tendsto_nhds_unique h1 (h2.congr fun N => (heq N).symm)]

end OneGap

/-- Two chains whose wave cosines agree gap by gap have the same cosine trace. -/
theorem cosineTrace_congr (hm : 1 ≤ m) {F G : Fin (m + 1) → GapModes}
    (hF : ∀ j, (F j).Regular) (hG : ∀ j, (G j).Regular) {w : MarkedPoint m → ℂ}
    (h : JointTest w) {C : Fin (m + 1) → Set Point} (hC : ∀ i, IsCompact (C i))
    {r : Fin (m + 1) → ℝ}
    (hw : ∀ z : MarkedPoint m, w z ≠ 0 → ∀ i, z.1 i ∈ C i ∧ z.2 i ∈ Icc 0 (r i))
    (hsame : ∀ j, SameWaves (F j) (G j) (C j) (r j)) (k : ℝ) :
    cosineTrace F w k = cosineTrace G w k := by
  classical
  have key (T : Finset (Fin (m + 1))) : cosineTrace (T.piecewise G F) w k = cosineTrace F w k := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert j T hj ih =>
      rw [Finset.piecewise_insert, ← ih]
      refine cosineTrace_update hm (fun i => ?_) h hC (fun z hz i => (hw z hz i).1) j (hG j) ?_
        (fun z hz => (hw z hz j).2) k
      · by_cases hi : i ∈ T
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
          exact hG i
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
          exact hF i
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
        exact hsame j
  rw [← key Finset.univ, Finset.piecewise_univ]

/-- The half-wave traces of two chains whose wave cosines agree gap by gap differ by a
rapidly decaying function. -/
theorem rapidDecay_chain_sub_chain (hm : 1 ≤ m) {F G : Fin (m + 1) → GapModes}
    (hF : ∀ j, (F j).Regular) (hG : ∀ j, (G j).Regular) {w : MarkedPoint m → ℂ}
    (h : JointTest w) {C : Fin (m + 1) → Set Point} (hC : ∀ i, IsCompact (C i))
    {r : Fin (m + 1) → ℝ}
    (hw : ∀ z : MarkedPoint m, w z ≠ 0 → ∀ i, z.1 i ∈ C i ∧ z.2 i ∈ Icc 0 (r i))
    (hsame : ∀ j, SameWaves (F j) (G j) (C j) (r j)) :
    RapidDecay fun k => chainTrace F w k - chainTrace G w k := by
  intro N
  obtain ⟨a, ha⟩ := rapidDecay_cosine_sub_chain hF h N
  obtain ⟨b, hb⟩ := rapidDecay_cosine_sub_chain hG h N
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with k h1 h2
  have he : chainTrace F w k - chainTrace G w k = (cosineTrace G w k - chainTrace G w k) -
      (cosineTrace F w k - chainTrace F w k) := by
    rw [cosineTrace_congr hm hF hG h hC hw hsame k]
    ring
  rw [he, add_div, add_comm]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

end HearingTetrahedra.Wave.PeriodicTrace
