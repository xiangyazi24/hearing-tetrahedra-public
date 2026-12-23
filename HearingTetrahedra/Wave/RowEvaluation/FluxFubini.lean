import HearingTetrahedra.Wave.RowEvaluation.FluxKernel
import HearingTetrahedra.Wave.RowEvaluation.FluxPhase

/-!
# The amplitude of the two marks at a section

The two marks at a section contribute a transverse integral against an aperture, a longitudinal
integral, and an integral over the displacement of the marks. The order of the integrals is
exchanged so that the transverse frequency can be matched first. The longitudinal integral of
the increase of a step function by a shift is the shift.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]

/-- The integral of the difference of a step function and its shift. The cutoff `l` is one where
the difference does not vanish. -/
theorem integral_step_sub {f : ℝ → ℝ} (hf : Continuous f) {r₁ ρ : ℝ} (h0 : ∀ z ≤ -r₁, f z = 0)
    (h1 : ∀ z, r₁ ≤ z → f z = 1) {l : ℝ → ℂ} (hl : ∀ z, |z| ≤ r₁ + ρ → l z = 1) {c : ℝ}
    (hc : |c| ≤ ρ) : ∫ z, l z * ((f z - f (z + c) : ℝ) : ℂ) = ((-c : ℝ) : ℂ) := by
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  let M := |r₁| + ρ
  have hr := neg_abs_le r₁
  have hr' := le_abs_self r₁
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) ((abs_nonneg c).trans hc)
  have hz : ∀ z ∉ Ioc (-M) M, f z - f (z + c) = 0 := by
    intro z hz
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
    rcases hz with hz | hz
    · rw [h0 z (by simp only [M] at hz; linarith), h0 (z + c) (by simp only [M] at hz; linarith),
        sub_zero]
    · rw [h1 z (by simp only [M] at hz; linarith), h1 (z + c) (by simp only [M] at hz; linarith),
        sub_self]
  have hlf : ∀ z, l z * ((f z - f (z + c) : ℝ) : ℂ) = ((f z - f (z + c) : ℝ) : ℂ) := by
    intro z
    by_cases h : |z| ≤ r₁ + ρ
    · rw [hl z h, one_mul]
    · rcases lt_abs.mp (not_le.mp h) with h | h
      · rw [h1 z (by linarith), h1 (z + c) (by linarith), sub_self, Complex.ofReal_zero, mul_zero]
      · rw [h0 z (by linarith), h0 (z + c) (by linarith), sub_self, Complex.ofReal_zero, mul_zero]
  simp only [hlf]
  rw [integral_complex_ofReal]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hi' : IntervalIntegrable (fun z => f (z + c)) volume (-M) M :=
    (hf.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi _ _) hi', intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
  have e1 : ∫ z in (-M)..(-M + c), f z = 0 := by
    refine (intervalIntegral.integral_congr fun z hz => ?_).trans intervalIntegral.integral_zero
    refine h0 z (hz.2.trans (max_le ?_ ?_)) <;> simp only [M] <;> linarith
  have e2 : ∫ z in M..(M + c), f z = c := by
    refine (intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun z hz => ?_).trans (by simp)
    refine h1 z ((le_min ?_ ?_).trans hz.1) <;> simp only [M] <;> linarith
  rw [e1, e2, zero_sub]

/-- The amplitude of the two marks: `a` and `l` are the transverse and the longitudinal aperture,
`C` is the aperture of the displacement, and `f` is the step function along the direction `p`. -/
def cutAmplitude (a : W → ℂ) (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ)
    (ζ : W × ℝ → ℝ) (ν : W × ℝ → V) (s k : ℝ) (x : W × ℝ) : ℂ :=
  ∫ y, a y * (wave k ⟪y, x.1⟫ * ∫ z, wave k (z * ζ x) * (l z * ∫ r, C r *
    ((f z - f (z + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b (ν x) s k r))

/-- The amplitude of the variables other than the transverse position. -/
def markAmplitude (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ)
    (t : ℝ × (V × V)) : ℂ :=
  l t.1 * (C t.2.1 * ((f t.1 - f (t.1 + ⟪t.2.1, p⟫) : ℝ) : ℂ) * b t.2.2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The amplitude is smooth. -/
theorem contDiff_markAmplitude {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) {C : V → ℂ}
    (hC : ContDiff ℝ ∞ C) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : V) {b : V → ℂ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (markAmplitude l C f p b) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ × (V × V) => t.1 + ⟪t.2.1, p⟫ :=
    contDiff_fst.add (ContDiff.inner ℝ (by fun_prop) contDiff_const)
  exact (hl.comp contDiff_fst).mul (((hC.comp (by fun_prop)).mul (Complex.ofRealCLM.contDiff.comp
    ((hf.comp contDiff_fst).sub (hf.comp h1)))).mul (hb.comp (by fun_prop)))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The support of the amplitude. -/
theorem tsupport_markAmplitude (l : ℝ → ℂ) (C : V → ℂ) (f : ℝ → ℝ) (p : V) (b : V → ℂ) :
    tsupport (markAmplitude l C f p b) ⊆ tsupport l ×ˢ (tsupport C ×ˢ tsupport b) := by
  refine closure_minimal (fun t ht => ⟨?_, ?_, ?_⟩)
    ((isClosed_tsupport l).prod ((isClosed_tsupport C).prod (isClosed_tsupport b)))
  · exact subset_tsupport l fun h => ht (by simp [markAmplitude, h])
  · exact subset_tsupport C fun h => ht (by simp [markAmplitude, h])
  · exact subset_tsupport b fun h => ht (by simp [markAmplitude, h])

/-- The joint integral over the longitudinal position, the displacement and the relative
frequency as an iterated integral. -/
theorem integral_markAmplitude {l : ℝ → ℂ} (hl : Continuous l) (hlc : HasCompactSupport l)
    {C : V → ℂ} (hC : Continuous C) (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f)
    (p : V) {b : V → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) (ν : V) (ζ s k : ℝ) :
    Integrable (fun t : ℝ × (V × V) => wave k (t.1 * ζ) * (wave k (⟪t.2.1, t.2.2⟫ +
      -(s * ‖ν - t.2.2‖)) * markAmplitude l C f p b t)) ∧
    ∫ t : ℝ × (V × V), wave k (t.1 * ζ) * (wave k (⟪t.2.1, t.2.2⟫ + -(s * ‖ν - t.2.2‖)) *
      markAmplitude l C f p b t) = ∫ z, wave k (z * ζ) * (l z * ∫ r, C r *
        ((f z - f (z + ⟪r, p⟫) : ℝ) : ℂ) * shortKernel b ν s k r) := by
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  have hin : Continuous fun t : V × V => ⟪t.1, t.2⟫ + -(s * ‖ν - t.2‖) :=
    (continuous_fst.inner continuous_snd).add (by fun_prop)
  have hstep : Continuous fun t : ℝ × V => f t.1 - f (t.1 + ⟪t.2, p⟫) :=
    (hf.comp continuous_fst).sub (hf.comp (continuous_fst.add
      (continuous_snd.inner continuous_const)))
  let g : ℝ × (V × V) → ℂ := fun t => wave k (t.1 * ζ) * (wave k (⟪t.2.1, t.2.2⟫ +
    -(s * ‖ν - t.2.2‖)) * markAmplitude l C f p b t)
  have hm : Continuous (markAmplitude l C f p b) := (hl.comp continuous_fst).mul
    (((hC.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp (hstep.comp
      (by fun_prop : Continuous fun t : ℝ × (V × V) => (t.1, t.2.1))))).mul
        (hb.comp (by fun_prop)))
  have hg : Continuous g := (hw.comp (by fun_prop)).mul
    ((hw.comp (hin.comp continuous_snd)).mul hm)
  have hgc : HasCompactSupport g := by
    have h1 : HasCompactSupport (markAmplitude l C f p b) :=
      (hlc.isCompact.prod (hCc.isCompact.prod hbc.isCompact)).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_markAmplitude l C f p b)
    exact h1.mul_left.mul_left
  have hi : Integrable g ((volume : Measure ℝ).prod (volume : Measure (V × V))) :=
    hg.integrable_of_hasCompactSupport hgc
  refine ⟨hi, (integral_prod g hi).trans (integral_congr_ae (ae_of_all _ fun z => ?_))⟩
  let g₂ : V × V → ℂ := fun t => C t.1 * ((f z - f (z + ⟪t.1, p⟫) : ℝ) : ℂ) *
    (wave k (⟪t.1, t.2⟫ + -(s * ‖ν - t.2‖)) * b t.2)
  have hg₂ : Continuous g₂ := ((hC.comp continuous_fst).mul (Complex.continuous_ofReal.comp
    (hstep.comp (by fun_prop : Continuous fun t : V × V => (z, t.1))))).mul
      ((hw.comp hin).mul (hb.comp continuous_snd))
  have hg₂c : HasCompactSupport g₂ := by
    refine HasCompactSupport.intro (hCc.isCompact.prod hbc.isCompact) fun t ht => ?_
    by_cases h1 : t.1 ∈ tsupport C
    · have h2 : t.2 ∉ tsupport b := fun h2 => ht ⟨h1, h2⟩
      simp [g₂, image_eq_zero_of_notMem_tsupport h2]
    · simp [g₂, image_eq_zero_of_notMem_tsupport h1]
  have hi₂ : Integrable g₂ ((volume : Measure V).prod volume) :=
    hg₂.integrable_of_hasCompactSupport hg₂c
  have h3 : ∫ t : V × V, g₂ t = ∫ r, C r * ((f z - f (z + ⟪r, p⟫) : ℝ) : ℂ) *
      shortKernel b ν s k r := by
    refine (integral_prod g₂ hi₂).trans (integral_congr_ae (ae_of_all _ fun r => ?_))
    simp only [g₂, integral_const_mul, shortKernel]
  beta_reduce
  rw [← h3, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [g, g₂, markAmplitude]
  ring

/-- A coordinate slice of a continuous function with compact support. -/
theorem slice_continuous_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {g : Y → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) {j : X → Y}
    (hj : Continuous j) {j' : Y → X} (hj' : Continuous j') (h : ∀ x, j' (j x) = x) :
    Continuous (fun x => g (j x)) ∧ HasCompactSupport fun x => g (j x) := by
  refine ⟨hg.comp hj, HasCompactSupport.intro (hc.isCompact.image hj') fun x hx => ?_⟩
  by_contra h0
  exact hx ⟨j x, subset_tsupport g h0, h x⟩

/-- Exchange of the order of integration. -/
theorem integral_reorder {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasureSpace T] [BorelSpace T] [SFinite (volume : Measure T)]
    [IsFiniteMeasureOnCompacts (volume : Measure T)] {g : (W × ℝ) × (W × T) → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∫ x : W × ℝ, ∫ y : W, ∫ t : T, g (x, (y, t)) =
      ∫ q : ℝ × T, ∫ y : W, ∫ w : W, g ((w, q.1), (y, q.2)) := by
  have hF : Integrable (fun x : W × ℝ => ∫ y : W, ∫ t : T, g (x, (y, t)))
      ((volume : Measure W).prod volume) := by
    have h1 : Integrable g ((volume : Measure (W × ℝ)).prod (volume : Measure (W × T))) :=
      hg.integrable_of_hasCompactSupport hc
    refine h1.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    obtain ⟨a1, a2⟩ := slice_continuous_compact hg hc (j := fun b : W × T => (x, b)) (by fun_prop)
      (j' := Prod.snd) continuous_snd fun _ => rfl
    have h2 : Integrable (fun b : W × T => g (x, b)) ((volume : Measure W).prod volume) :=
      a1.integrable_of_hasCompactSupport a2
    exact integral_prod _ h2
  have hG : Integrable (fun q : ℝ × T => ∫ y : W, ∫ w : W, g ((w, q.1), (y, q.2)))
      ((volume : Measure ℝ).prod volume) := by
    obtain ⟨a1, a2⟩ := slice_continuous_compact hg hc
      (j := fun b : (ℝ × T) × (W × W) => ((b.2.2, b.1.1), (b.2.1, b.1.2)))
      (by fun_prop) (j' := fun c => ((c.1.2, c.2.2), (c.2.1, c.1.1))) (by fun_prop) fun _ => rfl
    have h1 : Integrable (fun b : (ℝ × T) × (W × W) => g ((b.2.2, b.1.1), (b.2.1, b.1.2)))
        ((volume : Measure (ℝ × T)).prod (volume : Measure (W × W))) :=
      a1.integrable_of_hasCompactSupport a2
    refine h1.integral_prod_left.congr (ae_of_all _ fun q => ?_)
    obtain ⟨b1, b2⟩ := slice_continuous_compact hg hc
      (j := fun b : W × W => ((b.2, q.1), (b.1, q.2))) (by fun_prop)
      (j' := fun c => (c.2.1, c.1.1)) (by fun_prop) fun _ => rfl
    have h2 : Integrable (fun b : W × W => g ((b.2, q.1), (b.1, q.2)))
        ((volume : Measure W).prod volume) := b1.integrable_of_hasCompactSupport b2
    exact integral_prod _ h2
  refine (integral_prod_symm _ hF).trans (Eq.trans ?_ (integral_prod _ hG).symm)
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  obtain ⟨a1, a2⟩ := slice_continuous_compact hg hc
    (j := fun b : W × (W × T) => ((b.1, u), b.2)) (by fun_prop)
    (j' := fun c => (c.1.1, c.2)) (by fun_prop) fun _ => rfl
  have h1 : Integrable (fun b : W × (W × T) => g ((b.1, u), b.2))
      ((volume : Measure W).prod (volume : Measure (W × T))) :=
    a1.integrable_of_hasCompactSupport a2
  have h2 : Integrable (fun b : W × T => ∫ w, g ((w, u), b)) ((volume : Measure W).prod volume) :=
    h1.integral_prod_right
  refine Eq.trans ?_ (integral_prod_symm _ h2)
  refine Eq.trans ?_ (integral_integral_swap (f := fun (w : W) (b : W × T) => g ((w, u), b)) h1)
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  obtain ⟨b1, b2⟩ := slice_continuous_compact hg hc
    (j := fun b : W × T => ((w, u), b)) (by fun_prop)
    (j' := Prod.snd) continuous_snd fun _ => rfl
  have h3 : Integrable (fun b : W × T => g ((w, u), b)) ((volume : Measure W).prod volume) :=
    b1.integrable_of_hasCompactSupport b2
  exact (integral_prod _ h3).symm

end HearingTetrahedra.Wave.RowEvaluation
