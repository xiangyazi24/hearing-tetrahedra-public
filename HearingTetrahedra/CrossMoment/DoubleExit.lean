import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Double exits in normal-distance coordinates
The two thresholds may arise from dependent path maxima and may be attained at different times. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace HearingTetrahedra.CrossMoment.DoubleExit

private abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
private def box (a b : ℝ) : Set (ℝ × ℝ) := Ioc 0 a ×ˢ Ioc 0 b
private def q (s c : ℝ) (p : ℝ × ℝ) : ℝ := p.1^2 + (s⁻¹*p.2 + c*p.1/s)^2
private def kernel (s c lam : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (-lam*q s c p)

def rectMass (s c lam a b : ℝ) : ℝ :=
  ∫ p in box a b, kernel s c lam p ∂plane

/-- The inward distances in this orthonormal frame are x and sy-cx. -/
def physical (s c lam a b : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..a, ∫ y in (c*x/s)..(s⁻¹*b+c*x/s), Real.exp (-lam*(x^2+y^2))

private lemma boxFinite (a b : ℝ) : IsFiniteMeasure (plane.restrict (box a b)) := by
  apply isFiniteMeasure_restrict.mpr
  simp only [plane,box,Measure.prod_prod,Real.volume_Ioc]
  finiteness

private lemma kernel_bound (s c : ℝ) {lam : ℝ} (h : 0 ≤ lam) (p : ℝ × ℝ) :
    ‖kernel s c lam p‖ ≤ 1 := by
  have hq : 0 ≤ q s c p := by unfold q; positivity
  unfold kernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hq)

private lemma kernel_cont (s c lam : ℝ) : Continuous (kernel s c lam) := by
  unfold kernel q
  fun_prop

private lemma kernel_int (s c a b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (kernel s c lam) (plane.restrict (box a b)) := by
  let := boxFinite a b
  exact (integrable_const (1:ℝ)).mono' (kernel_cont s c lam).aestronglyMeasurable
    (Eventually.of_forall (kernel_bound s c hlam))

private lemma box_area {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ _ in box a b, (1:ℝ) ∂plane) = a*b := by
  rw [setIntegral_const]
  simp [plane,box,measureReal_prod_prod,Real.volume_real_Ioc,ha,hb]

theorem physical_eq {s c lam a b : ℝ} (_hs : 0 < s) (hlam : 0 ≤ lam)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    physical s c lam a b = s⁻¹ * rectMass s c lam a b := by
  have hslice (x : ℝ) : (∫ y in (c*x/s)..(s⁻¹*b+c*x/s), Real.exp (-lam*(x^2+y^2))) =
      s⁻¹ * ∫ v in (0:ℝ)..b, kernel s c lam (x,v) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := b)
      (fun y : ℝ ↦ Real.exp (-lam*(x^2+y^2))) s⁻¹ (c*x/s)
    simpa only [kernel,q,smul_eq_mul,mul_zero,zero_add] using h.symm
  have hrect : rectMass s c lam a b =
      ∫ x in (0:ℝ)..a, ∫ v in (0:ℝ)..b, kernel s c lam (x,v) := by
    simp_rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb]
    exact setIntegral_prod _ (kernel_int s c a b hlam)
  unfold physical
  simp_rw [hslice]
  rw [intervalIntegral.integral_const_mul,hrect]

theorem rect_bounds (s c : ℝ) {lam a b : ℝ}
    (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ rectMass s c lam a b ∧ rectMass s c lam a b ≤ a*b := by
  let := boxFinite a b
  have hnn (p : ℝ × ℝ) : 0 ≤ kernel s c lam p := (Real.exp_pos _).le
  refine ⟨integral_nonneg hnn, ?_⟩
  rw [← box_area ha hb]
  apply integral_mono_of_nonneg (Eventually.of_forall hnn) (integrable_const 1)
  exact Eventually.of_forall fun p ↦ (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using kernel_bound s c hlam p)

theorem rect_tendsto (s c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun lam ↦ rectMass s c lam a b) (𝓝[>] 0) (𝓝 (a*b)) := by
  let := boxFinite a b
  rw [← box_area ha hb]
  unfold rectMass
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1:ℝ))
  · exact Eventually.of_forall fun lam ↦ (kernel_cont s c lam).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact Eventually.of_forall (kernel_bound s c (show 0 < lam from hlam).le)
  · exact integrable_const 1
  · apply Eventually.of_forall
    intro p
    have h : ContinuousAt (fun lam : ℝ ↦ Real.exp (-lam*q s c p)) 0 := by fun_prop
    have h' : Tendsto (fun lam : ℝ ↦ Real.exp (-lam*q s c p)) (𝓝[>] 0)
        (𝓝 (Real.exp (-0*q s c p))) := h.continuousWithinAt
    simpa only [kernel,neg_zero,zero_mul,Real.exp_zero] using h'

theorem measurable_rect {Ω : Type*} [MeasurableSpace Ω] (s c lam : ℝ)
    {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ rectMass s c lam (A ω) (B ω)) := by
  classical
  let E : Set (Ω × (ℝ × ℝ)) := {p | p.2 ∈ box (A p.1) (B p.1)}
  have hE : MeasurableSet E := by
    change MeasurableSet
      (({p : Ω × (ℝ × ℝ) | 0 < p.2.1} ∩ {p | p.2.1 ≤ A p.1}) ∩
       ({p | 0 < p.2.2} ∩ {p | p.2.2 ≤ B p.1}))
    exact ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst (hA.comp measurable_fst))).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd (hB.comp measurable_fst)))
  have h := (((kernel_cont s c lam).measurable.comp
    (measurable_snd : Measurable (@Prod.snd Ω (ℝ × ℝ)))).indicator hE).stronglyMeasurable
  have hmeas := (h.integral_prod_right' (ν := plane)).measurable
  convert hmeas using 1
  funext ω
  unfold rectMass
  have hbox : MeasurableSet (box (A ω) (B ω)) := measurableSet_Ioc.prod measurableSet_Ioc
  rw [← integral_indicator hbox]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ box (A ω) (B ω)
  · have hp' : (ω,p) ∈ E := hp
    simp [hp,hp']
  · have hp' : (ω,p) ∉ E := hp
    simp [hp,hp']

/-- The mixed first moment suffices even without separate fourth moments. -/
theorem expected_mass_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hb : ∀ᵐ ω ∂μ, 0 ≤ B ω)
    (hint : Integrable (fun ω ↦ A ω * B ω) μ) (s c : ℝ) :
    Tendsto (fun lam ↦ ∫ ω, rectMass s c lam (A ω) (B ω) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ω, A ω * B ω ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ A ω * B ω)
  · exact Eventually.of_forall fun lam ↦ (measurable_rect s c lam hA hB).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    filter_upwards [ha,hb] with ω haω hbω
    have hh := rect_bounds s c (show 0 < lam from hlam).le haω hbω
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  · exact hint
  · filter_upwards [ha,hb] with ω haω hbω
    exact rect_tendsto s c haω hbω

/-- The physical double-exit coefficient for two possibly dependent maxima. -/
theorem doubleExit_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hb : ∀ᵐ ω ∂μ, 0 ≤ B ω)
    (ha4 : Integrable (fun ω ↦ A ω ^ 4) μ) (hb4 : Integrable (fun ω ↦ B ω ^ 4) μ)
    {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    Tendsto (fun lam ↦ (∫ ω, physical (Real.sin θ) (Real.cos θ) lam (A ω) (B ω) ∂μ) /
      (4*Real.pi)) (𝓝[>] 0) (𝓝 ((∫ ω, A ω * B ω ∂μ)/(4*Real.pi*Real.sin θ))) := by
  have hint : Integrable (fun ω ↦ A ω * B ω) μ := by
    apply ((integrable_const (1:ℝ)).add (ha4.add hb4)).mono' (hA.mul hB).aestronglyMeasurable
    filter_upwards [ha,hb] with ω haω hbω
    change ‖A ω * B ω‖ ≤ 1+(A ω^4+B ω^4)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg haω hbω)]
    nlinarith only [sq_nonneg (A ω-B ω), sq_nonneg ((A ω)^2-1/2),
      sq_nonneg ((B ω)^2-1/2),sq_nonneg ((A ω)^2),sq_nonneg ((B ω)^2)]
  let s := Real.sin θ
  let c := Real.cos θ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  have H := ((expected_mass_tendsto hA hB ha hb hint s c).const_mul s⁻¹).div_const (4*Real.pi)
  have hfac (y : ℝ) : s⁻¹*y/(4*Real.pi) = y/(4*Real.pi*s) := by
    field_simp [hs.ne',Real.pi_pos.ne']
  rw [hfac (∫ ω, A ω * B ω ∂μ)] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [← integral_const_mul]
  apply congrArg (fun z : ℝ ↦ z / (4*Real.pi))
  apply integral_congr_ae
  filter_upwards [ha,hb] with ω haω hbω
  exact (physical_eq hs (show 0 < lam from hlam).le haω hbω).symm

end HearingTetrahedra.CrossMoment.DoubleExit
