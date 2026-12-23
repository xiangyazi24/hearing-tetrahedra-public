import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The wedge kernel on the real line

The angular germ of an insertion on a retained arc is an even average of the kernel
`ν sin(πν) / (cos(2ν arctan y) - cos(πν))`.  Its real poles are exactly `y = ±p` with
`p = -cot(π/ν)`, the residue at `p` is `(1 + p²)/2`, and the kernel grows like `y/2`.  Finite
sums of such averages that agree near zero agree along the whole real line outside their poles,
so the growth rate and the residue at each positive real pole can be compared.  This replaces
continuation to the nonreal branch points by continuation along the real axis.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open Real Filter Set
open scoped Topology BigOperators

/-- The denominator of the wedge kernel. -/
def wedgeDenominator (ν y : ℝ) : ℝ := cos (2 * ν * arctan y) - cos (π * ν)

/-- The angular kernel of a wedge with reciprocal opening `ν`. -/
def wedgeKernel (ν y : ℝ) : ℝ := ν * sin (π * ν) / wedgeDenominator ν y

/-- The wedge kernel is even. -/
theorem wedgeKernel_neg (ν y : ℝ) : wedgeKernel ν (-y) = wedgeKernel ν y := by
  simp only [wedgeKernel, wedgeDenominator, arctan_neg, mul_neg, cos_neg]

/-- The sine at the full opening is negative for reciprocal openings between one and two. -/
theorem sin_opening_neg {ν : ℝ} (h₁ : 1 < ν) (h₂ : ν < 2) : sin (π * ν) < 0 := by
  have hp := pi_pos
  rw [← sin_sub_two_pi]
  apply sin_neg_of_neg_of_neg_pi_lt <;> nlinarith

/-- The arctangent of the centered offset. -/
theorem arctan_offset {ν : ℝ} (h₁ : 1 < ν) :
    arctan (-cot (π / ν)) = π / ν - π / 2 := by
  have hp := pi_pos
  have hν : 0 < ν := by linarith
  have h0 : 0 < π / ν := div_pos hp hν
  have h1 : π / ν < π := div_lt_self hp h₁
  have ht : -cot (π / ν) = tan (π / ν - π / 2) := by
    rw [← tan_inv_eq_cot, ← tan_pi_div_two_sub, ← tan_neg]
    congr 1
    ring
  rw [ht, arctan_tan] <;> linarith

/-- The kernel denominator vanishes only at the two centered offsets. -/
theorem wedgeDenominator_eq_zero {ν y : ℝ} (h₁ : 1 < ν) (h₂ : ν < 2)
    (h : wedgeDenominator ν y = 0) : y = -cot (π / ν) ∨ y = cot (π / ν) := by
  have hp := pi_pos
  have hν : 0 < ν := by linarith
  have ha := neg_pi_div_two_lt_arctan y
  have hb := arctan_lt_pi_div_two y
  have hlo : -(π * ν) < 2 * ν * arctan y := by nlinarith
  have hhi : 2 * ν * arctan y < π * ν := by nlinarith
  have hk (k : ℤ) (h0 : 0 < (k : ℝ) * π) (h1 : (k : ℝ) * π < π * ν) : k = 1 := by
    have h0' : (0 : ℝ) < k := pos_of_mul_pos_left h0 hp.le
    have h1' : (k : ℝ) < 2 := by
      have : (k : ℝ) < ν := by
        rw [mul_comm] at h1
        exact lt_of_mul_lt_mul_left h1 hp.le
      linarith
    have a : (0 : ℤ) < k := by exact_mod_cast h0'
    have b : k < 2 := by exact_mod_cast h1'
    omega
  obtain ⟨k, hc | hc⟩ := cos_eq_cos_iff.mp (sub_eq_zero.mp h)
  · right
    have hk1 := hk k (by linarith) (by linarith)
    subst hk1
    push_cast at hc
    have hy : arctan y = -(π / ν - π / 2) := by
      field_simp
      linarith
    rw [← arctan_offset h₁, ← arctan_neg, neg_neg] at hy
    exact arctan_injective hy
  · left
    have hk1 := hk k (by linarith) (by linarith)
    subst hk1
    push_cast at hc
    have hy : arctan y = π / ν - π / 2 := by
      field_simp
      linarith
    rw [← arctan_offset h₁] at hy
    exact arctan_injective hy

/-- Differentiation of the kernel denominator. -/
theorem wedgeDenominator_hasDerivAt (ν y : ℝ) :
    HasDerivAt (wedgeDenominator ν)
      (-sin (2 * ν * arctan y) * (2 * ν * (1 / (1 + y ^ 2)))) y := by
  have h := ((hasDerivAt_arctan y).const_mul (2 * ν)).cos.sub_const (cos (π * ν))
  exact h

/-- The kernel denominator is analytic on the real line. -/
theorem wedgeDenominator_analyticAt (ν y : ℝ) : AnalyticAt ℝ (wedgeDenominator ν) y := by
  have h : ContDiff ℝ ⊤ (wedgeDenominator ν) := by
    unfold wedgeDenominator
    exact ((contDiff_const.mul contDiff_arctan).cos).sub contDiff_const
  exact h.contDiffAt.analyticAt

/-- The value of the inner cosine argument at the centered offset. -/
theorem offset_argument {ν : ℝ} (h₁ : 1 < ν) :
    2 * ν * arctan (-cot (π / ν)) = 2 * π - π * ν := by
  have hν : ν ≠ 0 := by linarith
  rw [arctan_offset h₁]
  field_simp

/-- The kernel denominator vanishes at the centered offset. -/
theorem wedgeDenominator_offset {ν : ℝ} (h₁ : 1 < ν) :
    wedgeDenominator ν (-cot (π / ν)) = 0 := by
  rw [wedgeDenominator, offset_argument h₁, cos_two_pi_sub, sub_self]

/-- The simple pole of the wedge kernel at the centered offset. -/
theorem wedgeKernel_residue {ν p : ℝ} (h₁ : 1 < ν) (h₂ : ν < 2) (hp : p = -cot (π / ν)) :
    Tendsto (fun y => (y - p) * wedgeKernel ν y) (𝓝[≠] p) (𝓝 ((1 + p ^ 2) / 2)) := by
  have hs := (sin_opening_neg h₁ h₂).ne
  have hν : ν ≠ 0 := by linarith
  have hq : 1 + p ^ 2 ≠ 0 := by positivity
  have hd := (wedgeDenominator_hasDerivAt ν p).tendsto_slope
  have harg : 2 * ν * arctan p = 2 * π - π * ν := by rw [hp, offset_argument h₁]
  have hzero : wedgeDenominator ν p = 0 := by rw [hp, wedgeDenominator_offset h₁]
  rw [harg, sin_two_pi_sub, neg_neg] at hd
  have hne : sin (π * ν) * (2 * ν * (1 / (1 + p ^ 2))) ≠ 0 := by positivity
  have hl := (tendsto_const_nhds (x := ν * sin (π * ν))).div hd hne
  have hv : ν * sin (π * ν) / (sin (π * ν) * (2 * ν * (1 / (1 + p ^ 2)))) = (1 + p ^ 2) / 2 := by
    generalize sin (π * ν) = S at hs
    field_simp
  rw [hv] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y - p ≠ 0 := sub_ne_zero.mpr hy
  simp only [Pi.div_apply, slope_def_field, hzero, sub_zero, wedgeKernel, div_div_eq_mul_div]
  ring

/-- The linear growth of the wedge kernel. -/
theorem wedgeKernel_growth {ν : ℝ} (h₁ : 1 < ν) (h₂ : ν < 2) :
    Tendsto (fun y => wedgeKernel ν y / y) atTop (𝓝 (1 / 2)) := by
  have hs := (sin_opening_neg h₁ h₂).ne
  have hν : ν ≠ 0 := by linarith
  let g : ℝ → ℝ := fun e => cos (π * ν - 2 * ν * arctan e)
  have hg : HasDerivAt g (2 * ν * sin (π * ν)) 0 := by
    have h := (((hasDerivAt_arctan 0).const_mul (2 * ν)).const_sub (π * ν)).cos
    refine h.congr_deriv ?_
    simp only [arctan_zero, mul_zero, sub_zero]
    ring
  have hslope := hg.tendsto_slope.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right
      (nhdsWithin_mono (0 : ℝ) (fun x hx => ne_of_gt hx)))
  have hl := (tendsto_const_nhds (x := ν * sin (π * ν))).div hslope (by positivity)
  have hv : ν * sin (π * ν) / (2 * ν * sin (π * ν)) = 1 / 2 := by
    generalize sin (π * ν) = S at hs
    field_simp
  rw [hv] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hg0 : g 0 = cos (π * ν) := by simp only [g, arctan_zero, mul_zero, sub_zero]
  have hgy : g y⁻¹ = cos (2 * ν * arctan y) := by
    simp only [g, arctan_inv_of_pos hy]
    congr 1
    ring
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field, hg0, hgy, sub_zero,
    wedgeKernel, wedgeDenominator]
  rw [div_inv_eq_mul, div_div]

/-- The real constants of one insertion summand of an even angular germ. -/
structure InsertionTerm where
  /-- The external normalization. -/
  scale : ℝ
  /-- The centered transverse offset. -/
  offset : ℝ
  /-- The transverse slope. -/
  slope : ℝ
  /-- The reciprocal opening of the merged wedge. -/
  opening : ℝ
  /-- The angular value at the bisector. -/
  value : ℝ

/-- The even angular germ of one insertion summand. -/
def InsertionTerm.profile (t : InsertionTerm) (w : ℝ) : ℝ :=
  t.scale * (t.value - (wedgeKernel t.opening (t.offset + t.slope * w) +
    wedgeKernel t.opening (t.offset - t.slope * w)) / 2)

/-- The range and centering conditions satisfied by a geometric insertion summand. -/
structure InsertionTerm.Centered (t : InsertionTerm) : Prop where
  /-- The external normalization is positive. -/
  scale_pos : 0 < t.scale
  /-- The transverse slope is positive. -/
  slope_pos : 0 < t.slope
  /-- The offset is positive. -/
  offset_pos : 0 < t.offset
  /-- The reciprocal opening is greater than one. -/
  opening_gt : 1 < t.opening
  /-- The reciprocal opening is less than two. -/
  opening_lt : t.opening < 2
  /-- The offset is the centered cotangent of the opening. -/
  offset_eq : t.offset = -cot (π / t.opening)

/-- The positive real pole of one insertion summand. -/
def InsertionTerm.pole (t : InsertionTerm) : ℝ := 2 * t.offset / t.slope

/-- The size of the residue of one insertion summand at its positive pole. -/
def InsertionTerm.residue (t : InsertionTerm) : ℝ :=
  t.scale * (1 + t.offset ^ 2) / t.slope

namespace InsertionTerm

variable {t : InsertionTerm}

/-- The positive real pole is positive. -/
theorem Centered.pole_pos (h : t.Centered) : 0 < t.pole :=
  div_pos (mul_pos two_pos h.offset_pos) h.slope_pos

/-- The residue size is positive. -/
theorem Centered.residue_pos (h : t.Centered) : 0 < t.residue := by
  have h₁ := h.scale_pos
  have h₂ := h.slope_pos
  unfold residue
  positivity

/-- An insertion profile is even. -/
theorem profile_neg (t : InsertionTerm) (w : ℝ) : t.profile (-w) = t.profile w := by
  simp only [profile, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm (wedgeKernel t.opening (t.offset - t.slope * w))]

/-- The kernel is continuous away from the two centered offsets. -/
theorem Centered.kernel_continuousAt (h : t.Centered) {y : ℝ} (h₁ : y ≠ t.offset)
    (h₂ : y ≠ -t.offset) : ContinuousAt (wedgeKernel t.opening) y := by
  unfold wedgeKernel
  refine continuousAt_const.div (wedgeDenominator_analyticAt _ _).continuousAt ?_
  intro h0
  rcases wedgeDenominator_eq_zero h.opening_gt h.opening_lt h0 with e | e
  · exact h₁ (e.trans h.offset_eq.symm)
  · exact h₂ (by rw [e, h.offset_eq, neg_neg])

/-- An insertion profile is meromorphic on the real line. -/
theorem profile_meromorphicAt (t : InsertionTerm) (w : ℝ) : MeromorphicAt t.profile w := by
  have hk (f : ℝ → ℝ) (hf : AnalyticAt ℝ f w) :
      MeromorphicAt (fun x => wedgeKernel t.opening (f x)) w := by
    unfold wedgeKernel
    exact (MeromorphicAt.const _ _).fun_div
      ((wedgeDenominator_analyticAt t.opening (f w)).comp hf).meromorphicAt
  have h₁ := hk (fun x => t.offset + t.slope * x) (by fun_prop)
  have h₂ := hk (fun x => t.offset - t.slope * x) (by fun_prop)
  unfold profile
  exact (MeromorphicAt.const _ _).fun_mul
    ((MeromorphicAt.const _ _).fun_sub ((h₁.fun_add h₂).fun_div (MeromorphicAt.const _ _)))

/-- An insertion profile is continuous at positive points other than its pole. -/
theorem Centered.profile_continuousAt (h : t.Centered) {w : ℝ} (hw : 0 < w)
    (hne : w ≠ t.pole) : ContinuousAt t.profile w := by
  have hD := h.slope_pos
  have hp := h.offset_pos
  have hDw := mul_pos hD hw
  have h₁ : ContinuousAt (fun x => wedgeKernel t.opening (t.offset + t.slope * x)) w :=
    ContinuousAt.comp (f := fun x => t.offset + t.slope * x)
      (h.kernel_continuousAt (by linarith) (by linarith)) (by fun_prop)
  have h₂ : ContinuousAt (fun x => wedgeKernel t.opening (t.offset - t.slope * x)) w := by
    refine ContinuousAt.comp (f := fun x => t.offset - t.slope * x)
      (h.kernel_continuousAt (by linarith) ?_) (by fun_prop)
    intro he
    apply hne
    rw [pole, eq_div_iff hD.ne']
    linarith
  unfold profile
  exact continuousAt_const.mul (continuousAt_const.sub ((h₁.add h₂).div_const 2))

/-- The linear growth rate of an insertion profile. -/
theorem Centered.profile_growth (h : t.Centered) :
    Tendsto (fun w => t.profile w / w) atTop (𝓝 (-(t.scale * t.slope / 2))) := by
  have hD := h.slope_pos
  have hU := wedgeKernel_growth h.opening_gt h.opening_lt
  have key (q : ℝ) : Tendsto (fun w => wedgeKernel t.opening (t.slope * w + q) / w) atTop
      (𝓝 (t.slope / 2)) := by
    have hlin : Tendsto (fun w : ℝ => t.slope * w + q) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hD)
    have hratio : Tendsto (fun w : ℝ => t.slope + q * w⁻¹) atTop (𝓝 (t.slope + q * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    have hm := (hU.comp hlin).mul hratio
    rw [show 1 / 2 * (t.slope + q * 0) = t.slope / 2 by ring] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hlin.eventually_gt_atTop 0] with w hw hy
    simp only [Function.comp_apply]
    field_simp
  have hC : Tendsto (fun w : ℝ => t.value * w⁻¹) atTop (𝓝 (t.value * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  have hl := (hC.sub (((key t.offset).add (key (-t.offset))).div_const 2)).const_mul t.scale
  rw [show t.scale * (t.value * 0 - (t.slope / 2 + t.slope / 2) / 2) =
    -(t.scale * t.slope / 2) by ring] at hl
  refine hl.congr fun w => ?_
  have he : wedgeKernel t.opening (t.offset - t.slope * w) =
      wedgeKernel t.opening (t.slope * w + -t.offset) := by
    rw [← wedgeKernel_neg]
    congr 1
    ring
  rw [profile, he, add_comm t.offset]
  ring

/-- The residue of an insertion profile at a positive real point. -/
theorem Centered.profile_residue (h : t.Centered) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun w => (w - m) * t.profile w) (𝓝[≠] m)
      (𝓝 (if t.pole = m then -(t.residue / 4) else 0)) := by
  have hlin : Tendsto (fun w : ℝ => w - m) (𝓝[≠] m) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℝ => w - m) m := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  split_ifs with hpole
  · have hD := h.slope_pos
    have hp := h.offset_pos
    have hDm : t.slope * m = 2 * t.offset := by
      rw [← hpole, pole]
      field_simp
    have h₁ : ContinuousAt (fun x => wedgeKernel t.opening (t.offset + t.slope * x)) m :=
      ContinuousAt.comp (f := fun x => t.offset + t.slope * x)
        (h.kernel_continuousAt (by linarith) (by linarith)) (by fun_prop)
    have ha := hlin.mul (h₁.tendsto.mono_left nhdsWithin_le_nhds)
    have hsub : Tendsto (fun w : ℝ => t.slope * w - t.offset) (𝓝[≠] m) (𝓝[≠] t.offset) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun w : ℝ => t.slope * w - t.offset) m := by fun_prop
        have hv : t.slope * m - t.offset = t.offset := by linarith
        simpa only [ContinuousAt, hv] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw he
        apply hw
        have he' : t.slope * w - t.offset = t.offset := he
        exact mul_left_cancel₀ hD.ne' (by linarith)
    have hb := (wedgeKernel_residue h.opening_gt h.opening_lt h.offset_eq).comp hsub
    have hl := ((hlin.mul_const t.value).sub
      ((ha.add (hb.const_mul t.slope⁻¹)).div_const 2)).const_mul t.scale
    have hv : t.scale * (0 * t.value - (0 * wedgeKernel t.opening (t.offset + t.slope * m) +
        t.slope⁻¹ * ((1 + t.offset ^ 2) / 2)) / 2) = -(t.residue / 4) := by
      rw [residue]
      field_simp
      ring
    rw [hv] at hl
    refine hl.congr fun w => ?_
    have he : wedgeKernel t.opening (t.offset - t.slope * w) =
        wedgeKernel t.opening (t.slope * w - t.offset) := by
      rw [← wedgeKernel_neg, neg_sub]
    have hy : t.slope * w - t.offset - t.offset = t.slope * (w - m) := by linarith
    simp only [Function.comp_apply, hy, profile, he]
    rw [← mul_assoc t.slope⁻¹, ← mul_assoc t.slope⁻¹, inv_mul_cancel₀ hD.ne']
    ring
  · have hc := (h.profile_continuousAt hm (Ne.symm hpole)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {m}ᶜ))
    simpa using hlin.mul hc

end InsertionTerm

section Rigidity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {s : ι → InsertionTerm} {t : κ → InsertionTerm}

/-- Finite sums of insertion profiles that agree near zero agree near every
real point, outside the point itself. -/
theorem profile_sum_eventuallyEq
    (h : (fun w => ∑ i, (s i).profile w) =ᶠ[𝓝[≠] 0] fun w => ∑ j, (t j).profile w) (x : ℝ) :
    (fun w => ∑ i, (s i).profile w) =ᶠ[𝓝[≠] x] fun w => ∑ j, (t j).profile w := by
  let F : ℝ → ℝ := fun w => (∑ i, (s i).profile w) - ∑ j, (t j).profile w
  have hF : MeromorphicOn F univ := fun w _ =>
    (MeromorphicAt.fun_sum fun i _ => (s i).profile_meromorphicAt w).fun_sub
      (MeromorphicAt.fun_sum fun j _ => (t j).profile_meromorphicAt w)
  have h0 : meromorphicOrderAt F 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with w hw
    exact sub_eq_zero.mpr hw
  have hx : meromorphicOrderAt F x = ⊤ := by
    by_contra hne
    exact hF.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ x) (mem_univ 0) hne h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with w hw
  exact sub_eq_zero.mp hw

/-- Two agreeing sums take the same value at a positive point that is not a pole. -/
theorem profile_sum_eq (hs : ∀ i, (s i).Centered) (ht : ∀ j, (t j).Centered)
    (h : (fun w => ∑ i, (s i).profile w) =ᶠ[𝓝[≠] 0] fun w => ∑ j, (t j).profile w)
    {w : ℝ} (hw : 0 < w) (h₁ : ∀ i, w ≠ (s i).pole) (h₂ : ∀ j, w ≠ (t j).pole) :
    ∑ i, (s i).profile w = ∑ j, (t j).profile w := by
  have hF : Tendsto (fun x => ∑ i, (s i).profile x) (𝓝[≠] w) (𝓝 (∑ i, (s i).profile w)) :=
    (tendsto_finsetSum _ fun i _ =>
      ((hs i).profile_continuousAt hw (h₁ i)).tendsto).mono_left nhdsWithin_le_nhds
  have hG : Tendsto (fun x => ∑ j, (t j).profile x) (𝓝[≠] w) (𝓝 (∑ j, (t j).profile w)) :=
    (tendsto_finsetSum _ fun j _ =>
      ((ht j).profile_continuousAt hw (h₂ j)).tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hF (hG.congr' (profile_sum_eventuallyEq h w).symm)

/-- Agreeing sums have the same total growth rate. -/
theorem profile_sum_growth (hs : ∀ i, (s i).Centered) (ht : ∀ j, (t j).Centered)
    (h : (fun w => ∑ i, (s i).profile w) =ᶠ[𝓝[≠] 0] fun w => ∑ j, (t j).profile w) :
    ∑ i, (s i).scale * (s i).slope = ∑ j, (t j).scale * (t j).slope := by
  have hF : Tendsto (fun w => (∑ i, (s i).profile w) / w) atTop
      (𝓝 (∑ i, -((s i).scale * (s i).slope / 2))) := by
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => (hs i).profile_growth
  have hG : Tendsto (fun w => (∑ j, (t j).profile w) / w) atTop
      (𝓝 (∑ j, -((t j).scale * (t j).slope / 2))) := by
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun j _ => (ht j).profile_growth
  have he : (fun w => (∑ i, (s i).profile w) / w) =ᶠ[atTop]
      fun w => (∑ j, (t j).profile w) / w := by
    have h₁ : ∀ᶠ w : ℝ in atTop, ∀ i, w ≠ (s i).pole :=
      eventually_all.mpr fun i => (eventually_gt_atTop _).mono fun _ hw => ne_of_gt hw
    have h₂ : ∀ᶠ w : ℝ in atTop, ∀ j, w ≠ (t j).pole :=
      eventually_all.mpr fun j => (eventually_gt_atTop _).mono fun _ hw => ne_of_gt hw
    filter_upwards [eventually_gt_atTop 0, h₁, h₂] with w hw a b
    rw [profile_sum_eq hs ht h hw a b]
  have hlim := tendsto_nhds_unique hF (hG.congr' he.symm)
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div] at hlim
  linarith

/-- Agreeing sums have the same total residue at each positive real point. -/
theorem profile_sum_residue (hs : ∀ i, (s i).Centered) (ht : ∀ j, (t j).Centered)
    (h : (fun w => ∑ i, (s i).profile w) =ᶠ[𝓝[≠] 0] fun w => ∑ j, (t j).profile w)
    {m : ℝ} (hm : 0 < m) :
    ∑ i, (if (s i).pole = m then (s i).residue else 0) =
      ∑ j, (if (t j).pole = m then (t j).residue else 0) := by
  have hF : Tendsto (fun w => (w - m) * ∑ i, (s i).profile w) (𝓝[≠] m)
      (𝓝 (∑ i, (if (s i).pole = m then -((s i).residue / 4) else 0))) := by
    simp only [Finset.mul_sum]
    exact tendsto_finsetSum _ fun i _ => (hs i).profile_residue hm
  have hG : Tendsto (fun w => (w - m) * ∑ j, (t j).profile w) (𝓝[≠] m)
      (𝓝 (∑ j, (if (t j).pole = m then -((t j).residue / 4) else 0))) := by
    simp only [Finset.mul_sum]
    exact tendsto_finsetSum _ fun j _ => (ht j).profile_residue hm
  have he : (fun w => (w - m) * ∑ j, (t j).profile w) =ᶠ[𝓝[≠] m]
      fun w => (w - m) * ∑ i, (s i).profile w := by
    filter_upwards [profile_sum_eventuallyEq h m] with w hw
    rw [hw]
  have hlim := tendsto_nhds_unique hF (hG.congr' he)
  have hneg (u : InsertionTerm) : (if u.pole = m then -(u.residue / 4) else 0) =
      -(1 / 4) * (if u.pole = m then u.residue else 0) := by
    split_ifs <;> ring
  simp only [hneg, ← Finset.mul_sum] at hlim
  linarith

end Rigidity

/-- The coefficients of a function at the integer powers of a bridge moment. The index `2n + 1`
is the power `T^(2-n)` after the leading power `T^(5/2)`, and the Gaussian moments give the
factor `(-1)^n / (n! (2R)^(2n))` in front of the even derivatives at zero.  The function is
replaced by its analytic extension at zero. -/
def IntegerPowerGerm (R : ℝ) (c : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[≠] 0] F ∧
    ∀ n : ℕ, c (2 * n + 1) =
      (-1) ^ n / (n.factorial * (2 * R) ^ (2 * n)) * iteratedDeriv (2 * n) g 0

/-- An even function near zero is determined by its integer-power coefficients. -/
theorem IntegerPowerGerm.eventuallyEq {R : ℝ} (hR : 0 < R) {c : ℕ → ℝ} {F G : ℝ → ℝ}
    (hF : IntegerPowerGerm R c F) (hG : IntegerPowerGerm R c G)
    (hFe : ∀ w, F (-w) = F w) (hGe : ∀ w, G (-w) = G w) : F =ᶠ[𝓝[≠] 0] G := by
  obtain ⟨f, hf, hfF, hfc⟩ := hF
  obtain ⟨g, hg, hgG, hgc⟩ := hG
  have heven (n : ℕ) : iteratedDeriv (2 * n) f 0 = iteratedDeriv (2 * n) g 0 := by
    have hne : (-1 : ℝ) ^ n / (n.factorial * (2 * R) ^ (2 * n)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne ((hfc n).symm.trans (hgc n))
  let d : ℝ → ℝ := f - g
  have hd : AnalyticAt ℝ d 0 := hf.sub hg
  have hdc (n : ℕ) : ContDiffAt ℝ n d 0 := hd.contDiffAt
  have hneg : AnalyticAt ℝ (fun x => d (-x)) 0 := by
    have : AnalyticAt ℝ d (-(0 : ℝ)) := by simpa using hd
    exact this.comp analyticAt_id.neg
  let e : ℝ → ℝ := d + fun x => d (-x)
  have he : AnalyticAt ℝ e 0 := hd.add hneg
  have hz (n : ℕ) : iteratedDeriv n e 0 = 0 := by
    rw [iteratedDeriv_add (hdc n) hneg.contDiffAt, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have : iteratedDeriv (2 * m) d 0 = 0 := by
        rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, heven, sub_self]
      rw [this]
      ring
    · rw [pow_succ, pow_mul]
      ring
  have hser := he.hasFPowerSeriesAt
  have hzero : (fun n => iteratedDeriv n e 0 / (n.factorial : ℝ)) = 0 := by
    funext n
    simp [hz n]
  rw [hzero, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hser
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℝ), e w = 0 := hser.eventually_eq_zero.filter_mono nhdsWithin_le_nhds
  have hflip : Tendsto (fun x : ℝ => -x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => -x) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw h0
      exact hw (neg_eq_zero.mp h0)
  filter_upwards [hev, hfF, hgG, hflip.eventually hfF, hflip.eventually hgG] with w h0 a b a' b'
  have h0' : f w - g w + (f (-w) - g (-w)) = 0 := h0
  rw [a, b, a', b', hFe, hGe] at h0'
  linarith

end HearingTetrahedra.HeatPairs
