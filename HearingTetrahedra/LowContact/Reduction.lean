import HearingTetrahedra.HeatPairs.GermDataKernel
import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.LowContact.Pair
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The low-contact inverse from the germ of one tetrahedron

The complete germ of the bridge moments is a coefficient sequence attached to one tetrahedron.
Four statements about that sequence suffice for `Rigidity.LowContactInverse`:

* `LeadingGerm`: its first nonzero coefficient is positive and its position is
  the number of contacts;
* `TripleGermExpansion`: the explicit even germ with three contacts;
* `WallGermReading`: with two contacts it determines the residue data of a
  nearest wall;
* `ProfileGermReading`: with two contacts in two complementary pairs it
  determines the unordered pair of openings and bisector constants.

The inversion of the explicit germ with three contacts is proved here.  The
germ extends to a real meromorphic function; the positions of its positive
poles, their common coefficient, and its growth at infinity determine the four
numbers of the key.
-/

noncomputable section

namespace HearingTetrahedra.LowContact

open Filter Set
open TetraGram CumulativeOrders ContactTypes WithLp InnerProductGeometry HeatPairs
open scoped RealInnerProductSpace Topology ContDiff Nat

/-! ### The angular kernel of one wedge -/

/-- The positive real pole of the angular kernel. -/
def wedgePole (ν : ℝ) : ℝ := Real.tan (Real.pi / ν - Real.pi / 2)

/-- The even profile with three contacts: the constant `C` minus the average of
the kernel over the two orientations. -/
def branchGerm (K : TripleKey) (w : ℝ) : ℝ :=
  K.bisector - (wedgeKernel K.nu (K.offset + K.scale * w) +
    wedgeKernel K.nu (K.offset - K.scale * w)) / 2

private theorem wedgeDenominator_neg (ν y : ℝ) :
    wedgeDenominator ν (-y) = wedgeDenominator ν y := by
  unfold wedgeDenominator
  rw [Real.arctan_neg, mul_neg, Real.cos_neg]

/-- The base angle of the pole lies in the first quadrant. -/
private theorem pole_angle_mem {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    0 < Real.pi / ν - Real.pi / 2 ∧ Real.pi / ν - Real.pi / 2 < Real.pi / 2 := by
  have hπ := Real.pi_pos
  have a : Real.pi / 2 < Real.pi / ν := div_lt_div_of_pos_left hπ (by linarith) h2
  have b : Real.pi / ν < Real.pi := div_lt_self hπ h1
  constructor <;> linarith

private theorem arctan_wedgePole {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    Real.arctan (wedgePole ν) = Real.pi / ν - Real.pi / 2 := by
  obtain ⟨a, b⟩ := pole_angle_mem h1 h2
  exact Real.arctan_tan (by linarith) b

/-- The pole determines the opening. -/
private theorem wedgePole_injective {ν μ : ℝ} (h1 : 1 < ν) (h2 : ν < 2) (k1 : 1 < μ) (k2 : μ < 2)
    (h : wedgePole ν = wedgePole μ) : ν = μ := by
  have e := congrArg Real.arctan h
  rw [arctan_wedgePole h1 h2, arctan_wedgePole k1 k2, sub_left_inj, div_eq_div_iff
    (by linarith) (by linarith)] at e
  exact (mul_left_cancel₀ Real.pi_pos.ne' e).symm

private theorem sin_pi_mul_neg {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) : Real.sin (Real.pi * ν) < 0 := by
  have hπ := Real.pi_pos
  have h : 0 < Real.sin (Real.pi * ν - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [Real.sin_sub_pi] at h
  linarith

/-- The kernel has exactly two real poles. -/
private theorem wedgeDenominator_eq_zero {ν y : ℝ} (h1 : 1 < ν) (h2 : ν < 2)
    (h : wedgeDenominator ν y = 0) : y = wedgePole ν ∨ y = -wedgePole ν := by
  -- The two signs of `y` are interchanged by evenness.
  have key (y : ℝ) (hy : 0 ≤ y) (h : wedgeDenominator ν y = 0) : y = wedgePole ν := by
    have hπ := Real.pi_pos
    have hν : 0 < ν := by linarith
    have a0 : 0 ≤ Real.arctan y := Real.arctan_nonneg.mpr hy
    have a1 := Real.arctan_lt_pi_div_two y
    have hc : Real.cos (2 * ν * Real.arctan y) = Real.cos (2 * Real.pi - Real.pi * ν) := by
      rw [Real.cos_two_pi_sub]
      exact sub_eq_zero.mp h
    have x0 : 0 ≤ 2 * ν * Real.arctan y := by positivity
    have x1 : 2 * ν * Real.arctan y < Real.pi * ν := by nlinarith
    have m : 2 * Real.pi - Real.pi * ν ∈ Icc 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
    have hx : 2 * ν * Real.arctan y = 2 * Real.pi - Real.pi * ν := by
      rcases le_total (2 * ν * Real.arctan y) Real.pi with hle | hle
      · exact Real.injOn_cos ⟨x0, hle⟩ m hc
      · rw [← Real.cos_two_pi_sub] at hc
        have := Real.injOn_cos ⟨by nlinarith, by linarith⟩ m hc
        linarith
    have ha : Real.arctan y = Real.pi / ν - Real.pi / 2 := by
      field_simp
      linarith
    rw [← Real.tan_arctan y, ha, wedgePole]
  rcases le_total 0 y with hy | hy
  · exact Or.inl (key y hy h)
  · exact Or.inr (neg_eq_iff_eq_neg.mp (key (-y) (by linarith) (by rwa [wedgeDenominator_neg])))

private theorem wedgeDenominator_pole {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    wedgeDenominator ν (wedgePole ν) = 0 := by
  have hν : ν ≠ 0 := by linarith
  unfold wedgeDenominator
  rw [arctan_wedgePole h1 h2, show 2 * ν * (Real.pi / ν - Real.pi / 2) =
    2 * Real.pi - Real.pi * ν by field_simp, Real.cos_two_pi_sub, sub_self]

private theorem wedgeDenominator_contDiff (ν : ℝ) : ContDiff ℝ ω (wedgeDenominator ν) :=
  (Real.contDiff_cos.comp (contDiff_const.mul Real.contDiff_arctan)).sub contDiff_const

/-- The simple pole of the kernel has residue `(1 + p²) / 2`. -/
private theorem wedgeKernel_residue {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    Tendsto (fun y => (y - wedgePole ν) * wedgeKernel ν y) (𝓝[≠] wedgePole ν)
      (𝓝 ((1 + wedgePole ν ^ 2) / 2)) := by
  have hν : ν ≠ 0 := by linarith
  have hs := (sin_pi_mul_neg h1 h2).ne
  have hc := mul_ne_zero hν hs
  have hp : (1 + wedgePole ν ^ 2 : ℝ) ≠ 0 := by positivity
  have hd : HasDerivAt (wedgeDenominator ν)
      (2 * ν * Real.sin (Real.pi * ν) / (1 + wedgePole ν ^ 2)) (wedgePole ν) := by
    have h := (((Real.hasDerivAt_arctan (wedgePole ν)).const_mul (2 * ν)).cos).sub_const
      (Real.cos (Real.pi * ν))
    refine h.congr_deriv ?_
    rw [arctan_wedgePole h1 h2, show 2 * ν * (Real.pi / ν - Real.pi / 2) =
      2 * Real.pi - Real.pi * ν by field_simp, Real.sin_two_pi_sub]
    ring
  have hlim := (tendsto_const_nhds (x := ν * Real.sin (Real.pi * ν))).div
    (hasDerivAt_iff_tendsto_slope.mp hd) (by positivity)
  have e : ν * Real.sin (Real.pi * ν) / (2 * ν * Real.sin (Real.pi * ν) / (1 + wedgePole ν ^ 2)) =
      (1 + wedgePole ν ^ 2) / 2 := by
    rw [mul_assoc 2]
    generalize ν * Real.sin (Real.pi * ν) = x at hc
    field_simp
  rw [e] at hlim
  refine hlim.congr fun y => ?_
  rw [Pi.div_apply, slope_def_field, wedgeDenominator_pole h1 h2, sub_zero, wedgeKernel, div_div_eq_mul_div]
  ring

/-- The kernel grows like half of its argument. -/
private theorem wedgeKernel_growth {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) :
    Tendsto (fun y => wedgeKernel ν y / y) atTop (𝓝 (1 / 2)) := by
  have hν : ν ≠ 0 := by linarith
  have hs := (sin_pi_mul_neg h1 h2).ne
  -- In the coordinate `t = 1 / y` the denominator has a simple zero at zero.
  have hd : HasDerivAt (fun t => Real.cos (2 * ν * (Real.pi / 2 - Real.arctan t)) -
      Real.cos (Real.pi * ν)) (2 * ν * Real.sin (Real.pi * ν)) 0 := by
    have h := ((((Real.hasDerivAt_arctan 0).const_sub (Real.pi / 2)).const_mul (2 * ν)).cos).sub_const
      (Real.cos (Real.pi * ν))
    refine h.congr_deriv ?_
    rw [Real.arctan_zero, sub_zero, show 2 * ν * (Real.pi / 2) = Real.pi * ν by ring]
    norm_num
    ring
  have hlim := ((tendsto_const_nhds (x := ν * Real.sin (Real.pi * ν))).div
    hd.tendsto_slope_zero_right (mul_ne_zero (mul_ne_zero two_ne_zero hν) hs)).comp
      tendsto_inv_atTop_nhdsGT_zero
  have e : ν * Real.sin (Real.pi * ν) / (2 * ν * Real.sin (Real.pi * ν)) = 1 / 2 := by
    have hc := mul_ne_zero hν hs
    rw [mul_assoc 2]
    generalize ν * Real.sin (Real.pi * ν) = x at hc
    field_simp
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp_apply, Pi.div_apply, zero_add, Real.arctan_zero, sub_zero, smul_eq_mul]
  rw [show 2 * ν * (Real.pi / 2) = Real.pi * ν by ring, sub_self, sub_zero, inv_inv,
    Real.arctan_inv_of_pos hy, sub_sub_cancel, wedgeKernel, wedgeDenominator, div_div]
  congr 1
  ring

/-! ### Inversion of the germ with three contacts -/

/-- The parameters of a profile whose expansion point lies between the poles. -/
structure TripleKey.Admissible (K : TripleKey) : Prop where
  /-- The reciprocal opening exceeds one. -/
  one_lt : 1 < K.nu
  /-- The reciprocal opening is below two. -/
  lt_two : K.nu < 2
  /-- The branch offset is nonnegative. -/
  offset_nonneg : 0 ≤ K.offset
  /-- The branch scale is positive. -/
  scale_pos : 0 < K.scale
  /-- The expansion point lies strictly between the two real poles. -/
  offset_lt : K.offset < wedgePole K.nu

namespace TripleKey.Admissible

variable {K L : TripleKey}

private theorem kernel_flip (K : TripleKey) (w : ℝ) :
    wedgeKernel K.nu (K.offset - K.scale * w) = wedgeKernel K.nu (K.scale * w - K.offset) := by
  rw [← wedgeKernel_neg, neg_sub]

/-- The product of the two denominators of the profile. -/
private def den (K : TripleKey) (w : ℝ) : ℝ :=
  wedgeDenominator K.nu (K.offset + K.scale * w) * wedgeDenominator K.nu (K.offset - K.scale * w)

/-- The numerator of the profile over the product of its denominators. -/
private def num (K : TripleKey) (w : ℝ) : ℝ :=
  K.bisector * den K w - K.nu * Real.sin (Real.pi * K.nu) *
    (wedgeDenominator K.nu (K.offset + K.scale * w) +
      wedgeDenominator K.nu (K.offset - K.scale * w)) / 2

private theorem germ_eq (K : TripleKey) {w : ℝ} (h : den K w ≠ 0) :
    branchGerm K w = num K w / den K w := by
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  unfold branchGerm num den wedgeKernel
  field_simp
  ring

private theorem factors_contDiff (K : TripleKey) :
    ContDiff ℝ ω (fun w => wedgeDenominator K.nu (K.offset + K.scale * w)) ∧
      ContDiff ℝ ω (fun w => wedgeDenominator K.nu (K.offset - K.scale * w)) :=
  ⟨(wedgeDenominator_contDiff _).comp (contDiff_const.add (contDiff_const.mul contDiff_id)),
    (wedgeDenominator_contDiff _).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))⟩

private theorem den_contDiff (K : TripleKey) : ContDiff ℝ ω (den K) :=
  (factors_contDiff K).1.mul (factors_contDiff K).2

private theorem num_contDiff (K : TripleKey) : ContDiff ℝ ω (num K) :=
  (contDiff_const.mul (den_contDiff K)).sub
    ((contDiff_const.mul ((factors_contDiff K).1.add (factors_contDiff K).2)).div_const _)

private theorem den_zero (H : K.Admissible) : den K 0 ≠ 0 := by
  have h : wedgeDenominator K.nu K.offset ≠ 0 := fun h0 => by
    rcases wedgeDenominator_eq_zero H.one_lt H.lt_two h0 with h | h
    · exact H.offset_lt.ne h
    · linarith [H.offset_nonneg, H.offset_lt]
  unfold den
  rw [mul_zero, add_zero, sub_zero]
  exact mul_ne_zero h h

private theorem germ_analyticAt (H : K.Admissible) : AnalyticAt ℝ (branchGerm K) 0 := by
  have h : AnalyticAt ℝ (fun w => num K w / den K w) 0 :=
    ((num_contDiff K).contDiffAt.div (den_contDiff K).contDiffAt H.den_zero).analyticAt
  refine h.congr ?_
  filter_upwards [(den_contDiff K).continuous.continuousAt.eventually_ne H.den_zero] with w hw
  exact (germ_eq K hw).symm

private theorem germ_even (K : TripleKey) (w : ℝ) : branchGerm K (-w) = branchGerm K w := by
  unfold branchGerm
  rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (wedgeKernel _ _)]

/-- An even function has vanishing odd derivatives at zero. -/
private theorem odd_deriv (K : TripleKey) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (branchGerm K) 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2 * k + 1) (branchGerm K) 0
  have e : (fun x => branchGerm K (-x)) = branchGerm K := funext (germ_even K)
  rw [e, neg_zero, (odd_two_mul_add_one k).neg_one_pow, neg_smul, one_smul] at h
  linarith

/-- Proportional even derivatives at zero make the two profiles proportional
wherever both are finite. -/
private theorem proportional (H : K.Admissible) (M : L.Admissible) {a b : ℝ}
    (h : ∀ k, a * iteratedDeriv (2 * k) (branchGerm K) 0 =
      b * iteratedDeriv (2 * k) (branchGerm L) 0) {w : ℝ} (hw : den K w ≠ 0) (hw' : den L w ≠ 0) :
    a * branchGerm K w = b * branchGerm L w := by
  have h' (n : ℕ) : a * iteratedDeriv n (branchGerm K) 0 = b * iteratedDeriv n (branchGerm L) 0 := by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · exact h k
    · rw [odd_deriv, odd_deriv, mul_zero, mul_zero]
  let g := fun w => a * branchGerm K w - b * branchGerm L w
  have hg : AnalyticAt ℝ g 0 :=
    (analyticAt_const.mul H.germ_analyticAt).sub (analyticAt_const.mul M.germ_analyticAt)
  have hser := hg.hasFPowerSeriesAt
  have hz : (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n g 0 / n.factorial)) =
      (0 : FormalMultilinearSeries ℝ ℝ ℝ) := by
    have e : (fun n : ℕ => iteratedDeriv n g 0 / n.factorial) = 0 := by
      funext n
      have e1 : iteratedDeriv n g 0 = a * iteratedDeriv n (branchGerm K) 0 -
          b * iteratedDeriv n (branchGerm L) 0 := by
        rw [← iteratedDeriv_const_mul_field, ← iteratedDeriv_const_mul_field]
        exact iteratedDeriv_fun_sub (analyticAt_const.mul H.germ_analyticAt).contDiffAt
          (analyticAt_const.mul M.germ_analyticAt).contDiffAt
      rw [e1, h', sub_self, zero_div, Pi.zero_apply]
    rw [e]
    exact FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ
  rw [hz] at hser
  -- Clearing denominators gives an identity between functions analytic on the line.
  let F := fun w => a * num K w * den L w - b * num L w * den K w
  have hF : AnalyticOnNhd ℝ F univ := fun x _ =>
    ((((contDiff_const.mul (num_contDiff K)).mul (den_contDiff L)).sub
      ((contDiff_const.mul (num_contDiff L)).mul (den_contDiff K))).contDiffAt).analyticAt
  have hF0 : F =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hser.eventually_eq_zero,
      (den_contDiff K).continuous.continuousAt.eventually_ne H.den_zero,
      (den_contDiff L).continuous.continuousAt.eventually_ne M.den_zero] with x hx h1 h2
    change a * branchGerm K x - b * branchGerm L x = 0 at hx
    rw [germ_eq K h1, germ_eq L h2, sub_eq_zero] at hx
    change a * num K x * den L x - b * num L x * den K x = 0
    field_simp at hx
    linarith
  have hall := congrFun (hF.eq_of_eventuallyEq analyticOnNhd_const hF0) w
  change a * num K w * den L w - b * num L w * den K w = 0 at hall
  rw [germ_eq K hw, germ_eq L hw']
  field_simp
  linarith

/-- The singular part of one kernel at a point beyond the negative pole. -/
private theorem kernel_part {ν D b w₀ : ℝ} (h1 : 1 < ν) (h2 : ν < 2) (hD : 0 < D)
    (hw : -wedgePole ν < D * w₀ + b) :
    Tendsto (fun w => (w - w₀) * wedgeKernel ν (D * w + b)) (𝓝[≠] w₀)
      (𝓝 (if D * w₀ + b = wedgePole ν then (1 + wedgePole ν ^ 2) / (2 * D) else 0)) := by
  have hc : ContinuousAt (fun w => D * w + b) w₀ := by fun_prop
  split_ifs with h
  · have hm : Tendsto (fun w => D * w + b) (𝓝[≠] w₀) (𝓝[≠] wedgePole ν) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← h]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hne he
        exact hne (mul_left_cancel₀ hD.ne' (by linarith [mem_singleton_iff.mp he]))
    have hlim := ((wedgeKernel_residue h1 h2).comp hm).const_mul D⁻¹
    rw [show D⁻¹ * ((1 + wedgePole ν ^ 2) / 2) = (1 + wedgePole ν ^ 2) / (2 * D) by
      field_simp] at hlim
    refine hlim.congr fun w => ?_
    simp only [Function.comp_apply]
    rw [← h, show D * w + b - (D * w₀ + b) = D * (w - w₀) by ring]
    field_simp
  · have hne : wedgeDenominator ν (D * w₀ + b) ≠ 0 := fun h0 => by
      rcases wedgeDenominator_eq_zero h1 h2 h0 with h' | h'
      · exact h h'
      · exact hw.ne' h'
    have hk : ContinuousAt (fun w => (w - w₀) * wedgeKernel ν (D * w + b)) w₀ :=
      (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div
        ((wedgeDenominator_contDiff ν).continuous.continuousAt.comp hc) hne)
    have := hk.tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- The number of poles of the profile at a positive point. -/
private def poleCount (K : TripleKey) (w : ℝ) : ℝ :=
  (if K.scale * w + K.offset = wedgePole K.nu then 1 else 0) +
    if K.scale * w + -K.offset = wedgePole K.nu then 1 else 0

/-- The principal part of the profile at a positive point. -/
private theorem germ_part (H : K.Admissible) {w₀ : ℝ} (hw : 0 < w₀) :
    Tendsto (fun w => (w - w₀) * branchGerm K w) (𝓝[≠] w₀)
      (𝓝 (-(poleCount K w₀ * ((1 + wedgePole K.nu ^ 2) / (4 * K.scale))))) := by
  have hD := H.scale_pos
  have hp := H.offset_lt
  have hB := H.offset_nonneg
  have hm := mul_pos hD hw
  have p1 := kernel_part (b := K.offset) H.one_lt H.lt_two hD
    (by linarith : -wedgePole K.nu < K.scale * w₀ + K.offset)
  have p2 := kernel_part (b := -K.offset) H.one_lt H.lt_two hD
    (by linarith : -wedgePole K.nu < K.scale * w₀ + -K.offset)
  have p0 : Tendsto (fun w => (w - w₀) * K.bisector) (𝓝[≠] w₀) (𝓝 0) := by
    have hc : ContinuousAt (fun w => (w - w₀) * K.bisector) w₀ := by fun_prop
    have := hc.tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := p0.sub ((p1.add p2).div_const 2)
  convert hlim using 2
  · unfold branchGerm
    rw [kernel_flip, ← sub_eq_add_neg, add_comm K.offset]
    ring
  · unfold poleCount
    split_ifs <;> field_simp <;> ring

/-- A punctured neighborhood avoids any given point. -/
private theorem eventually_ne_point (a c : ℝ) : ∀ᶠ w in 𝓝[≠] a, w ≠ c := by
  by_cases h : a = c
  · rw [← h]
    exact self_mem_nhdsWithin
  · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h)

/-- The denominators vanish only at finitely many points. -/
private theorem den_ne_zero (H : K.Admissible) {w : ℝ}
    (h1 : w ≠ (wedgePole K.nu - K.offset) / K.scale)
    (h2 : w ≠ (-wedgePole K.nu - K.offset) / K.scale)
    (h3 : w ≠ (K.offset - wedgePole K.nu) / K.scale)
    (h4 : w ≠ (K.offset + wedgePole K.nu) / K.scale) : den K w ≠ 0 := by
  have hD := H.scale_pos.ne'
  rw [ne_eq, eq_div_iff hD] at h1 h2 h3 h4
  refine mul_ne_zero (fun h => ?_) fun h => ?_
  · rcases wedgeDenominator_eq_zero H.one_lt H.lt_two h with h | h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  · rcases wedgeDenominator_eq_zero H.one_lt H.lt_two h with h | h
    · exact h3 (by linarith)
    · exact h4 (by linarith)

private theorem eventually_den (H : K.Admissible) (a : ℝ) : ∀ᶠ w in 𝓝[≠] a, den K w ≠ 0 := by
  filter_upwards [eventually_ne_point a _, eventually_ne_point a _, eventually_ne_point a _,
    eventually_ne_point a _] with w h1 h2 h3 h4 using H.den_ne_zero h1 h2 h3 h4

private theorem eventually_den_atTop (H : K.Admissible) : ∀ᶠ w in atTop, den K w ≠ 0 := by
  filter_upwards [eventually_ne_atTop _, eventually_ne_atTop _, eventually_ne_atTop _,
    eventually_ne_atTop _] with w h1 h2 h3 h4 using H.den_ne_zero h1 h2 h3 h4

/-- The profile decreases at infinity with slope `D / 2`. -/
private theorem germ_growth (H : K.Admissible) :
    Tendsto (fun w => branchGerm K w / w) atTop (𝓝 (-(K.scale / 2))) := by
  have hD := H.scale_pos
  have part (b : ℝ) : Tendsto (fun w => wedgeKernel K.nu (K.scale * w + b) / w) atTop
      (𝓝 (K.scale / 2)) := by
    have hy : Tendsto (fun w => K.scale * w + b) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hD)
    have hr : Tendsto (fun w : ℝ => K.scale + b / w) atTop (𝓝 K.scale) := by
      simpa using (tendsto_const_nhds (x := K.scale)).add
        ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
    have hlim := ((wedgeKernel_growth H.one_lt H.lt_two).comp hy).mul hr
    rw [show 1 / 2 * K.scale = K.scale / 2 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with w hw hw'
    simp only [Function.comp_apply]
    field_simp
  have h0 : Tendsto (fun w : ℝ => K.bisector / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := h0.sub (((part K.offset).add (part (-K.offset))).div_const 2)
  convert hlim using 2
  · unfold branchGerm
    rw [kernel_flip, ← sub_eq_add_neg, add_comm K.offset]
    ring
  · ring

/-- **Inversion of the germ with three contacts.**  Even derivatives at zero, up
to a common positive factor, determine the branch offset and scale, the opening,
and the bisector constant. -/
theorem key_eq (H : K.Admissible) (M : L.Admissible) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k, a * iteratedDeriv (2 * k) (branchGerm K) 0 =
      b * iteratedDeriv (2 * k) (branchGerm L) 0) : K = L := by
  have hD := H.scale_pos
  have hE := M.scale_pos
  have hprop := fun {w : ℝ} => H.proportional M h (w := w)
  -- Growth at infinity.
  have hgrow : a * K.scale = b * L.scale := by
    have e := tendsto_nhds_unique (H.germ_growth.const_mul a)
      ((M.germ_growth.const_mul b).congr' (by
        filter_upwards [H.eventually_den_atTop, M.eventually_den_atTop] with w h1 h2
        rw [← mul_div_assoc, ← mul_div_assoc, hprop h1 h2]))
    linarith
  -- Principal parts at positive points.
  obtain ⟨s, hs⟩ : ∃ s, s = a * ((1 + wedgePole K.nu ^ 2) / (4 * K.scale)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = b * ((1 + wedgePole L.nu ^ 2) / (4 * L.scale)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have hpart (w : ℝ) (hw : 0 < w) : poleCount K w * s = poleCount L w * t := by
    have e := tendsto_nhds_unique ((H.germ_part hw).const_mul a)
      (((M.germ_part hw).const_mul b).congr' (by
        filter_upwards [H.eventually_den w, M.eventually_den w] with x h1 h2
        rw [mul_left_comm, ← hprop h1 h2, mul_left_comm]))
    rw [hs, ht]
    linarith
  -- The positive poles agree as sets.
  have mem (K : TripleKey) (H : K.Admissible) (w : ℝ) : 0 < poleCount K w ↔
      w = (wedgePole K.nu - K.offset) / K.scale ∨ w = (wedgePole K.nu + K.offset) / K.scale := by
    rw [eq_div_iff H.scale_pos.ne', eq_div_iff H.scale_pos.ne']
    unfold poleCount
    constructor
    · intro h
      split_ifs at h with h1 h2 h2
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · norm_num at h
    · rintro (h | h)
      · rw [if_pos (by linarith)]
        split_ifs <;> norm_num
      · rw [if_pos (by linarith : K.scale * w + -K.offset = wedgePole K.nu)]
        split_ifs <;> norm_num
  have hiff (w : ℝ) (hw : 0 < w) : 0 < poleCount K w ↔ 0 < poleCount L w := by
    have e := hpart w hw
    constructor
    · intro h
      exact pos_of_mul_pos_left (e ▸ mul_pos h hs0) ht0.le
    · intro h
      exact pos_of_mul_pos_left (e.symm ▸ mul_pos h ht0) hs0.le
  have k0 := H.offset_nonneg
  have k1 := H.offset_lt
  have l0 := M.offset_nonneg
  have l1 := M.offset_lt
  obtain ⟨x, hx⟩ : ∃ x, x = (wedgePole K.nu - K.offset) / K.scale := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (wedgePole K.nu + K.offset) / K.scale := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x, x = (wedgePole L.nu - L.offset) / L.scale := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y, y = (wedgePole L.nu + L.offset) / L.scale := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact div_pos (by linarith) hD
  have x0' : 0 < x' := by rw [hx']; exact div_pos (by linarith) hE
  have xy : x ≤ y := by rw [hx, hy]; exact div_le_div_of_nonneg_right (by linarith) hD.le
  have xy' : x' ≤ y' := by rw [hx', hy']; exact div_le_div_of_nonneg_right (by linarith) hE.le
  have mK := mem K H
  have mL := mem L M
  rw [← hx, ← hy] at mK
  rw [← hx', ← hy'] at mL
  have e1 := (mL x).mp ((hiff x x0).mp ((mK x).mpr (Or.inl rfl)))
  have e2 := (mL y).mp ((hiff y (x0.trans_le xy)).mp ((mK y).mpr (Or.inr rfl)))
  have e3 := (mK x').mp ((hiff x' x0').mpr ((mL x').mpr (Or.inl rfl)))
  have e4 := (mK y').mp ((hiff y' (x0'.trans_le xy')).mpr ((mL y').mpr (Or.inr rfl)))
  have hxx : x = x' := by
    rcases e1 with e | e
    · exact e
    · rcases e3 with e' | e' <;> linarith
  have hyy : y = y' := by
    rcases e2 with e | e
    · rcases e4 with e' | e' <;> linarith
    · exact e
  -- The common pole coefficient, after comparing the multiplicities.
  have hx1 := hx
  have hy1 := hy
  rw [eq_div_iff hD.ne'] at hx1 hy1
  have hx2 := hx'
  have hy2 := hy'
  rw [eq_div_iff hE.ne', ← hxx] at hx2
  rw [eq_div_iff hE.ne', ← hyy] at hy2
  have hcount : poleCount K x = poleCount L x := by
    unfold poleCount
    rw [if_pos (by linarith), if_pos (by linarith : L.scale * x + L.offset = wedgePole L.nu)]
    congr 1
    by_cases hxy : x = y
    · rw [if_pos (by rw [hxy]; linarith), if_pos (by rw [hxy]; linarith)]
    · rw [if_neg fun h => hxy (mul_right_cancel₀ hD.ne' (by linarith)),
        if_neg fun h => hxy (mul_right_cancel₀ hE.ne' (by linarith))]
  have hst : s = t := by
    have e := hpart x x0
    rw [hcount] at e
    exact mul_left_cancel₀ ((hiff x x0).mp ((mK x).mpr (Or.inl rfl))).ne' e
  -- The two scales now agree.
  have hratio : wedgePole K.nu * L.scale = wedgePole L.nu * K.scale := by
    have q1 : wedgePole K.nu = (x + y) / 2 * K.scale := by linarith
    have q2 : wedgePole L.nu = (x + y) / 2 * L.scale := by linarith
    rw [q1, q2]
    ring
  have hscale : K.scale = L.scale := by
    rw [hs, ht, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)] at hst
    have hz : a * K.scale * (L.scale ^ 2 - K.scale ^ 2) = 0 := by
      linear_combination (K.scale * L.scale / 4) * hst -
        (1 + wedgePole L.nu ^ 2) * K.scale ^ 2 * hgrow -
        a * K.scale * (wedgePole K.nu * L.scale + wedgePole L.nu * K.scale) * hratio
    have := (mul_eq_zero.mp hz).resolve_left (mul_pos ha hD).ne'
    exact (sq_eq_sq₀ hD.le hE.le).mp (by linarith)
  have hab : a = b := by
    rw [hscale] at hgrow
    exact mul_right_cancel₀ hE.ne' hgrow
  have hpole : wedgePole K.nu = wedgePole L.nu := by
    rw [hscale] at hratio
    exact mul_right_cancel₀ hE.ne' hratio
  have hoff : K.offset = L.offset := by
    rw [hscale] at hx1
    linarith
  have hnu := wedgePole_injective H.one_lt H.lt_two M.one_lt M.lt_two hpole
  have hconst := h 0
  rw [mul_zero, iteratedDeriv_zero, iteratedDeriv_zero, hab] at hconst
  have hconst := mul_left_cancel₀ hb.ne' hconst
  unfold branchGerm at hconst
  rw [hoff, hscale, hnu] at hconst
  exact TripleKey.ext hoff hscale hnu (sub_left_injective hconst)

end TripleKey.Admissible

/-- The key of a retained chart satisfies the conditions of the inversion. -/
theorem tripleKey_admissible {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (P : TripleChart v σ) : (tripleKey v σ).Admissible := by
  have hπ := Real.pi_pos
  have m := steps_angle_mem hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
  have n := steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  have hs := Real.sin_pos_of_pos_of_lt_pi m.1 m.2
  have hs' := Real.sin_pos_of_pos_of_lt_pi n.1 n.2
  have hacute := angle_lt_of_inner_pos P.merged
  have hden : 0 < Real.pi - angle (steps v (σ 0)) (steps v (σ 1)) := sub_pos.mpr m.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 1 < Real.pi / _
    rw [lt_div_iff₀ hden]
    linarith [m.1]
  · change Real.pi / _ < 2
    rw [div_lt_iff₀ hden]
    linarith
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hs'.le
  · exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (skewCosSq_lt_one hv σ))) hs'
  · have hpole : wedgePole (tripleKey v σ).nu =
        Real.cos (angle (steps v (σ 0)) (steps v (σ 1))) /
          Real.sin (angle (steps v (σ 0)) (steps v (σ 1))) := by
      change Real.tan (Real.pi / (Real.pi / _) - Real.pi / 2) = _
      rw [div_div_cancel₀ hπ.ne', show Real.pi - angle (steps v (σ 0)) (steps v (σ 1)) -
        Real.pi / 2 = Real.pi / 2 - angle (steps v (σ 0)) (steps v (σ 1)) by ring,
        Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have hstrict := P.strict
    have e := sin_angle_mul_norm_mul_norm (steps v (σ 0)) (steps v (σ 1))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at e
    rw [← e, ← cos_angle_mul_norm_mul_norm, ← mul_assoc] at hstrict
    have hn := mul_pos (norm_pos_iff.mpr (steps_ne_zero hv (σ 0)))
      (norm_pos_iff.mpr (steps_ne_zero hv (σ 1)))
    rw [hpole, lt_div_iff₀ hs]
    exact lt_of_mul_lt_mul_right hstrict hn.le

/-! ### Statements about the germ of one tetrahedron -/

/-- The bridge moments have a complete germ.  With `r` contacts the coefficients
before position `4 - r` vanish and the coefficient there is positive: the leading
power of the duration is `(r + 1) / 2`. -/
def LeadingGerm : Prop :=
  ∀ (v : Face → Point) (l : LowContactLabel), AffineIndependent ℝ v → ¬ FourOn v → l.Holds v →
    ∃ c : ℕ → ℝ, Rigidity.CompleteGermReading v c ∧ (∀ j < 4 - l.support, c j = 0) ∧
      0 < c (4 - l.support)

/-- The explicit even germ with three contacts.  In units of the diameter of the
largest ball, the coefficient of the power `2 - k` of the duration is the `k`-th
Gaussian moment coefficient of `branchGerm`, up to one positive factor. -/
def TripleGermExpansion : Prop :=
  ∀ (v : Face → Point) (σ : Equiv.Perm Face), AffineIndependent ℝ v → ¬ FourOn v →
    TripleChart v σ → ∃ κ : ℝ, 0 < κ ∧ ∀ c : ℕ → ℝ, Rigidity.CompleteGermReading v c → ∀ k : ℕ,
      c (2 * k + 1) = κ * ((-1) ^ k / (k ! * (2 * Rigidity.cumulativeRadius v) ^ (2 * k)) *
        iteratedDeriv (2 * k) (branchGerm (tripleKey v σ)) 0)

/-- With two contacts, one reader of the radius and the germ returns the residue
data at some nearest wall, for two complementary pairs and for a singleton. -/
def WallGermReading : Prop :=
  ∃ read : ℝ → (ℕ → ℝ) → WallKey, ∀ (v : Face → Point) (c : ℕ → ℝ), AffineIndependent ℝ v →
    ¬ FourOn v → Rigidity.CompleteGermReading v c →
      (PairDiameter v → ∃ σ, PairChart.Nearest v σ ∧
        read (Rigidity.cumulativeRadius v) c = pairWallKey v σ) ∧
      (SingletonDiameter v → ∃ σ, SingletonChart.Nearest v σ ∧
        read (Rigidity.cumulativeRadius v) c = singletonWallKey v σ)

/-- With two contacts in two complementary pairs, one reader of the radius and
the germ returns the unordered pair of openings and bisector constants. -/
def ProfileGermReading : Prop :=
  ∃ read : ℝ → (ℕ → ℝ) → Sym2 (ℝ × ℝ), ∀ (v : Face → Point) (c : ℕ → ℝ) (σ : Equiv.Perm Face),
    AffineIndependent ℝ v → ¬ FourOn v → Rigidity.CompleteGermReading v c → PairChart v σ →
      read (Rigidity.cumulativeRadius v) c = profileKey v σ

/-- The complete germ is unique. -/
private theorem germ_unique {v : Face → Point} {c d : ℕ → ℝ}
    (hc : Rigidity.CompleteGermReading v c) (hd : Rigidity.CompleteGermReading v d) : c = d :=
  funext fun j => BridgeCoefficient.reading_unique (m := j) (fun i _ => hc i) (fun i _ => hd i) le_rfl

/-- The germ depends only on the heat function and the radius. -/
private theorem germ_transport {v w : Face → Point} {c : ℕ → ℝ}
    (hheat : HeatReadings.heat v = HeatReadings.heat w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) (hc : Rigidity.CompleteGermReading v c) :
    Rigidity.CompleteGermReading w c := by
  unfold Rigidity.CompleteGermReading at hc ⊢
  rwa [hheat, hR] at hc

/-- The radius in units of area. -/
private theorem rawMaximum_eq {v : Face → Point} (hv : AffineIndependent ℝ v) :
    rawMaximum v = Rigidity.cumulativeRadius v * (3 * volume v) := by
  have h : (3 * volume v) ≠ 0 := (mul_pos three_pos (volume_pos v hv)).ne'
  unfold Rigidity.cumulativeRadius rawMaximum
  rw [div_mul_cancel₀ _ h]

/-- The normalized radius is positive in the presence of a retained triangle. -/
private theorem cumulativeRadius_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (P : TripleChart v σ) : 0 < Rigidity.cumulativeRadius v := by
  have n := steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  have hs := Real.sin_pos_of_pos_of_lt_pi n.1 n.2
  have hne : steps v (σ 0) + steps v (σ 1) ≠ 0 := by
    intro h
    have := P.merged
    rw [eq_neg_of_add_eq_zero_left h, inner_neg_left] at this
    linarith [real_inner_self_nonneg (F := Point) (x := steps v (σ 1))]
  have hr := norm_pos_iff.mpr hne
  rw [P.radius, rawMaximum_eq hv] at hr
  have h1 := pos_of_mul_pos_left hr hs.le
  have h2 : 0 < Rigidity.cumulativeRadius v * (3 * volume v) := by linarith
  exact pos_of_mul_pos_left h2 (mul_pos three_pos (volume_pos v hv)).le

/-- **The low-contact inverse.**  The four statements about the germ of one
tetrahedron imply that a common heat function with common volume, surface area,
edge coefficient, and radius determines a tetrahedron with at most three contacts. -/
theorem lowContactInverse (hL : LeadingGerm) (hT : TripleGermExpansion)
    (hW : WallGermReading) (hP : ProfileGermReading) : Rigidity.LowContactInverse := by
  intro v w hv hw hheat hV hS hE hR hv4 hw4
  obtain ⟨l, hl, -⟩ := existsUnique_lowContactLabel hv hv4
  obtain ⟨m, hm, -⟩ := existsUnique_lowContactLabel hw hw4
  obtain ⟨c, hc, hc0, hcp⟩ := hL v l hv hv4 hl
  obtain ⟨d, hd, hd0, hdp⟩ := hL w m hw hw4 hm
  have hcw := germ_transport hheat hR hc
  obtain rfl := germ_unique hcw hd
  -- The two tetrahedra have the same number of contacts.
  have hsupp : l.support = m.support := by
    have h1 : ¬ 4 - l.support < 4 - m.support := fun h => hcp.ne' (hd0 _ h)
    have h2 : ¬ 4 - m.support < 4 - l.support := fun h => hdp.ne' (hc0 _ h)
    have b (l : LowContactLabel) : l.support ≤ 4 := by cases l <;> decide
    have := b l
    have := b m
    omega
  have hraw : rawMaximum v = rawMaximum w := by rw [rawMaximum_eq hv, rawMaximum_eq hw, hR, hV]
  by_cases h3 : l.support = 3
  · obtain ⟨σ, P⟩ := exists_tripleChart hv hl h3
    obtain ⟨τ, Q⟩ := exists_tripleChart hw hm (hsupp ▸ h3)
    obtain ⟨κ, hκ, eκ⟩ := hT v σ hv hv4 P
    obtain ⟨μ, hμ, eμ⟩ := hT w τ hw hw4 Q
    have hK : tripleKey v σ = tripleKey w τ := by
      refine (tripleKey_admissible hv P).key_eq (tripleKey_admissible hw Q) hκ hμ fun k => ?_
      have e := (eκ c hc k).symm.trans (eμ c hcw k)
      have hr := cumulativeRadius_pos hw Q
      rw [hR, mul_left_comm, mul_left_comm μ] at e
      refine mul_left_cancel₀ ?_ e
      exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
    exact congruent_of_tripleKey hv hw P Q hK hraw hS hV hE
  · -- With two contacts the wall reader separates the two diameter geometries.
    have two (l : LowContactLabel) {v : Face → Point} (hl : l.Holds v) (h : l.support ≠ 3) :
        PairDiameter v ∨ SingletonDiameter v := by
      cases l with
      | pairDiameter => exact Or.inl hl
      | singletonDiameter => exact Or.inr hl
      | properTriangle => exact absurd rfl h
      | singletonOneContact => exact absurd rfl h
      | pairOneZero => exact absurd rfl h
    obtain ⟨read, hread⟩ := hW
    obtain ⟨v1, v2⟩ := hread v c hv hv4 hc
    obtain ⟨w1, w2⟩ := hread w c hw hw4 hcw
    rw [hR] at v1 v2
    rcases two l hl h3 with a | a <;> rcases two m hm (hsupp ▸ h3) with b | b
    · obtain ⟨σ, P⟩ := a
      obtain ⟨τ, Q⟩ := b
      obtain ⟨prof, hprof⟩ := hP
      have e := hprof v c σ hv hv4 hc ⟨P.1, P.2⟩
      rw [hR, hprof w c τ hw hw4 hcw ⟨Q.1, Q.2⟩] at e
      exact congruent_of_profileKey hv hw ⟨P.1, P.2⟩ ⟨Q.1, Q.2⟩ e.symm hraw hV hE
    · obtain ⟨σ, P, e⟩ := v1 a
      obtain ⟨τ, Q, e'⟩ := w2 b
      exact absurd (e.symm.trans e') (pairWallKey_ne_singletonWallKey hv hw P.1 Q.1)
    · obtain ⟨σ, P, e⟩ := v2 a
      obtain ⟨τ, Q, e'⟩ := w1 b
      exact absurd (e'.symm.trans e) (pairWallKey_ne_singletonWallKey hw hv Q.1 P.1)
    · obtain ⟨σ, P, e⟩ := v2 a
      obtain ⟨τ, Q, e'⟩ := w2 b
      exact congruent_of_singletonWallKey hv hw P.1 Q.1 (e.symm.trans e') hraw hS hV hE

end HearingTetrahedra.LowContact
