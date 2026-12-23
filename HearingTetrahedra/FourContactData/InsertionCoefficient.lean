import HearingTetrahedra.FourContactData.Laurent
import HearingTetrahedra.HeatPairs.SingleInsertionInverse

/-!
# First integer coefficients of insertion germs

The even average of the two translated wedge kernels has cancelling principal parts.  The
second-order finite-part formula evaluates its limit at the center.  Consequently the first integer coefficient of the types `triangle false` and `single false` is strictly positive.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open Filter HeatPairs Real Set TetraGram CumulativeOrders ContactTypes
open scoped Topology

/-- The centered wedge kernel, after subtracting its principal part, has the
finite part appearing in the first integer coefficient. -/
theorem tendsto_wedgeKernel_finitePart {ν p s : ℝ} (hν : 1 < ν) (hν₂ : ν < 2)
    (hp : p = -cot (π / ν)) (hs : 0 < s) :
    Tendsto (fun w => wedgeKernel ν (p + s * w) - (1 + p ^ 2) / (2 * s * w))
      (𝓝[≠] 0) (𝓝 ((ν * cot (π * (ν - 1)) + p) / 2)) := by
  let L : ℝ → ℝ := fun w => p + s * w
  let u : ℝ → ℝ := fun y => 2 * ν * arctan y
  let A : ℝ → ℝ := fun y => 2 * ν * s / (1 + y ^ 2)
  let B : ℝ → ℝ := fun y => -4 * ν * s ^ 2 * y / (1 + y ^ 2) ^ 2
  let f : ℝ → ℝ := fun w => wedgeDenominator ν (L w)
  let g : ℝ → ℝ := fun w => -sin (u (L w)) * A (L w)
  let d : ℝ := g 0
  let e : ℝ := -cos (u p) * A p ^ 2 - sin (u p) * B p
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have hL (w : ℝ) : HasDerivAt L s w := by
    dsimp [L]
    convert ((hasDerivAt_id w).const_mul s).const_add p using 1 <;> first | rfl | ring
  have hU (w : ℝ) : HasDerivAt (fun x => u (L x)) (A (L w)) w := by
    have h := (Real.hasDerivAt_arctan (L w)).comp w (hL w)
    have h' := h.const_mul (2 * ν)
    convert h' using 1 <;> first | rfl | (simp [A]; ring)
  have hden (w : ℝ) : HasDerivAt (fun x => 1 + L x ^ 2) (2 * L w * s) w := by
    convert (hasDerivAt_const w (1 : ℝ)).add ((hL w).pow 2) using 1 <;> first | rfl | ring
  have hA (w : ℝ) : HasDerivAt (fun x => A (L x)) (B (L w)) w := by
    have h := (hasDerivAt_const w (2 * ν * s)).div (hden w) (by positivity)
    convert h using 1 <;> first | rfl | (simp [B]; ring)
  have hdf (w : ℝ) : HasDerivAt f (g w) w := by
    have h := (wedgeDenominator_hasDerivAt ν (L w)).comp w (hL w)
    convert h using 1 <;> first | rfl | (simp [g, u, A]; ring)
  have hg (w : ℝ) : HasDerivAt g (-cos (u (L w)) * A (L w) ^ 2 - sin (u (L w)) * B (L w)) w := by
    have h := ((hU w).sin.neg).mul (hA w)
    convert h using 1 <;> first | rfl | (simp; ring)
  have hf : ContDiff ℝ 2 f := by
    dsimp [f, L, wedgeDenominator]
    exact (Real.contDiff_cos.comp (contDiff_const.mul (Real.contDiff_arctan.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))))).sub contDiff_const
  have hderiv : deriv f = g := funext fun w => (hdf w).deriv
  have hd : iteratedDeriv 1 f 0 = d := by
    rw [iteratedDeriv_one, hderiv]
  have he : iteratedDeriv 2 f 0 = e := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    simpa only [e, L, mul_zero, add_zero] using (hg 0).deriv
  have h0 : f 0 = 0 := by
    simp only [f, L, mul_zero, add_zero, hp]
    exact wedgeDenominator_offset hν
  have hup : u p = 2 * π - π * ν := by
    dsimp [u]
    rw [hp]
    exact offset_argument hν
  have hApos : 0 < A p := by
    dsimp [A]
    positivity
  have hd0 : d ≠ 0 := by
    dsimp [d, g, L]
    simp only [mul_zero, add_zero, hup, sin_two_pi_sub, neg_neg]
    exact mul_ne_zero (sin_opening_neg hν hν₂).ne hApos.ne'
  have hcot : cot (π * (ν - 1)) = cos (π * ν) / sin (π * ν) := by
    rw [cot_eq_cos_div_sin, show π * (ν - 1) = π * ν - π by ring,
      Real.cos_sub_pi, Real.sin_sub_pi]
    simp
  have hval : -(ν * sin (π * ν)) * e / (2 * d ^ 2) =
      (ν * cot (π * (ν - 1)) + p) / 2 := by
    simp only [d, g, L, mul_zero, add_zero, e, hup, sin_two_pi_sub, cos_two_pi_sub, neg_neg]
    rw [hcot]
    dsimp [A, B]
    field_simp [(sin_opening_neg hν hν₂).ne', hApos.ne', hs.ne', hν₀.ne']
    ring_nf
    field_simp [(sin_opening_neg hν hν₂).ne']
    rw [add_div]
    congr 1
    exact mul_div_cancel_left₀ p (by simpa only [mul_comm] using (sin_opening_neg hν hν₂).ne)
  have hfin := tendsto_simplePole_finitePart hf (N := ν * sin (π * ν)) h0 hd he hd0
  rw [hval] at hfin
  apply hfin.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  simp only [wedgeKernel, f, L]
  congr 1
  simp only [d, g, L, mul_zero, add_zero, hup, sin_two_pi_sub, neg_neg, A]
  field_simp [hd0, hs.ne', hw0]
  ring_nf
  exact mul_inv_cancel₀ (by simpa only [mul_comm] using (sin_opening_neg hν hν₂).ne)

/-- An insertion profile converges on the punctured neighborhood to its scale
times the angular bracket in the first integer coefficient. -/
theorem tendsto_insertionProfile {t : InsertionTerm} (ht : t.Centered) :
    Tendsto t.profile (𝓝[≠] 0)
      (𝓝 (t.scale * (t.value - (t.opening * cot (π * (t.opening - 1)) + t.offset) / 2))) := by
  let F : ℝ → ℝ := fun w => wedgeKernel t.opening (t.offset + t.slope * w) -
    (1 + t.offset ^ 2) / (2 * t.slope * w)
  let G : ℝ → ℝ := fun w => wedgeKernel t.opening (t.offset - t.slope * w) -
    (1 + t.offset ^ 2) / (2 * t.slope * (-w))
  let b : ℝ := (t.opening * cot (π * (t.opening - 1)) + t.offset) / 2
  have hp : Tendsto F (𝓝[≠] 0) (𝓝 b) :=
    tendsto_wedgeKernel_finitePart ht.opening_gt ht.opening_lt ht.offset_eq ht.slope_pos
  have hflip : Tendsto (fun x : ℝ => -x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => -x) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx h0
      exact hx (neg_eq_zero.mp h0)
  have hm : Tendsto G (𝓝[≠] 0) (𝓝 b) := by
    simpa only [G, F, Function.comp_def, mul_neg, ← sub_eq_add_neg] using hp.comp hflip
  have havg : Tendsto (fun w => (F w + G w) / 2) (𝓝[≠] 0) (𝓝 b) := by
    simpa only [add_self_div_two] using (hp.add hm).div_const 2
  have hlim : Tendsto (fun w => t.scale * (t.value - (F w + G w) / 2)) (𝓝[≠] 0)
      (𝓝 (t.scale * (t.value - b))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub havg)
  apply hlim.congr'
  apply Eventually.of_forall
  intro w
  dsimp [F, G]
  rw [InsertionTerm.profile]
  simp only [mul_neg, div_neg]
  ring

/-- The first integer coefficient of any germ is the punctured-neighborhood
limit of its profile. -/
theorem integerPowerGerm_coefficient_eq_of_tendsto {R b : ℝ} {c : ℕ → ℝ} {F : ℝ → ℝ}
    (hg : IntegerPowerGerm R c F) (hlim : Tendsto F (𝓝[≠] 0) (𝓝 b)) : c 1 = b := by
  obtain ⟨g, hg, hgF, hc⟩ := hg
  have hc1 := hc 0
  norm_num [iteratedDeriv_zero] at hc1
  rw [hc1]
  have hg0 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hg0 (hlim.congr' hgF.symm)

end HearingTetrahedra.FourContactData
