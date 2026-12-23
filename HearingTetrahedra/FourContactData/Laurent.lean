import Mathlib.Analysis.Calculus.Taylor

/-!
# The finite part of a simple pole

For a twice continuously differentiable function `f` with a simple zero at the
origin, this module computes the constant term after subtracting the principal
part of `N / f`.  The proof uses the second-order Peano Taylor remainder and
an exact algebraic simplification away from the origin.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open Filter Set
open scoped Topology

/-- The second Taylor polynomial at zero, written with the first two iterated
derivatives. -/
theorem taylorWithinEval_two {f : ℝ → ℝ} (d e : ℝ)
    (h0 : f 0 = 0) (hd : iteratedDeriv 1 f 0 = d) (he : iteratedDeriv 2 f 0 = e) (x : ℝ) :
    taylorWithinEval f 2 Set.univ 0 x = d * x + e / 2 * x ^ 2 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, h0, hd, he, iteratedDerivWithin_univ,
    iteratedDeriv_zero, Nat.factorial, smul_eq_mul]
  ring

/-- The second-order remainder divided by `x^2` tends to the second derivative
coefficient. -/
theorem tendsto_sub_linear_div_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (d e : ℝ)
    (h0 : f 0 = 0) (hd : iteratedDeriv 1 f 0 = d) (he : iteratedDeriv 2 f 0 = e) :
    Tendsto (fun x => (f x - d * x) / x ^ 2) (𝓝[≠] 0) (𝓝 (e / 2)) := by
  have h := Real.taylor_tendsto (f := f) (x₀ := 0) (n := 2)
    convex_univ (Set.mem_univ 0) hf.contDiffOn
  have hzero : Tendsto (fun x => (f x - d * x - e / 2 * x ^ 2) / x ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have h' := h.mono_left (nhdsWithin_mono 0 (Set.subset_univ {0}ᶜ))
    simpa only [taylorWithinEval_two d e h0 hd he, sub_zero, nhdsWithin_univ, sub_sub] using h'
  have heq : (fun x => (f x - d * x - e / 2 * x ^ 2) / x ^ 2) =ᶠ[𝓝[≠] 0]
      fun x => (f x - d * x) / x ^ 2 - e / 2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    field_simp [hx0]
  simpa [sub_add_cancel] using (hzero.congr' heq).add_const (e / 2)

/-- The finite part of a simple pole.  If `f 0 = 0`, the first derivative is
`d ≠ 0`, and the second derivative is `e`, then `N / f x - N / (d * x)` tends
to `-N * e / (2 * d^2)` on the punctured neighbourhood. -/
theorem tendsto_simplePole_finitePart {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {N d e : ℝ}
    (h0 : f 0 = 0) (hd : iteratedDeriv 1 f 0 = d) (he : iteratedDeriv 2 f 0 = e)
    (hd0 : d ≠ 0) :
    Tendsto (fun x => N / f x - N / (d * x)) (𝓝[≠] 0)
      (𝓝 (-N * e / (2 * d ^ 2))) := by
  let r : ℝ → ℝ := fun x => (f x - d * x) / x ^ 2
  have hr : Tendsto r (𝓝[≠] 0) (𝓝 (e / 2)) :=
    tendsto_sub_linear_div_sq hf d e h0 hd he
  have hden (x : ℝ) (hx : x ≠ 0) : d + x * r x = f x / x := by
    dsimp only [r]
    field_simp [hx]
    ring
  have hfrac : Tendsto (fun x => f x / x) (𝓝[≠] 0) (𝓝 d) := by
    have hlim : Tendsto (fun x => d + x * r x) (𝓝[≠] 0) (𝓝 (d + 0 * (e / 2))) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hr)
    simpa using hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hden x hx)
  have hlimden : Tendsto (fun x => d * (d + x * r x)) (𝓝[≠] 0) (𝓝 (d * d)) := by
    have hinner : Tendsto (fun x => d + x * r x) (𝓝[≠] 0) (𝓝 d) := by
      simpa using tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hr)
    exact tendsto_const_nhds.mul hinner
  have hlim : Tendsto (fun x => -N * r x / (d * (d + x * r x))) (𝓝[≠] 0)
      (𝓝 (-N * (e / 2) / (d * d))) :=
    (tendsto_const_nhds.mul hr).div hlimden (mul_ne_zero hd0 hd0)
  have heq : (fun x => N / f x - N / (d * x)) =ᶠ[𝓝[≠] 0]
      fun x => -N * r x / (d * (d + x * r x)) := by
    filter_upwards [self_mem_nhdsWithin, hfrac.eventually_ne hd0] with x hx hfx
    have hfn : f x ≠ 0 := by
      intro h
      apply hfx
      rw [h, zero_div]
    have hx0 : x ≠ 0 := hx
    rw [hden x hx0]
    dsimp only [r]
    field_simp [hx0, hfn, hd0]
    ring
  have hval : -N * (e / 2) / (d * d) = -N * e / (2 * d ^ 2) := by ring
  rw [← hval]
  exact hlim.congr' heq.symm

end HearingTetrahedra.FourContactData
