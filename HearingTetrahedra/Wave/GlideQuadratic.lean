import HearingTetrahedra.Wave.HalfSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Quadratic phase with a compact smooth amplitude

We use the Fourier convention with kernel `exp (-2π i x ξ)`. Multiplying the
oscillatory integral by the principal square root of `i K` leaves an ordinary
Taylor expansion in `π / K`. The coefficients are absolutely convergent
moments of the inverse Fourier transform of the amplitude. The proof also
applies to amplitudes that are not even.
-/

noncomputable section

open Complex Filter MeasureTheory Real
open scoped FourierTransform Topology BigOperators SchwartzMap ContDiff

namespace HearingTetrahedra.Wave.QuadraticPhase

/-- The Gaussian with Fourier parameter `z`, including oscillatory boundary values. -/
def kernel (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-(Real.pi : ℂ) * z * (x : ℂ) ^ 2)

/-- Pairing a Gaussian or chirp with an amplitude; no undamped constant amplitude is used. -/
def pairing (z : ℂ) (a : ℝ → ℂ) : ℂ := ∫ x : ℝ, kernel z x * a x

private theorem kernel_norm_le {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) : ‖kernel z x‖ ≤ 1 := by
  rw [kernel, Complex.norm_exp, Real.exp_le_one_iff]
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, zero_mul, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hz) (sq_nonneg x)

private theorem kernel_integrable {z : ℂ} (hz : 0 < z.re) :
    Integrable (kernel z) := by
  have hp : 0 < ((Real.pi : ℂ) * z).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hz
  unfold kernel
  simpa [neg_mul] using integrable_cexp_quadratic hp 0 0

private theorem pairing_limit {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {z : J → ℂ} {b : ℂ} (hz : Tendsto z l (𝓝 b)) (hr : ∀ᶠ j in l, 0 ≤ (z j).re)
    (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun j => pairing (z j) g) l (𝓝 (pairing b g)) := by
  unfold pairing
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖g x‖)
  · exact .of_forall fun j =>
      ((show Continuous (kernel (z j)) by unfold kernel; fun_prop).mul g.continuous).aestronglyMeasurable
  · filter_upwards [hr] with j hj
    exact .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (kernel_norm_le hj x)
  · exact g.integrable.norm
  · exact .of_forall fun x =>
      ((show Continuous (fun y : ℂ => kernel y x) by unfold kernel; fun_prop).continuousAt.tendsto.comp hz).mul_const _

private theorem gaussian_transpose {z : ℂ} (hz : 0 < z.re) (g : SchwartzMap ℝ ℂ) :
    z ^ (1 / 2 : ℂ) * pairing z (𝓕 g : SchwartzMap ℝ ℂ) = pairing z⁻¹ g := by
  have hdual : (𝓕 (kernel z) : ℝ → ℂ) = fun x => (z ^ (1 / 2 : ℂ))⁻¹ * kernel z⁻¹ x := by
    unfold kernel
    simpa [div_eq_mul_inv, neg_mul] using fourier_gaussian_pi hz
  have hflip :
      (∫ x : ℝ, (𝓕 (kernel z) : ℝ → ℂ) x * g x) =
        ∫ x : ℝ, kernel z x * (𝓕 g : SchwartzMap ℝ ℂ) x := by
    simpa [SchwartzMap.fourier_coe, smul_eq_mul] using!
      (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) continuous_fourierChar continuous_inner (kernel_integrable hz) g.integrable)
  have hn : z ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (fun h => by subst z; simp at hz))
  rw [hdual] at hflip
  simp only [mul_assoc, integral_const_mul] at hflip
  change z ^ (1 / 2 : ℂ) * (∫ x : ℝ, kernel z x * (𝓕 g : SchwartzMap ℝ ℂ) x) = _
  rw [← hflip, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] ; rfl

/-- The exact Fresnel transform on a Schwartz test. The equality on the
imaginary axis is the dominated boundary limit from the right half-plane. -/
theorem chirp_transpose {K : ℝ} (hK : 0 < K) (g : SchwartzMap ℝ ℂ) :
    (I * (K : ℂ)) ^ (1 / 2 : ℂ) * pairing (I * K) (𝓕 g : SchwartzMap ℝ ℂ) =
      pairing (I * K)⁻¹ g := by
  let b : ℂ := I * K
  let z : ℝ → ℂ := fun r => (r : ℂ) + b
  have him : b.im = K := by simp [b, Complex.mul_im]
  have hre : b.re = 0 := by simp [b, Complex.mul_re]
  have hb : b ≠ 0 := fun h => hK.ne' (by simpa [h] using him.symm)
  have hs : b ∈ Complex.slitPlane := Or.inr (by rw [him]; exact hK.ne')
  have hz : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    simpa [z] using ((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).add_const b
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (z r).re := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [z, hre] using (show 0 < r from hr)
  have hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ ((z r)⁻¹).re := by
    filter_upwards [hpos] with r hr
    rw [Complex.inv_re]
    exact div_nonneg hr.le (Complex.normSq_nonneg _)
  have hpow := (_root_.continuousAt_cpow_const (b := (1 / 2 : ℂ)) hs).tendsto.comp hz
  have hleft := hpow.mul (pairing_limit hz (hpos.mono fun _ h => h.le) (𝓕 g))
  have hright := pairing_limit (hz.inv₀ hb) hi g
  apply tendsto_nhds_unique hleft
  exact hright.congr' (hpos.mono fun r hr => (gaussian_transpose hr g).symm)
 
private def tpoly (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, z ^ j / (j.factorial : ℂ)

/-- A Taylor bound on the entire imaginary axis. It has no exponential
factor, so it can be integrated against a Schwartz function. -/
theorem imaginary_taylor_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = 0 →
      ‖z.exp - tpoly n z‖ ≤ C * ‖z‖ ^ n := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, zero_le_one, fun z hz => by simp [tpoly, Complex.norm_exp, hz]⟩
  let A : ℝ := (n.succ : ℝ) * ((n.factorial : ℝ) * n)⁻¹
  refine ⟨max A (1 + n), le_trans (by positivity : 0 ≤ (1 + n : ℝ)) (le_max_right _ _), ?_⟩
  intro z hz
  by_cases hsmall : ‖z‖ ≤ 1
  · calc
      ‖z.exp - tpoly n z‖ ≤ ‖z‖ ^ n * A := Complex.exp_bound hsmall (Nat.pos_of_ne_zero hn)
      _ ≤ max A (1 + n) * ‖z‖ ^ n := by
        rw [mul_comm (‖z‖ ^ n) A]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h1 := le_of_lt (lt_of_not_ge hsmall)
    have he : ‖z.exp‖ = 1 := by simp [Complex.norm_exp, hz]
    have hsum : ‖tpoly n z‖ ≤ (n : ℝ) * ‖z‖ ^ n := by
      calc
        ‖tpoly n z‖ ≤ ∑ j ∈ Finset.range n, ‖z ^ j / (j.factorial : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, ‖z‖ ^ n := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_div, norm_pow, Complex.norm_natCast]
          have hjf : 1 ≤ j.factorial := Nat.factorial_pos j
          have hf : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast hjf
          exact (div_le_self (by positivity) hf).trans
            (pow_le_pow_right₀ h1 (Finset.mem_range.mp hj).le)
        _ = _ := by simp
    calc
      ‖z.exp - tpoly n z‖ ≤ ‖z.exp‖ + ‖tpoly n z‖ := norm_sub_le _ _
      _ ≤ (1 + (n : ℝ)) * ‖z‖ ^ n := by
        rw [he, add_mul, one_mul]
        exact add_le_add (one_le_pow₀ h1) hsum
      _ ≤ max A (1 + n) * ‖z‖ ^ n := by
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private def v (x : ℝ) : ℂ := I * (x : ℂ) ^ 2

private lemma vn (x : ℝ) : ‖v x‖ = ‖x‖ ^ 2 := by simp [v]

private def weight (j : ℕ) (x : ℝ) : ℂ := v x ^ j / (j.factorial : ℂ)

/-- The moments giving the stationary coefficients; the zeroth moment is
the amplitude at zero by Fourier inversion. -/
def moment (g : SchwartzMap ℝ ℂ) (j : ℕ) : ℂ := ∫ x : ℝ, weight j x * g x

private theorem int_weight (g : SchwartzMap ℝ ℂ) (j : ℕ) :
    Integrable (fun x : ℝ => weight j x * g x) := by
  have hh : Integrable (fun x : ℝ => (‖x‖ ^ (2*j) * ‖g x‖) / j.factorial) :=
    (g.integrable_pow_mul volume (2*j)).div_const _
  apply hh.mono'
  · exact ((show Continuous (weight j) by unfold weight v; fun_prop).mul g.continuous).aestronglyMeasurable
  · exact .of_forall fun x => by
      simp only [weight, norm_mul, norm_div, norm_pow, vn, ← pow_mul, Complex.norm_natCast]
      rw [div_mul_eq_mul_div]

private def oscill (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * v x)

private lemma re_tv (t x : ℝ) : ((t : ℂ) * v x).re = 0 := by
  simp [v, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]

private theorem osc_integrable (t : ℝ) (g : SchwartzMap ℝ ℂ) :
    Integrable (fun x : ℝ => oscill t x * g x) := by
  apply g.integrable.norm.mono'
  · exact ((show Continuous (oscill t) by unfold oscill v; fun_prop).mul g.continuous).aestronglyMeasurable
  · exact .of_forall fun x => by
      change ‖oscill t x * g x‖ ≤ ‖g x‖
      rw [norm_mul, oscill, Complex.norm_exp, re_tv, Real.exp_zero, one_mul]

private theorem dual_expansion (n : ℕ) (g : SchwartzMap ℝ ℂ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ,
      ‖(∫ x : ℝ, oscill t x * g x) -
        ∑ j ∈ Finset.range n, (t : ℂ)^j * moment g j‖ ≤ D * |t| ^ n := by
  obtain ⟨C, hC, hR⟩ := imaginary_taylor_bound n
  let W := fun x : ℝ => ‖x‖ ^ (2*n) * ‖g x‖
  have hW : Integrable W := g.integrable_pow_mul volume (2*n)
  refine ⟨C * ∫ x : ℝ, W x, mul_nonneg hC (integral_nonneg fun x => by dsimp [W]; positivity), ?_⟩
  intro t
  let A := fun (j : ℕ) (x : ℝ) => (t : ℂ)^j * (weight j x * g x)
  have hA (j : ℕ) : Integrable (A j) := (int_weight g j).const_mul _
  have hP (x : ℝ) : tpoly n ((t : ℂ) * v x) * g x = ∑ j ∈ Finset.range n, A j x := by
    simp only [tpoly, Finset.sum_mul, mul_pow, A, weight]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hInt : (∫ x : ℝ, ∑ j ∈ Finset.range n, A j x) =
      ∑ j ∈ Finset.range n, (t : ℂ)^j * moment g j := by
    rw [integral_finsetSum _ fun j _ => hA j]
    simp only [A, integral_const_mul, moment]
  rw [← hInt, ← integral_sub (osc_integrable t g) (integrable_finsetSum _ fun j _ => hA j)]
  calc
    _ ≤ ∫ x : ℝ, (C * |t| ^ n) * W x := by
      apply norm_integral_le_of_norm_le (hW.const_mul _)
      exact .of_forall fun x => by
        rw [← hP x, ← sub_mul, norm_mul]
        calc
          _ ≤ (C * ‖(t : ℂ) * v x‖ ^ n) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (hR _ (re_tv t x)) (norm_nonneg _)
          _ = (C * |t| ^ n) * W x := by
            simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, vn, mul_pow, ← pow_mul]
            ring
    _ = _ := by rw [integral_const_mul]; ring

/-- A finite expansion to every order for the quadratic-phase integral.
The right-hand side decays as `K^(-n)` after multiplication by the indicated
Fresnel factor. In the unnormalized integral the decay gains another half
power. The same moments work for every truncation order. -/
theorem schwartz_expansion (a : SchwartzMap ℝ ℂ) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K : ℝ, 0 < K →
      ‖(I * (K : ℂ)) ^ (1 / 2 : ℂ) * pairing (I * K) a -
        ∑ j ∈ Finset.range n, ((Real.pi / K : ℝ) : ℂ)^j * moment (𝓕⁻ a) j‖
          ≤ D * |Real.pi / K| ^ n := by
  let g : SchwartzMap ℝ ℂ := 𝓕⁻ a
  obtain ⟨D, hD, h⟩ := dual_expansion n g
  refine ⟨D, hD, fun K hK => ?_⟩
  have ht := chirp_transpose hK g
  have hfg : (𝓕 g : SchwartzMap ℝ ℂ) = a := FourierTransform.fourier_fourierInv_eq a
  rw [hfg] at ht
  rw [ht]
  have heq (x : ℝ) : kernel (I * (K : ℂ))⁻¹ x = oscill (Real.pi / K) x := by
    unfold kernel oscill v
    congr 1
    push_cast
    rw [mul_inv_rev, Complex.inv_I]
    ring
  simpa only [pairing, heq, g] using h (Real.pi / K)

/-- The leading moment of the inverse Fourier transform is the value at zero. -/
theorem moment_zero (a : SchwartzMap ℝ ℂ) : moment (𝓕⁻ a) 0 = a 0 := by
  let g : SchwartzMap ℝ ℂ := 𝓕⁻ a
  have hg : (𝓕 g : SchwartzMap ℝ ℂ) = a := FourierTransform.fourier_fourierInv_eq a
  have h0 : (∫ x : ℝ, g x) = (𝓕 g : SchwartzMap ℝ ℂ) 0 := by
    change _ = (𝓕 (g : ℝ → ℂ) : ℝ → ℂ) 0
    simp [Real.fourier_real_eq_integral_exp_smul]
  simpa [moment, weight, g] using h0.trans (congrArg (fun u : SchwartzMap ℝ ℂ => u 0) hg)

end HearingTetrahedra.Wave.QuadraticPhase
