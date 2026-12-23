import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Basic

/-!
# A nonintegral exponent is not a meromorphic order

The reciprocal wedge denominator behaves like a constant times `ε ^ ν` when its argument
approaches the branch point `i` of the arctangent along `i (1 - ε)`. A meromorphic function
behaves like an integral power of `ε` along a segment, so the two cannot agree at arbitrarily
small `ε` when `ν` is not an integer.
-/

noncomputable section

open Filter Topology

namespace HearingTetrahedra.Wave.KeySeparation

/-- The reciprocal wedge denominator at the point `i (1 - ε)`; the constant `c` stands for
`cos (π ν)`. -/
def branchProfile (ν c ε : ℝ) : ℝ :=
  (Real.cosh (ν * Real.log (ε / (2 - ε))) - c)⁻¹

/-- The profile as a quotient with denominator tending to one, after multiplication by a
power of `ε`. -/
theorem branchProfile_mul_rpow {ν μ c ε : ℝ} (h0 : 0 < ε) (h1 : ε < 2) :
    branchProfile ν c ε * ε ^ (-μ) =
      2 * (ε / (2 - ε)) ^ (ν - μ) * (2 - ε) ^ (-μ) /
        (1 - 2 * c * (ε / (2 - ε)) ^ ν + ((ε / (2 - ε)) ^ ν) ^ 2) := by
  have h2 : 0 < 2 - ε := by linarith
  have hX : 0 < ε / (2 - ε) := div_pos h0 h2
  have hε : ε ^ (-μ) = (ε / (2 - ε)) ^ (-μ) * (2 - ε) ^ (-μ) := by
    rw [← Real.mul_rpow hX.le h2.le, div_mul_cancel₀ _ h2.ne']
  have hY : 0 < (ε / (2 - ε)) ^ ν := Real.rpow_pos_of_pos hX ν
  have hexp : Real.exp (ν * Real.log (ε / (2 - ε))) = (ε / (2 - ε)) ^ ν := by
    rw [Real.rpow_def_of_pos hX, mul_comm]
  have hprof : branchProfile ν c ε = 2 * (ε / (2 - ε)) ^ ν /
      (1 - 2 * c * (ε / (2 - ε)) ^ ν + ((ε / (2 - ε)) ^ ν) ^ 2) := by
    unfold branchProfile
    rw [Real.cosh_eq, Real.exp_neg, hexp, ← inv_div]
    field_simp
    ring
  rw [hprof, hε, sub_eq_add_neg ν μ, Real.rpow_add hX]
  ring

/-- The leading behaviour of the profile. The factor `0 ^ (ν - μ)` is one when the exponents
agree and zero when `μ < ν`. -/
theorem tendsto_branchProfile {ν μ : ℝ} (c : ℝ) (hν : 0 < ν) (h : μ ≤ ν) :
    Tendsto (fun ε : ℝ => branchProfile ν c ε * ε ^ (-μ)) (𝓝[>] 0)
      (𝓝 (2 * (0 : ℝ) ^ (ν - μ) * 2 ^ (-μ))) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 : Tendsto (fun ε : ℝ => 2 - ε) (𝓝[>] 0) (𝓝 2) := by
    simpa using hid.const_sub 2
  have hX : Tendsto (fun ε : ℝ => ε / (2 - ε)) (𝓝[>] 0) (𝓝 0) := by
    have hq := hid.div h2 (by norm_num)
    rw [zero_div] at hq
    exact hq
  have hY : Tendsto (fun ε : ℝ => (ε / (2 - ε)) ^ ν) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hν.ne'] using hX.rpow_const (p := ν) (Or.inr hν.le)
  have hZ := hX.rpow_const (p := ν - μ) (Or.inr (sub_nonneg.mpr h))
  have hW := h2.rpow_const (p := -μ) (Or.inl (by norm_num))
  have hD : Tendsto (fun ε : ℝ => 1 - 2 * c * (ε / (2 - ε)) ^ ν + ((ε / (2 - ε)) ^ ν) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hY.const_mul (2 * c)) |>.add (hY.pow 2)
  have hlim := ((hZ.const_mul 2).mul hW).div hD one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε hε
  exact (branchProfile_mul_rpow hε.1 hε.2).symm

/-- A nonconstant affine segment approaches its endpoint through the punctured
neighbourhood. -/
theorem tendsto_segment (z₀ : ℂ) {c : ℂ} (hc : c ≠ 0) (a : ℝ) (s : Set ℝ) (hs : a ∉ s) :
    Tendsto (fun ε : ℝ => z₀ + c * ε) (𝓝[s] a) (𝓝[≠] (z₀ + c * a)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun ε : ℝ => z₀ + c * (ε : ℂ) := by fun_prop
    exact (this.tendsto a).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    intro heq
    have h1 : (ε : ℂ) = a := mul_left_cancel₀ hc (add_left_cancel heq)
    exact hs (Complex.ofReal_injective h1 ▸ hε)

/-- A meromorphic function cannot agree, at arbitrarily small distances along a segment, with
a function asymptotic to a nonzero multiple of a nonintegral power. -/
theorem not_frequently_eq_of_nonintegral {f : ℂ → ℂ} {z₀ c : ℂ} (hf : MeromorphicAt f z₀)
    (hc : c ≠ 0) {φ : ℝ → ℝ} {ν C : ℝ} (hν : ∀ n : ℤ, ν ≠ n) (hC : C ≠ 0)
    (hφ : Tendsto (fun ε : ℝ => φ ε * ε ^ (-ν)) (𝓝[>] 0) (𝓝 C)) :
    ¬ ∃ᶠ ε : ℝ in 𝓝[>] 0, f (z₀ + c * ε) = φ ε := by
  have hp : Tendsto (fun ε : ℝ => z₀ + c * ε) (𝓝[>] 0) (𝓝[≠] z₀) := by
    simpa using tendsto_segment z₀ hc 0 (Set.Ioi 0) (by simp)
  rw [not_frequently]
  by_cases ht : meromorphicOrderAt f z₀ = ⊤
  · filter_upwards [hp.eventually (meromorphicOrderAt_eq_top_iff.mp ht), hφ.eventually_ne hC]
      with ε h0 h1 h2
    rw [h0] at h2
    have h3 : φ ε = 0 := by exact_mod_cast h2.symm
    exact h1 (by rw [h3, zero_mul])
  · obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_ne_top_iff hf).mp ht
    generalize (meromorphicOrderAt f z₀).untop₀ = n at hfg
    have hΨ : Tendsto (fun ε : ℝ => ‖c‖ ^ n * ‖g (z₀ + c * ε)‖) (𝓝[>] 0)
        (𝓝 (‖c‖ ^ n * ‖g z₀‖)) :=
      ((hg.continuousAt.tendsto.comp (hp.mono_right nhdsWithin_le_nhds)).norm).const_mul _
    have hΨ0 : ‖c‖ ^ n * ‖g z₀‖ ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ (norm_ne_zero_iff.mpr hc)) (norm_ne_zero_iff.mpr hg0)
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hkey : ∀ᶠ ε : ℝ in 𝓝[>] 0, f (z₀ + c * ε) = φ ε →
        |φ ε| = ε ^ (n : ℝ) * (‖c‖ ^ n * ‖g (z₀ + c * ε)‖) := by
      filter_upwards [hp.eventually hfg, self_mem_nhdsWithin] with ε h1 h2 h3
      have hε : (0 : ℝ) < ε := h2
      have h4 := congrArg norm (h3.symm.trans h1)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      rw [h4, add_sub_cancel_left, norm_smul, norm_zpow, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε, mul_zpow, Real.rpow_intCast]
      ring
    rcases lt_or_gt_of_ne (hν n) with hlt | hgt
    · have hpow : Tendsto (fun ε : ℝ => ε ^ ((n : ℝ) - ν)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hlt).ne'] using
          hid.rpow_const (p := (n : ℝ) - ν) (Or.inr (sub_pos.mpr hlt).le)
      have hdiff := hφ.abs.sub (hpow.mul hΨ)
      rw [zero_mul, sub_zero] at hdiff
      filter_upwards [hkey, hdiff.eventually_ne (abs_ne_zero.mpr hC), self_mem_nhdsWithin]
        with ε h1 h2 h3 h4
      have hε : (0 : ℝ) < ε := h3
      apply h2
      rw [abs_mul, h1 h4, abs_of_pos (Real.rpow_pos_of_pos hε _), sub_eq_add_neg (n : ℝ) ν,
        Real.rpow_add hε]
      ring
    · have hpow : Tendsto (fun ε : ℝ => ε ^ (ν - (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hgt).ne'] using
          hid.rpow_const (p := ν - (n : ℝ)) (Or.inr (sub_pos.mpr hgt).le)
      have hdiff := (hpow.mul hφ.abs).sub hΨ
      rw [zero_mul, zero_sub] at hdiff
      filter_upwards [hkey, hdiff.eventually_ne (neg_ne_zero.mpr hΨ0), self_mem_nhdsWithin]
        with ε h1 h2 h3 h4
      have hε : (0 : ℝ) < ε := h3
      apply h2
      rw [abs_mul, h1 h4, abs_of_pos (Real.rpow_pos_of_pos hε _)]
      have hone : ε ^ (ν - (n : ℝ)) * (ε ^ (n : ℝ) * ε ^ (-ν)) = 1 := by
        rw [← Real.rpow_add hε, ← Real.rpow_add hε]
        convert Real.rpow_zero ε using 2
        ring
      linear_combination (‖c‖ ^ n * ‖g (z₀ + c * ε)‖) * hone

end HearingTetrahedra.Wave.KeySeparation
