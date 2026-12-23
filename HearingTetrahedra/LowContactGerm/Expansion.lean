import HearingTetrahedra.LowContactGerm.WedgeComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Expansions at a branch point along a vertical segment

Below a point `z₀` an analytic function is affine up to second order, and the
angular kernel with reciprocal opening `ν` at its branch point has the term
`x ^ ν` with a negative coefficient. The coefficient of `x ^ μ` with
`1 < μ < 2` is well defined and additive.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter Set LowContact
open scoped Topology Real

/-- Along the vertical segment below `z₀`, `f` is an affine function plus `c x ^ μ` up to
smaller terms. -/
def Expansion (f : ℂ → ℂ) (z₀ : ℂ) (μ : ℝ) (c : ℂ) : Prop :=
  ∃ a b : ℂ, Tendsto (fun x : ℝ => (f (z₀ - x * Complex.I) - a - b * x) / ((x ^ μ : ℝ) : ℂ))
    (𝓝[>] 0) (𝓝 c)

variable {f g : ℂ → ℂ} {z₀ : ℂ} {μ : ℝ} {c d : ℂ}

theorem Expansion.add (hf : Expansion f z₀ μ c) (hg : Expansion g z₀ μ d) :
    Expansion (fun z => f z + g z) z₀ μ (c + d) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨a', b', h'⟩ := hg
  refine ⟨a + a', b + b', (h.add h').congr fun x => ?_⟩
  rw [← add_div]
  congr 1
  ring

theorem Expansion.const_mul (hf : Expansion f z₀ μ c) (k : ℂ) :
    Expansion (fun z => k * f z) z₀ μ (k * c) := by
  obtain ⟨a, b, h⟩ := hf
  refine ⟨k * a, k * b, (h.const_mul k).congr fun x => ?_⟩
  rw [← mul_div_assoc]
  congr 1
  ring

theorem expansion_const (k : ℂ) : Expansion (fun _ => k) z₀ μ 0 :=
  ⟨k, 0, by simp⟩

theorem expansion_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ι → ℂ}
    (h : ∀ i ∈ s, Expansion (f i) z₀ μ (c i)) :
    Expansion (fun z => ∑ i ∈ s, f i z) z₀ μ (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using expansion_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem power_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => ((x ^ s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun x : ℝ => x ^ s) 0 := Real.continuousAt_rpow_const 0 s (Or.inr hs.le)
  have h1 := h.tendsto
  rw [Real.zero_rpow hs.ne'] at h1
  have h2 := (Complex.continuous_ofReal.tendsto 0).comp
    (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  rwa [Complex.ofReal_zero] at h2

/-- The coefficient of the power is determined when the exponent is between one and two. -/
theorem Expansion.eq_zero (hμ : 1 < μ) (h : Expansion f z₀ μ c) {k : ℂ}
    (hf : ∀ᶠ x : ℝ in 𝓝[>] 0, f (z₀ - x * Complex.I) = k) : c = 0 := by
  obtain ⟨a, b, h⟩ := h
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h1 : Tendsto (fun x : ℝ => (k - a - b * x) / ((x ^ μ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 c) := by
    refine h.congr' ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have hx0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Complex.ofReal_zero] at this
  have hka : k - a = 0 := by
    have h2 : Tendsto (fun x : ℝ => k - a - b * x) (𝓝[>] 0) (𝓝 (c * 0)) := by
      refine (h1.mul (power_tendsto (by linarith : 0 < μ))).congr' ?_
      filter_upwards [hpos] with x hx
      rw [div_mul_cancel₀]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx μ).ne'
    have h3 : Tendsto (fun x : ℝ => k - a - b * x) (𝓝[>] 0) (𝓝 (k - a - b * 0)) :=
      tendsto_const_nhds.sub (hx0.const_mul b)
    have := tendsto_nhds_unique h2 h3
    simpa using this.symm
  have hb : b = 0 := by
    have h2 : Tendsto (fun _ : ℝ => -b) (𝓝[>] 0) (𝓝 (c * 0)) := by
      refine (h1.mul (power_tendsto (by linarith : 0 < μ - 1))).congr' ?_
      filter_upwards [hpos] with x hx
      have h4 : ((x ^ μ : ℝ) : ℂ) = ((x ^ (μ - 1) : ℝ) : ℂ) * x := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
      have h5 : ((x ^ (μ - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
      have h6 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      rw [h4, hka]
      field_simp
      ring
    have := tendsto_nhds_unique h2 tendsto_const_nhds
    simpa using this.symm
  rw [hka, hb] at h1
  simp only [zero_mul, sub_zero, zero_div] at h1
  exact (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- An analytic function has no term with an exponent below two. -/
theorem expansion_analytic (hμ : μ < 2) (hf : AnalyticAt ℂ f z₀) : Expansion f z₀ μ 0 := by
  have h1 := dslope_analyticAt hf
  have h2 := (dslope_analyticAt h1).continuousAt
  refine ⟨f z₀, -(dslope f z₀ z₀ * Complex.I), ?_⟩
  have hline : Tendsto (fun x : ℝ => z₀ - x * Complex.I) (𝓝[>] 0) (𝓝 z₀) := by
    have h : Continuous fun x : ℝ => z₀ - x * Complex.I := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := ((h2.tendsto.comp hline).const_mul (-1)).mul (power_tendsto (by linarith : 0 < 2 - μ))
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have a := sub_smul_dslope f z₀ (z₀ - x * Complex.I)
  have b := sub_smul_dslope (dslope f z₀) z₀ (z₀ - x * Complex.I)
  rw [smul_eq_mul] at a b
  have e : ((x ^ (2 - μ) : ℝ) : ℂ) = (x : ℂ) ^ 2 / ((x ^ μ : ℝ) : ℂ) := by
    rw [Real.rpow_sub hx', Real.rpow_two]
    push_cast
    rfl
  rw [e, ← mul_div_assoc, Function.comp_apply]
  congr 1
  have hI := Complex.I_sq
  linear_combination a - (x : ℂ) * Complex.I * b -
    (x : ℂ) ^ 2 * dslope (dslope f z₀) z₀ (z₀ - x * Complex.I) * hI

/-- The singular part of the kernel at its branch point. -/
theorem expansion_branch {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) (hμ : μ ≤ ν) {Y : ℂ → ℂ}
    (hY : ∀ x : ℝ, Y (z₀ - x * Complex.I) = ((1 - D * x : ℝ) : ℂ) * Complex.I) :
    Expansion (fun z => complexKernel ν (Y z)) z₀ μ
      ((if μ = ν then 2 * ν * Real.sin (π * ν) * (D / 2) ^ ν else 0 : ℝ) : ℂ) := by
  obtain ⟨k, hk, ek⟩ := complexKernel_branch hν hD
  refine ⟨0, 0, ?_⟩
  have h : Tendsto (fun x : ℝ => x ^ (ν - μ) * k x) (𝓝[>] 0)
      (𝓝 (if μ = ν then 2 * ν * Real.sin (π * ν) * (D / 2) ^ ν else 0)) := by
    split_ifs with he
    · simpa only [he, sub_self, Real.rpow_zero, one_mul] using hk
    · have hpos : 0 < ν - μ := sub_pos.mpr (lt_of_le_of_ne hμ he)
      have h1 : ContinuousAt (fun x : ℝ => x ^ (ν - μ)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hpos.le)
      have h2 := h1.tendsto
      rw [Real.zero_rpow hpos.ne'] at h2
      have h3 := (h2.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul hk
      rwa [zero_mul] at h3
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards [ek, self_mem_nhdsWithin] with x h1 h2
  rw [hY, h1, sub_zero, zero_mul, sub_zero, ← Complex.ofReal_div, Function.comp_apply]
  congr 1
  rw [Real.rpow_sub h2]
  ring

end HearingTetrahedra.LowContactGerm
