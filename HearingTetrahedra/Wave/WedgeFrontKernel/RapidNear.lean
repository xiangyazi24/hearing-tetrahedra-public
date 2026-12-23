import HearingTetrahedra.Wave.WedgeFrontKernel.LocalDecay

/-!
# Rapid decay near one parameter

Functions of a parameter and a frequency that are smaller than every power of the frequency,
uniformly near one value of the parameter.
-/

noncomputable section

open Filter Function Set
open scoped Topology

namespace HearingTetrahedra.Wave.WedgeFrontKernel

variable {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']

/-- Decay faster than every power of the frequency, uniformly for parameters near `p₀`. -/
def RapidNear (p₀ : P) (f : P → ℝ → ℂ) : Prop :=
  ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ K : ℝ, 0 < K → ‖f p K‖ ≤ C / K ^ N

/-- Rapid decay only depends on the function near `p₀`. -/
theorem RapidNear.congr {p₀ : P} {f g : P → ℝ → ℂ} (hf : RapidNear p₀ f)
    (h : ∀ᶠ p in 𝓝 p₀, ∀ K : ℝ, 0 < K → g p K = f p K) : RapidNear p₀ g := by
  obtain ⟨U, hU, h1⟩ := hf
  refine ⟨_, inter_mem hU h, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 N
  refine ⟨C, hC, fun p hp K hK => ?_⟩
  rw [hp.2 K hK]
  exact h2 p hp.1 K hK

/-- Sums of rapidly decaying functions. -/
theorem RapidNear.add {p₀ : P} {f g : P → ℝ → ℂ} (hf : RapidNear p₀ f) (hg : RapidNear p₀ g) :
    RapidNear p₀ fun p K => f p K + g p K := by
  obtain ⟨U, hU, h1⟩ := hf
  obtain ⟨V, hV, h2⟩ := hg
  refine ⟨_, inter_mem hU hV, fun N => ?_⟩
  obtain ⟨C, hC, h3⟩ := h1 N
  obtain ⟨D, hD, h4⟩ := h2 N
  refine ⟨C + D, add_nonneg hC hD, fun p hp K hK => (norm_add_le _ _).trans ?_⟩
  rw [add_div]
  exact add_le_add (h3 p hp.1 K hK) (h4 p hp.2 K hK)

/-- Products of a rapidly decaying function with a function of polynomial growth. -/
theorem RapidNear.mul_growth {p₀ : P} {f : P → ℝ → ℂ} (hf : RapidNear p₀ f) {c : ℝ → ℂ} {D : ℝ}
    {m : ℕ} (hc : ∀ K : ℝ, 0 < K → ‖c K‖ ≤ D * K ^ m) : RapidNear p₀ fun p K => c K * f p K := by
  obtain ⟨U, hU, h1⟩ := hf
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hc 1 one_pos)
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 (m + N)
  refine ⟨D * C, mul_nonneg hD hC, fun p hp K hK => ?_⟩
  rw [norm_mul]
  calc _ ≤ D * K ^ m * (C / K ^ (m + N)) :=
        mul_le_mul (hc K hK) (h2 p hp K hK) (norm_nonneg _) (by positivity)
    _ = D * C / K ^ N := by
        rw [pow_add]
        field_simp

/-- Constant multiples of rapidly decaying functions. -/
theorem RapidNear.const_mul {p₀ : P} {f : P → ℝ → ℂ} (hf : RapidNear p₀ f) (c : ℂ) :
    RapidNear p₀ fun p K => c * f p K :=
  hf.mul_growth (c := fun _ => c) (D := ‖c‖) (m := 0) fun K _ => by simp

/-- Differences of rapidly decaying functions. -/
theorem RapidNear.sub {p₀ : P} {f g : P → ℝ → ℂ} (hf : RapidNear p₀ f) (hg : RapidNear p₀ g) :
    RapidNear p₀ fun p K => f p K - g p K :=
  (hf.add (hg.const_mul (-1))).congr (Eventually.of_forall fun p K _ => by ring)

/-- Pullback of rapid decay by a continuous map of parameters. -/
theorem RapidNear.comp {p₀ : P} {m : P' → P} {x₀ : P'} (hm : ContinuousAt m x₀)
    (h0 : m x₀ = p₀) {f : P → ℝ → ℂ} (hf : RapidNear p₀ f) : RapidNear x₀ fun x K => f (m x) K := by
  subst h0
  obtain ⟨U, hU, h1⟩ := hf
  refine ⟨m ⁻¹' U, hm hU, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 N
  exact ⟨C, hC, fun x hx K hK => h2 (m x) hx K hK⟩

/-- Rapid decay near every point of a compact family of parameters is uniform. -/
theorem exists_compact_rapid {Θ : Type*} [TopologicalSpace Θ] {p₀ : P} {S : Set Θ}
    (hS : IsCompact S) {f : P × Θ → ℝ → ℂ}
    (h : ∀ θ ∈ S, ∃ U ∈ 𝓝 (p₀, θ), ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ U, z.2 ∈ S → ∀ K : ℝ, 0 < K → ‖f z K‖ ≤ C / K ^ N) :
    ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ U, ∀ θ ∈ S, ∀ K : ℝ, 0 < K → ‖f (p, θ) K‖ ≤ C / K ^ N := by
  have h1 : ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ θ ∈ S, θ ∈ S →
      ∀ K : ℝ, 0 < K → ‖f (p, θ) K‖ ≤ C / K ^ N := by
    refine hS.induction_on (p := fun T : Set Θ => ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ U, ∀ θ ∈ T, θ ∈ S → ∀ K : ℝ, 0 < K → ‖f (p, θ) K‖ ≤ C / K ^ N) ?_ ?_ ?_ ?_
    · exact ⟨univ, univ_mem, fun N => ⟨0, le_rfl, fun p _ θ hθ => (notMem_empty θ hθ).elim⟩⟩
    · rintro T T' hT ⟨U, hU, h2⟩
      refine ⟨U, hU, fun N => ?_⟩
      obtain ⟨C, hC, h3⟩ := h2 N
      exact ⟨C, hC, fun p hp θ hθ => h3 p hp θ (hT hθ)⟩
    · rintro T T' ⟨U, hU, h2⟩ ⟨U', hU', h2'⟩
      refine ⟨_, inter_mem hU hU', fun N => ?_⟩
      obtain ⟨C, hC, h3⟩ := h2 N
      obtain ⟨C', -, h3'⟩ := h2' N
      refine ⟨max C C', le_max_of_le_left hC, fun p hp θ hθ hS K hK => ?_⟩
      rcases hθ with hθ | hθ
      · exact (h3 p hp.1 θ hθ hS K hK).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (h3' p hp.2 θ hθ hS K hK).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro θ hθ
      obtain ⟨U, hU, h2⟩ := h θ hθ
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hU
      refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, V, hV, fun N => ?_⟩
      obtain ⟨C, hC, h3⟩ := h2 N
      exact ⟨C, hC, fun p hp θ' hθ' hS => h3 (p, θ') (hVW ⟨hp, hθ'⟩) hS⟩
  obtain ⟨U, hU, h2⟩ := h1
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 N
  exact ⟨C, hC, fun p hp θ hθ => h3 p hp θ hθ hθ⟩

end HearingTetrahedra.Wave.WedgeFrontKernel
