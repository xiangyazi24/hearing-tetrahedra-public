import HearingTetrahedra.Wave.WedgeFrontKernel.RapidNear

/-!
# Decay in the frequency and in the angular order

An oscillatory integral whose phase is a combination of a frequency and an angular order decays
faster than every power of their sum, if no convex combination of the two phases has a critical
point on the support of the amplitude. Sums over the angular orders of such integrals decay
faster than every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

section Rapid

variable {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']

/-- Decay faster than every power of the sum of the angular order and the frequency,
uniformly for parameters near `p₀`. The arguments are the parameter, the order and the
frequency. -/
def OrderRapid (p₀ : P) (f : P → ℝ → ℝ → ℂ) : Prop :=
  ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ μ : ℝ, 0 ≤ μ → ∀ K : ℝ, 0 < K →
    ‖f p μ K‖ ≤ C / (K + μ) ^ N

/-- Rapid decay only depends on the function near `p₀`. -/
theorem OrderRapid.congr {p₀ : P} {f g : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f)
    (h : ∀ᶠ p in 𝓝 p₀, ∀ μ : ℝ, 0 ≤ μ → ∀ K : ℝ, 0 < K → g p μ K = f p μ K) :
    OrderRapid p₀ g := by
  obtain ⟨U, hU, h1⟩ := hf
  refine ⟨_, inter_mem hU h, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 N
  refine ⟨C, hC, fun p hp μ hμ K hK => ?_⟩
  rw [hp.2 μ hμ K hK]
  exact h2 p hp.1 μ hμ K hK

/-- Sums of rapidly decaying functions. -/
theorem OrderRapid.add {p₀ : P} {f g : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f)
    (hg : OrderRapid p₀ g) : OrderRapid p₀ fun p μ K => f p μ K + g p μ K := by
  obtain ⟨U, hU, h1⟩ := hf
  obtain ⟨V, hV, h2⟩ := hg
  refine ⟨_, inter_mem hU hV, fun N => ?_⟩
  obtain ⟨C, hC, h3⟩ := h1 N
  obtain ⟨D, hD, h4⟩ := h2 N
  refine ⟨C + D, add_nonneg hC hD, fun p hp μ hμ K hK => (norm_add_le _ _).trans ?_⟩
  rw [add_div]
  exact add_le_add (h3 p hp.1 μ hμ K hK) (h4 p hp.2 μ hμ K hK)

/-- Products of a rapidly decaying function with a function of polynomial growth in the
frequency that is bounded in the other arguments. -/
theorem OrderRapid.mul_growth {p₀ : P} {f : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f)
    {c : P → ℝ → ℝ → ℂ} {D : ℝ} {m : ℕ}
    (hc : ∀ p, ∀ μ : ℝ, 0 ≤ μ → ∀ K : ℝ, 0 < K → ‖c p μ K‖ ≤ D * K ^ m) :
    OrderRapid p₀ fun p μ K => c p μ K * f p μ K := by
  obtain ⟨U, hU, h1⟩ := hf
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hc p₀ 0 le_rfl 1 one_pos)
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 (m + N)
  refine ⟨D * C, mul_nonneg hD hC, fun p hp μ hμ K hK => ?_⟩
  have hs : 0 < K + μ := by linarith
  rw [norm_mul]
  calc _ ≤ D * (K + μ) ^ m * (C / (K + μ) ^ (m + N)) := by
        refine mul_le_mul ((hc p μ hμ K hK).trans ?_) (h2 p hp μ hμ K hK) (norm_nonneg _)
          (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le (by linarith) m) hD
    _ = D * C / (K + μ) ^ N := by
        rw [pow_add]
        field_simp

/-- Constant multiples of rapidly decaying functions. -/
theorem OrderRapid.const_mul {p₀ : P} {f : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f) (c : ℂ) :
    OrderRapid p₀ fun p μ K => c * f p μ K :=
  hf.mul_growth (c := fun _ _ _ => c) (D := ‖c‖) (m := 0) fun p μ _ K _ => by simp

/-- Pullback of rapid decay by a continuous map of parameters. -/
theorem OrderRapid.comp {p₀ : P} {m : P' → P} {x₀ : P'} (hm : ContinuousAt m x₀)
    (h0 : m x₀ = p₀) {f : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f) :
    OrderRapid x₀ fun x μ K => f (m x) μ K := by
  subst h0
  obtain ⟨U, hU, h1⟩ := hf
  refine ⟨m ⁻¹' U, hm hU, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 N
  exact ⟨C, hC, fun x hx μ hμ K hK => h2 (m x) hx μ hμ K hK⟩

/-- The value at the order zero decays faster than every power of the frequency. -/
theorem OrderRapid.zero_order {p₀ : P} {f : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f) :
    RapidNear p₀ fun p K => f p 0 K := by
  obtain ⟨U, hU, h1⟩ := hf
  refine ⟨U, hU, fun N => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 N
  refine ⟨C, hC, fun p hp K hK => ?_⟩
  simpa using h2 p hp 0 le_rfl K hK

/-- The inverse squares of the angular orders are summable. -/
theorem summable_order_sq (ν : ℝ) : Summable fun j : ℕ => 1 / (((j : ℝ) + 1) * ν) ^ 2 := by
  have h1 := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_right (1 / ν ^ 2)
  refine h1.congr fun j => ?_
  push_cast
  rw [mul_pow, one_div_mul_one_div]

/-- The sum over the angular orders of a rapidly decaying function converges absolutely and
decays faster than every power of the frequency. -/
theorem OrderRapid.tsum {p₀ : P} {f : P → ℝ → ℝ → ℂ} (hf : OrderRapid p₀ f) {ν : ℝ}
    (hν : 0 < ν) {c : P → ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hc : ∀ p j, ‖c p j‖ ≤ D) :
    (∀ᶠ p in 𝓝 p₀, ∀ K : ℝ, 0 < K → Summable fun j : ℕ => c p j * f p (((j : ℝ) + 1) * ν) K) ∧
      RapidNear p₀ fun p K => ∑' j : ℕ, c p j * f p (((j : ℝ) + 1) * ν) K := by
  obtain ⟨U, hU, h1⟩ := hf
  have hμ (j : ℕ) : 0 < ((j : ℝ) + 1) * ν := by positivity
  have key (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ K : ℝ, 0 < K → ∀ j : ℕ,
      ‖c p j * f p (((j : ℝ) + 1) * ν) K‖ ≤ C / K ^ N * (1 / (((j : ℝ) + 1) * ν) ^ 2) := by
    obtain ⟨C, hC, h2⟩ := h1 (N + 2)
    refine ⟨D * C, mul_nonneg hD hC, fun p hp K hK j => ?_⟩
    have h3 := h2 p hp _ (hμ j).le K hK
    have h4 : K ^ N * (((j : ℝ) + 1) * ν) ^ 2 ≤ (K + ((j : ℝ) + 1) * ν) ^ (N + 2) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hK.le (by linarith [hμ j]) N)
        (pow_le_pow_left₀ (hμ j).le (by linarith) 2) (by positivity) (by positivity)
    have h5 : 0 < K ^ N * (((j : ℝ) + 1) * ν) ^ 2 :=
      mul_pos (pow_pos hK N) (pow_pos (hμ j) 2)
    rw [norm_mul]
    calc _ ≤ D * (C / (K ^ N * (((j : ℝ) + 1) * ν) ^ 2)) :=
          mul_le_mul (hc p j) (h3.trans (div_le_div_of_nonneg_left hC h5 h4)) (norm_nonneg _) hD
      _ = _ := by
          have := hμ j
          field_simp
  have hs := summable_order_sq ν
  constructor
  · obtain ⟨C, -, h2⟩ := key 0
    filter_upwards [hU] with p hp K hK
    exact (hs.mul_left _).of_norm_bounded (h2 p hp K hK)
  · refine ⟨U, hU, fun N => ?_⟩
    obtain ⟨C, hC, h2⟩ := key N
    have h0 : 0 ≤ ∑' j : ℕ, 1 / (((j : ℝ) + 1) * ν) ^ 2 := tsum_nonneg fun j => by positivity
    refine ⟨C * ∑' j : ℕ, 1 / (((j : ℝ) + 1) * ν) ^ 2, mul_nonneg hC h0, fun p hp K hK => ?_⟩
    refine (tsum_of_norm_bounded (hs.mul_left (C / K ^ N)).hasSum (h2 p hp K hK)).trans_eq ?_
    rw [tsum_mul_left]
    ring

end Rapid

variable {P Θ Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ Q] in
/-- The derivative in the second variable along a line. -/
theorem hasDerivAt_line {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X × Q → F} {x : X} {q : Q}
    (hf : DifferentiableAt ℝ f (x, q)) (e : Q) :
    HasDerivAt (fun t : ℝ => f (x, q + t • e)) (fderiv ℝ f (x, q) (0, e)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have h2 : HasDerivAt (fun t : ℝ => (x, q + t • e)) ((0 : X), e) 0 :=
    (hasDerivAt_const 0 x).prodMk h1
  have h3 : HasFDerivAt f (fderiv ℝ f (x, q)) ((fun t : ℝ => (x, q + t • e)) 0) := by
    simpa using hf.hasFDerivAt
  exact h3.comp_hasDerivAt 0 h2

/-- A combination of two phases with weights `θ` and `1 - θ`. -/
def mixedPhase (Φ Ψ : (P × Θ) × Q → ℂ) (z : (P × (Θ × ℝ)) × Q) : ℂ :=
  (z.1.2.2 : ℂ) * Φ ((z.1.1, z.1.2.1), z.2) + ((1 - z.1.2.2 : ℝ) : ℂ) * Ψ ((z.1.1, z.1.2.1), z.2)

/-- The projection that forgets the weight. -/
def forgetWeight (z : (P × (Θ × ℝ)) × Q) : (P × Θ) × Q := ((z.1.1, z.1.2.1), z.2)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ Q] in
/-- The projection is smooth. -/
theorem contDiff_forgetWeight : ContDiff ℝ ∞ (forgetWeight : (P × (Θ × ℝ)) × Q → (P × Θ) × Q) := by
  unfold forgetWeight
  fun_prop

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ Q] in
/-- A combination of two smooth phases is smooth. -/
theorem contDiffOn_mixedPhase {O : Set ((P × Θ) × Q)} {Φ Ψ : (P × Θ) × Q → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hΨ : ContDiffOn ℝ ∞ Ψ O) :
    ContDiffOn ℝ ∞ (mixedPhase Φ Ψ) (forgetWeight ⁻¹' O) := by
  have c1 : ContDiff ℝ ∞ fun z : (P × (Θ × ℝ)) × Q => (z.1.2.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have c2 : ContDiff ℝ ∞ fun z : (P × (Θ × ℝ)) × Q => ((1 - z.1.2.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (by fun_prop))
  have h1 := hΦ.comp contDiff_forgetWeight.contDiffOn fun _ hz => hz
  have h2 := hΨ.comp contDiff_forgetWeight.contDiffOn fun _ hz => hz
  exact (c1.contDiffOn.mul h1).add (c2.contDiffOn.mul h2)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ Q] in
/-- The derivative of a combination of two phases in the integration variable. -/
theorem fderiv_mixedPhase {O : Set ((P × Θ) × Q)} (hO : IsOpen O) {Φ Ψ : (P × Θ) × Q → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hΨ : ContDiffOn ℝ ∞ Ψ O) {p : P} {ϑ : Θ} {q : Q}
    (hq : ((p, ϑ), q) ∈ O) (θ : ℝ) (e : Q) :
    fderiv ℝ (mixedPhase Φ Ψ) ((p, (ϑ, θ)), q) (0, e) =
      (θ : ℂ) * fderiv ℝ Φ ((p, ϑ), q) (0, e) +
        ((1 - θ : ℝ) : ℂ) * fderiv ℝ Ψ ((p, ϑ), q) (0, e) := by
  have hO' : IsOpen (forgetWeight ⁻¹' O : Set ((P × (Θ × ℝ)) × Q)) :=
    hO.preimage contDiff_forgetWeight.continuous
  have hq' : ((p, (ϑ, θ)), q) ∈ (forgetWeight ⁻¹' O : Set ((P × (Θ × ℝ)) × Q)) := hq
  have d0 : DifferentiableAt ℝ (mixedPhase Φ Ψ) ((p, (ϑ, θ)), q) :=
    ((contDiffOn_mixedPhase hΦ hΨ).contDiffAt (hO'.mem_nhds hq')).differentiableAt (by simp)
  have d1 := (hΦ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have d2 := (hΨ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have h1 := ((hasDerivAt_line d1 e).const_mul (θ : ℂ)).add
    ((hasDerivAt_line d2 e).const_mul ((1 - θ : ℝ) : ℂ))
  exact (hasDerivAt_line d0 e).unique h1

variable [MeasurableSpace Q] [BorelSpace Q] (m : Measure Q) [m.IsAddHaarMeasure]

/-- Uniform decay in the sum of a frequency and an angular order. The parameter `ϑ` ranges
over a compact set `S`. -/
theorem exists_order_decay {p₀ : P} {S : Set Θ} (hS : IsCompact S) {L : Set Q} (hL : IsCompact L)
    {O : Set ((P × Θ) × Q)} (hO : IsOpen O) (hLO : ∀ ϑ ∈ S, ∀ q ∈ L, ((p₀, ϑ), q) ∈ O)
    {Φ Ψ g : (P × Θ) × Q → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ O) (hΨ : ContDiffOn ℝ ∞ Ψ O)
    (hg : ContDiffOn ℝ ∞ g O)
    (hs : ∀ ϑ ∈ S, ∀ᶠ z in 𝓝 (p₀, ϑ), ∀ q, q ∉ L → g (z, q) = 0)
    (him : ∀ᶠ p in 𝓝 p₀, ∀ ϑ ∈ S, ∀ q ∈ L,
      0 ≤ (Φ ((p, ϑ), q)).im ∧ 0 ≤ (Ψ ((p, ϑ), q)).im)
    (hn : ∀ ϑ ∈ S, ∀ q ∈ L, ∀ θ ∈ Icc (0 : ℝ) 1, (∃ e : Q,
      (θ : ℂ) * fderiv ℝ Φ ((p₀, ϑ), q) (0, e) +
        ((1 - θ : ℝ) : ℂ) * fderiv ℝ Ψ ((p₀, ϑ), q) (0, e) ≠ 0) ∨
          g =ᶠ[𝓝 ((p₀, ϑ), q)] 0) :
    ∃ U ∈ 𝓝 p₀, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ ϑ ∈ S, ∀ μ : ℝ, 0 ≤ μ → ∀ K : ℝ, 0 < K →
      ‖∫ q, phaseExp K (Φ ((p, ϑ), q)) * phaseExp μ (Ψ ((p, ϑ), q)) * g ((p, ϑ), q) ∂m‖ ≤
        C / (K + μ) ^ N := by
  classical
  have hO' : IsOpen (forgetWeight ⁻¹' O : Set ((P × (Θ × ℝ)) × Q)) :=
    hO.preimage contDiff_forgetWeight.continuous
  let T : Set (Θ × ℝ) := S ×ˢ Icc 0 1
  have hT : IsCompact T := hS.prod isCompact_Icc
  let F : P × (Θ × ℝ) → ℝ → ℂ := fun z K =>
    if ∀ q ∈ L, 0 ≤ (mixedPhase Φ Ψ (z, q)).im then
      ∫ q, phaseExp K (mixedPhase Φ Ψ (z, q)) * g (forgetWeight (z, q)) ∂m else 0
  have h1 : ∀ w ∈ T, ∃ U ∈ 𝓝 (p₀, w), ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ U, z.2 ∈ T → ∀ K : ℝ, 0 < K → ‖F z K‖ ≤ C / K ^ N := by
    rintro ⟨ϑ, θ⟩ ⟨hϑ, hθ⟩
    have a1 : Tendsto (fun z : P × (Θ × ℝ) => (z.1, z.2.1)) (𝓝 (p₀, (ϑ, θ))) (𝓝 (p₀, ϑ)) := by
      have c : Continuous fun z : P × (Θ × ℝ) => (z.1, z.2.1) := by fun_prop
      exact c.tendsto (p₀, (ϑ, θ))
    obtain ⟨U, hU, h2⟩ := exists_local_decay m (p₀ := (p₀, (ϑ, θ))) hL hO'
      (fun q hq => hLO ϑ hϑ q hq) (contDiffOn_mixedPhase hΦ hΨ)
      (hg.comp contDiff_forgetWeight.contDiffOn fun _ hz => hz) (a1.eventually (hs ϑ hϑ))
      fun q hq => by
        rcases hn ϑ hϑ q hq θ hθ with ⟨e, he⟩ | h0
        · left
          refine ⟨e, ?_⟩
          rw [fderiv_mixedPhase hO hΦ hΨ (hLO ϑ hϑ q hq)]
          exact he
        · right
          have a2 : Tendsto (forgetWeight : (P × (Θ × ℝ)) × Q → (P × Θ) × Q)
              (𝓝 ((p₀, (ϑ, θ)), q)) (𝓝 ((p₀, ϑ), q)) :=
            contDiff_forgetWeight.continuous.tendsto ((p₀, (ϑ, θ)), q)
          exact a2.eventually h0
    refine ⟨U, hU, fun N => ?_⟩
    obtain ⟨C, hC, h3⟩ := h2 N
    refine ⟨C, hC, fun z hz _ K hK => ?_⟩
    simp only [F]
    split_ifs with h4
    · exact h3 z hz K hK h4
    · rw [norm_zero]
      positivity
  obtain ⟨U, hU, h2⟩ := exists_compact_rapid hT h1
  refine ⟨_, inter_mem hU him, fun N => ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 N
  refine ⟨C, hC, fun p hp ϑ hϑ μ hμ K hK => ?_⟩
  have hs0 : 0 < K + μ := by linarith
  have hθ : K / (K + μ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hs0).mpr (by linarith)⟩
  have h4 := h3 p hp.1 (ϑ, K / (K + μ)) ⟨hϑ, hθ⟩ (K + μ) hs0
  have h5 : ∀ q ∈ L, 0 ≤ (mixedPhase Φ Ψ ((p, (ϑ, K / (K + μ))), q)).im := fun q hq => by
    obtain ⟨i1, i2⟩ := hp.2 ϑ hϑ q hq
    rw [mixedPhase, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact add_nonneg (mul_nonneg hθ.1 i1) (mul_nonneg (sub_nonneg.mpr hθ.2) i2)
  simp only [F] at h4
  rw [if_pos h5] at h4
  refine (congrArg norm (integral_congr_ae (ae_of_all _ fun q => ?_))).trans_le h4
  have e1 : ((K + μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have e2 : 1 - K / (K + μ) = μ / (K + μ) := by field_simp; ring
  simp only [phaseExp, mixedPhase, forgetWeight]
  rw [← Complex.exp_add, e2]
  congr 2
  rw [Complex.ofReal_div, Complex.ofReal_div]
  field_simp

end HearingTetrahedra.Wave.WedgeFrontPole
