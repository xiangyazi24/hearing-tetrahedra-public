import HearingTetrahedra.HeatTrace.FormDomain
import HearingTetrahedra.Dirichlet.Eigenbasis

/-!
# Powers of the killed heat operator converge to the Dirichlet heat semigroup

On a nonempty bounded convex open set, `2 ^ j` steps of the killed heat operator at time
`τ / 2 ^ j`, applied to a Dirichlet eigenvector of eigenvalue `μ`, converge in norm to
`exp (-τ μ)` times the eigenvector. The solutions of the step equations converge to a function of
finite Dirichlet energy, and Green's identity identifies it through the Friedrichs resolvent.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff

/-- The dyadic time step `τ / 2 ^ j` is positive. -/
theorem dyadicStep_pos {τ : ℝ} (hτ : 0 < τ) (j : ℕ) : 0 < τ / 2 ^ j := by positivity

/-- The dyadic time steps tend to zero. -/
theorem tendsto_dyadicStep (τ : ℝ) : Tendsto (fun j : ℕ => τ / 2 ^ j) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop τ

/-- The loss forms of the killed heat operator increase along the dyadic time steps. -/
theorem monotone_lossForm_killedHeat (U : Opens Point) {τ : ℝ} (hτ : 0 < τ) (u : Physical U) :
    Monotone fun j : ℕ => lossForm (killedHeat U (τ / 2 ^ j) (dyadicStep_pos hτ j)) (τ / 2 ^ j) u := by
  have h (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (he : r = 2 * s) :
      lossForm (killedHeat U r hr) r u ≤ lossForm (killedHeat U s hs) s u := by
    subst he
    exact lossForm_killedHeat_le U hs hr u
  refine monotone_nat_of_le_succ fun j => h _ _ _ _ ?_
  rw [pow_succ]
  field_simp

/-- Solving `a = b - c` for `-c`. -/
private theorem neg_eq_sub_of_eq_sub {a b c : ℂ} (h : a = b - c) : -c = a - b := by
  rw [h]; ring

/-- The limit of the step solutions satisfies the resolvent equation of the Friedrichs form. -/
theorem graph_of_tendsto_step_solution {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) {f w : Physical U}
    {u : ℕ → Physical U}
    (hu : ∀ j, u j + ((s j : ℂ)⁻¹) • (u j - killedHeat U (s j) (hs j) (u j)) = f)
    (hlim : Tendsto u atTop (𝓝 w)) {v : Energy U} (hv : inclusion U v = w) :
    graph U w (f - w) := by
  have htest (φ : 𝓓(U, ℂ)) :
      inner ℂ (testEnergy U φ) v = inner ℂ (testValue U φ) (f - w) := by
    have h1 : Tendsto (fun j => (s j : ℂ)⁻¹ •
        (killedHeat U (s j) (hs j) (testValue U φ) - testValue U φ)) atTop
        (𝓝 (testValue U (testLaplacian U φ))) := by
      have h := tendsto_restrictTo_generator hU φ hs hs0
      have h2 : restrictTo U (testLp U (testLaplacian U φ)) = testValue U (testLaplacian U φ) :=
        restrictTo_coe U (testValue U (testLaplacian U φ))
      rw [h2] at h
      exact h.congr fun j => congrArg (fun z : Physical U => (s j : ℂ)⁻¹ • z)
        (restrictTo_freeHeat_sub U (hs j) (testValue U φ))
    have h4 := inner_eq_of_tendsto_step_solution (T := fun j => killedHeat U (s j) (hs j))
      (fun j => killedHeat_symmetric U (hs j)) hu hlim h1
    exact ((inner_testEnergy_eq_neg_laplacian hU φ v).trans
      (congrArg (fun y : Physical U => -inner ℂ (testValue U (testLaplacian U φ)) y) hv)).trans
      ((neg_eq_sub_of_eq_sub h4).trans (inner_sub_right (testValue U φ) f w).symm)
  refine ⟨v, hv, fun z => ?_⟩
  have hclosed : IsClosed {z : Energy U | inner ℂ v z = inner ℂ (f - w) (inclusion U z)} :=
    isClosed_eq (innerSL ℂ v).continuous ((innerSL ℂ (f - w)).comp (inclusion U)).continuous
  refine DenseRange.induction_on (dense_toClosedRange (gradientLp U))
    (p := fun z : Energy U => inner ℂ v z = inner ℂ (f - w) (inclusion U z)) z hclosed ?_
  intro φ
  have h := congrArg (starRingEnd ℂ) (htest φ)
  rw [inner_conj_symm, inner_conj_symm] at h
  exact h.trans (congrArg (fun y : Physical U => inner ℂ (f - w) y) (inclusion_on_test hU φ).symm)

/-- A solution of the resolvent equation at an eigenvector is the expected multiple. -/
theorem eq_smul_of_graph {U : Opens Point} {e w : Physical U} {μ : ℝ} (hμ : 0 < μ)
    (he : graph U e ((μ : ℂ) • e)) (hw : graph U w (e - w)) :
    w = ((1 + μ : ℝ) : ℂ)⁻¹ • e := by
  have h1 := (graph_iff_resolvent _ _).mp he
  have h2 := (graph_iff_resolvent _ _).mp hw
  rw [map_smul] at h1
  rw [map_sub] at h2
  have hc : ((1 + μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  set ρ : ℂ := ((1 + μ : ℝ) : ℂ)⁻¹ with hρ
  have hρ1 : ρ * (1 + (μ : ℂ)) = 1 := by
    rw [hρ]
    push_cast at hc ⊢
    exact inv_mul_cancel₀ hc
  let d : Physical U := w - ρ • e
  have h3 : resolvent U d = -d := by
    have h4 : resolvent U w = resolvent U e - w := by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', h2]
    have h5 : resolvent U e = ρ • resolvent U e + ρ • e := by
      have h : ρ + ρ * (μ : ℂ) = 1 := by rw [← hρ1]; ring
      calc resolvent U e = (ρ + ρ * (μ : ℂ)) • resolvent U e := by rw [h, one_smul]
        _ = ρ • resolvent U e + ρ • ((μ : ℂ) • resolvent U e) := by rw [add_smul, mul_smul]
        _ = _ := by rw [h1]
    simp only [d, map_sub, map_smul]
    rw [h4]
    nth_rewrite 1 [h5]
    abel
  have h6 := resolvent_positive d
  rw [h3, inner_neg_right, Complex.neg_re, re_inner_self] at h6
  have h7 : ‖d‖ = 0 := by nlinarith [sq_nonneg ‖d‖, norm_nonneg d]
  exact sub_eq_zero.mp (norm_eq_zero.mp h7)

/-- On a nonempty bounded convex open set, the dyadic powers of the killed heat operator applied
to a Dirichlet eigenvector converge to the Dirichlet heat semigroup. -/
theorem tendsto_killedHeat_pow_basis {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (hconv : Convex ℝ (U : Set Point)) (hne : (U : Set Point).Nonempty)
    (B : DirichletEigenbasis U) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Tendsto (fun j : ℕ => (killedHeat U (τ / 2 ^ j) (dyadicStep_pos hτ j) ^ (2 ^ j)) (B.basis n))
      atTop (𝓝 ((Real.exp (-τ * B.value n) : ℂ) • B.basis n)) := by
  obtain ⟨u, w, hu, hlim, hbound⟩ := exists_tendsto_step_solution
    (fun j : ℕ => killedHeat U (τ / 2 ^ j) (dyadicStep_pos hτ j)) (fun j => τ / 2 ^ j)
    (dyadicStep_pos hτ) (fun j => norm_killedHeat_le U _) (fun j => killedHeat_symmetric U _)
    (monotone_lossForm_killedHeat U hτ) (B.basis n)
  obtain ⟨v, hv⟩ := exists_energy_of_lossForm_le hU hconv hne (dyadicStep_pos hτ)
    (tendsto_dyadicStep τ) hbound
  have hw := eq_smul_of_graph (B.value_pos n) (B.graph_eigen n)
    (graph_of_tendsto_step_solution hU (dyadicStep_pos hτ) (tendsto_dyadicStep τ) hu hlim hv)
  rw [hw] at hlim
  exact tendsto_pow_of_tendsto_step_solution _ hτ (B.value_pos n).le
    (fun j => norm_killedHeat_le U _) hu hlim

end HearingTetrahedra.HeatTrace
