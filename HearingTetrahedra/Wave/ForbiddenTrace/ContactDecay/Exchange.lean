import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Drift
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Support
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Exchange of a quadratic weight with the wave cosine

If the flow of a quadratic weight preserves the open set near a ball, the exchange of the
weight with the wave cosine, tested against a function supported in the ball, is an
explicit combination of the generator of the flow and the identity. The formula is exact.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

/-- A cutoff that equals one on a ball and is supported in a larger ball. -/
theorem exists_ball_weight (x₀ : Point) {r r' : ℝ} (hr : 0 < r) (hr' : r < r') :
    ∃ χ : Weight, (∀ x ∈ Metric.closedBall x₀ r, χ x = 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ r' := by
  let b : ContDiffBump x₀ := ⟨r, r', hr, hr'⟩
  exact ⟨cutoffWeight b b.contDiff b.hasCompactSupport,
    fun x hx => b.one_of_mem_closedBall hx, b.tsupport_eq.le⟩

/-- The gradient of a weight vanishes where the weight is locally constant. -/
theorem gradient_eq_zero_of_ball {χ : Weight} {x₀ : Point} {r : ℝ}
    (h : ∀ x ∈ Metric.closedBall x₀ r, χ x = 1) {x : Point} (hx : x ∈ Metric.ball x₀ r) :
    χ.complexGradient x = 0 := by
  have h1 : χ.toFun =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      using h y (Metric.ball_subset_closedBall hy)
  have h2 : fderiv ℝ χ x = 0 := by
    refine h1.fderiv_eq.trans ?_
    simp
  rw [← norm_eq_zero, Weight.norm_gradient, h2, norm_zero]

/-- The gradient of a weight vanishes off its support. -/
theorem gradient_eq_zero_of_notMem {χ : Weight} {x : Point} (hx : x ∉ tsupport χ) :
    χ.complexGradient x = 0 := by
  have h2 : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
    fun h => hx (tsupport_fderiv_subset ℝ h)
  rw [← norm_eq_zero, Weight.norm_gradient, h2, norm_zero]

variable {U : Opens Point}

/-- The gradient of an element of the form domain that vanishes off a ball vanishes off
every larger ball, and the element lies in the form domain of the part of the set in the
larger ball. -/
theorem Off.inForm {p : Ambient ℂ} {P : Ambient Jet} {x₀ : Point} {r r' : ℝ} (hr : 0 < r)
    (hr' : r < r') (hp : InForm U p P) (h : Off p (Metric.closedBall x₀ r)) {V : Opens Point}
    (hV : Metric.closedBall x₀ r' ∩ (U : Set Point) ⊆ V) :
    InForm V p P ∧ Off P (Metric.closedBall x₀ r') := by
  obtain ⟨χ, h1, h2⟩ := exists_ball_weight x₀ hr hr'
  have hχ : χ.mul ℂ p = p := by
    apply Lp.ext
    filter_upwards [χ.coeFn_mul p, h] with x e1 e2
    rw [e1]
    by_cases hx : x ∈ Metric.closedBall x₀ r
    · rw [h1 x hx, Complex.ofReal_one, one_smul]
    · rw [e2 hx, smul_zero]
  have e1 := hp.mul χ (U' := U) inter_subset_right
  have e2 := hp.mul χ (U' := V) ((inter_subset_inter_left _ h2).trans hV)
  rw [hχ] at e1 e2
  have e3 := InForm.gradient_eq hp e1
  rw [← e3] at e2
  refine ⟨e2, ?_⟩
  filter_upwards [χ.coeFn_mul P, χ.coeFn_slopeMul p,
    Lp.coeFn_add (χ.mul Jet P) (χ.slopeMul p)] with x h3 h4 h5 hx
  have hx' : x ∉ tsupport χ := fun h => hx (h2 h)
  rw [e3, h5, Pi.add_apply, h3, h4, image_eq_zero_of_notMem_tsupport hx',
    gradient_eq_zero_of_notMem hx', Complex.ofReal_zero, zero_smul, smul_zero, add_zero]

namespace Quadratic

variable (W : Quadratic)

/-- The flow preserves the open set as long as it stays in a ball. -/
def Preserves (U : Opens Point) (x₀ : Point) (r : ℝ) : Prop :=
  ∀ s x, x ∈ Metric.ball x₀ r → (W.flow s).act x ∈ Metric.ball x₀ r →
    ((W.flow s).act x ∈ U ↔ x ∈ U)

theorem continuous_offset : Continuous W.offset :=
  continuous_iff_continuousAt.mpr fun s => (W.hasDerivAt_offset s).continuousAt

/-- For small times the flow maps a ball into a slightly larger ball. -/
theorem eventually_flow_mem (x₀ : Point) {r r' : ℝ} (h : r < r') :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ r,
      (W.flow s).act x ∈ Metric.ball x₀ r' := by
  have hc : Continuous fun z : ℝ × Point => (W.flow z.1).act z.2 := by
    have h1 := W.continuous_offset
    change Continuous fun z : ℝ × Point =>
      Real.exp (2 * W.square * z.1) • z.2 + W.offset z.1 • W.linear
    fun_prop
  refine (isCompact_closedBall x₀ r).eventually_forall_of_forall_eventually fun x hx => ?_
  refine hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ?_)
  change (W.flow 0).act x ∈ _
  rw [W.flow_zero_act]
  exact Metric.closedBall_subset_ball h hx

theorem eventually_flow_neg_mem (x₀ : Point) {r r' : ℝ} (h : r < r') :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ r,
      (W.flow (-s)).act x ∈ Metric.ball x₀ r' := by
  have h1 : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  exact h1.eventually (W.eventually_flow_mem x₀ h)

variable {W}

/-- A field moved by the flow vanishes off the image of the support. -/
theorem off_lift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : Ambient V}
    {S S' : Set Point} (h : Off p S) (s : ℝ)
    (hS : ∀ x ∈ S, (W.flow (-s)).act x ∈ S') : Off ((W.flow s).lift V p) S' := by
  filter_upwards [(W.flow s).coeFn_lift p, (W.flow s).quasi.ae h] with x h1 h2 hx
  rw [h1, h2 fun h3 => hx ?_, smul_zero]
  have h4 := hS _ h3
  rwa [← W.flow_inv, Scaling.inv_act] at h4

variable (B : DirichletEigenbasis U) (hU : Bornology.IsBounded (U : Set Point))

/-- The value of an eigenvector. -/
abbrev modeValue (n : ℕ) : Ambient ℂ := ((B.basis n : Physical U) : Ambient ℂ)

/-- The gradient of an eigenvector. -/
abbrev modeGrad (n : ℕ) : Ambient Jet := (((dirichletForm B hU).vec n : Energy U) : Ambient Jet)

theorem inForm_mode (n : ℕ) : InForm U (modeValue B n) (modeGrad B hU n) := by
  have h := inForm_energy hU ((dirichletForm B hU).vec n)
  have h1 : inclusion U ((dirichletForm B hU).vec n) = B.basis n :=
    (dirichletForm B hU).incl_vec n
  rwa [h1] at h

/-- The eigenvalue equation against the form domain. -/
theorem inner_modeGrad {p : Ambient ℂ} {P : Ambient Jet} (hp : InForm U p P) (n : ℕ) :
    ⟪P, modeGrad B hU n⟫_ℂ = ((eigenFrequency B n ^ 2 : ℝ) : ℂ) * ⟪p, modeValue B n⟫_ℂ := by
  obtain ⟨v, rfl, rfl⟩ := InForm.exists_energy hU hp
  exact (dirichletForm B hU).inner_vec_right n v

/-- The localized eigenfunction moved by the flow still solves the eigenvalue equation,
with the eigenvalue multiplied by the square of the dilation factor, when it is tested in a
smaller ball. -/
theorem Preserves.eventually_inner {x₀ : Point} {r : ℝ} (hW : W.Preserves U x₀ r) {ρ ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ : 0 < ρ) (h1 : ρ < ρ₁) (h2 : ρ₁ < ρ₂) (h3 : ρ₂ < ρ₃) (h4 : ρ₃ < r) (χ : Weight)
    (hχ : ∀ x ∈ Metric.closedBall x₀ ρ₂, χ x = 1) (hχ' : tsupport χ ⊆ Metric.closedBall x₀ ρ₃)
    (n : ℕ) : ∀ᶠ s in 𝓝 (0 : ℝ),
      InForm U ((W.flow s).lift ℂ (χ.mul ℂ (modeValue B n)))
        (((W.flow s).rate : ℂ) • (W.flow s).lift Jet
          (χ.mul Jet (modeGrad B hU n) + χ.slopeMul (modeValue B n))) ∧
      ∀ (p : Ambient ℂ) (P : Ambient Jet), InForm U p P → Off p (Metric.closedBall x₀ ρ) →
        ⟪P, ((W.flow s).rate : ℂ) • (W.flow s).lift Jet
          (χ.mul Jet (modeGrad B hU n) + χ.slopeMul (modeValue B n))⟫_ℂ =
        ((((W.flow s).rate * eigenFrequency B n) ^ 2 : ℝ) : ℂ) *
          ⟪p, (W.flow s).lift ℂ (χ.mul ℂ (modeValue B n))⟫_ℂ := by
  obtain ⟨ρ₄, h5, h6⟩ := exists_between h4
  let V : Opens Point := ⟨(U : Set Point) ∩ Metric.ball x₀ ρ₄, U.isOpen.inter Metric.isOpen_ball⟩
  -- the preimage under a small flow of the part of the set in a ball lies in the set
  have hV (s : ℝ) (hs : ∀ x ∈ Metric.closedBall x₀ ρ₄, (W.flow (-s)).act x ∈ Metric.ball x₀ r) :
      (W.flow s).act ⁻¹' (V : Set Point) ⊆ U := by
    intro x hx
    have e1 := hs _ (Metric.ball_subset_closedBall hx.2)
    rw [← W.flow_inv, Scaling.inv_act] at e1
    exact (hW s x e1 (Metric.ball_subset_ball h6.le hx.2)).mp hx.1
  filter_upwards [W.eventually_flow_mem x₀ h6, W.eventually_flow_neg_mem x₀ h6,
    W.eventually_flow_mem x₀ h2] with s s1 s2 s3
  have hmode := (inForm_mode B hU n).mul χ (U' := V) fun x hx =>
    ⟨hx.2, Metric.closedBall_subset_ball h5 (hχ' hx.1)⟩
  refine ⟨(W.flow s).inForm hmode (hV s s2), fun p P hp hoff => ?_⟩
  obtain ⟨g1, g2⟩ := Off.inForm hρ h1 hp hoff (V := V) fun x hx =>
    ⟨hx.2, Metric.closedBall_subset_ball (h2.trans (h3.trans h5)) hx.1⟩
  have hs' : ∀ x ∈ Metric.closedBall x₀ ρ₄, (W.flow (- -s)).act x ∈ Metric.ball x₀ r := by
    rwa [neg_neg]
  have hback := (W.flow (-s)).inForm g1 (hV (-s) hs')
  have m1 : ∀ x ∈ Metric.closedBall x₀ ρ₁, (W.flow (- -s)).act x ∈ Metric.ball x₀ ρ₂ := by
    rwa [neg_neg]
  have off1 : Off ((W.flow (-s)).lift Jet P) (Metric.ball x₀ ρ₂) := off_lift g2 (-s) m1
  have off2 : Off ((W.flow (-s)).lift ℂ p) (Metric.ball x₀ ρ₂) :=
    off_lift hoff (-s) fun x hx => m1 x (Metric.closedBall_subset_closedBall h1.le hx)
  have c1 : ⟪(W.flow (-s)).lift Jet P,
      χ.mul Jet (modeGrad B hU n) + χ.slopeMul (modeValue B n)⟫_ℂ =
      ⟪(W.flow (-s)).lift Jet P, modeGrad B hU n⟫_ℂ := by
    refine off1.inner_congr ?_
    filter_upwards [χ.coeFn_mul (modeGrad B hU n), χ.coeFn_slopeMul (modeValue B n),
      Lp.coeFn_add (χ.mul Jet (modeGrad B hU n)) (χ.slopeMul (modeValue B n))] with x e1 e2 e3 hx
    rw [e3, Pi.add_apply, e1, e2, gradient_eq_zero_of_ball hχ hx, smul_zero, add_zero,
      hχ x (Metric.ball_subset_closedBall hx), Complex.ofReal_one, one_smul]
  have c2 : ⟪(W.flow (-s)).lift ℂ p, χ.mul ℂ (modeValue B n)⟫_ℂ =
      ⟪(W.flow (-s)).lift ℂ p, modeValue B n⟫_ℂ := by
    refine off2.inner_congr ?_
    filter_upwards [χ.coeFn_mul (modeValue B n)] with x e1 hx
    rw [e1, hχ x (Metric.ball_subset_closedBall hx), Complex.ofReal_one, one_smul]
  have c3 := inner_modeGrad B hU hback n
  rw [inner_smul_left, Complex.conj_ofReal] at c3
  have hr : (W.flow (-s)).rate * (W.flow s).rate = 1 := by
    change Real.exp (2 * W.square * -s) * Real.exp (2 * W.square * s) = 1
    rw [← Real.exp_add]
    simp
  have hr' : ((W.flow (-s)).rate : ℂ) * (W.flow s).rate = 1 := by exact_mod_cast hr
  rw [inner_smul_right, Scaling.inner_lift_right, Scaling.inner_lift_right, W.flow_inv, c1, c2]
  push_cast at c3 ⊢
  linear_combination ((W.flow s).rate : ℂ) ^ 2 * c3 -
    ((W.flow s).rate : ℂ) * ⟪(W.flow (-s)).lift Jet P, modeGrad B hU n⟫_ℂ * hr'

end Quadratic

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
