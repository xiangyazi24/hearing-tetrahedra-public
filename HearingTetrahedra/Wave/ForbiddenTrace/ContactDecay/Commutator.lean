import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Exchange

/-! # The exact exchange formula for one flight

The pairing of `cos (t A) f` with a quadratic weight times an eigenfunction is computed
from two scalar wave equations. The first one is the covariance of the localized
eigenfunction under the flow of the weight, the second one is the weighted eigenvalue
equation. Only the function `f` has to be supported near the point where the open set is
conic. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Quadratic

open PeriodicTrace LocalModel
open ForbiddenArc

variable {U : Opens Point} {W : Quadratic} {a : Weight}

/-- The generator is local. -/
theorem gen_congr {q q' : Ambient ℂ} {Q Q' : Ambient Jet} {S : Set Point}
    (h : ∀ᵐ x : Point, x ∈ S → q x = q' x) (h' : ∀ᵐ x : Point, x ∈ S → Q x = Q' x) :
    ∀ᵐ x : Point, x ∈ S → W.gen a q Q x = W.gen a q' Q' x := by
  filter_upwards [h, h', a.coeFn_slopeDot Q, a.coeFn_slopeDot Q',
    Lp.coeFn_add (a.slopeDot Q) (((3 * W.square : ℝ) : ℂ) • q),
    Lp.coeFn_add (a.slopeDot Q') (((3 * W.square : ℝ) : ℂ) • q'),
    Lp.coeFn_smul ((3 * W.square : ℝ) : ℂ) q, Lp.coeFn_smul ((3 * W.square : ℝ) : ℂ) q']
    with x h1 h2 h3 h4 h5 h6 h7 h8 hx
  rw [gen, gen, h5, h6, Pi.add_apply, Pi.add_apply, h3, h4, h7, h8, Pi.smul_apply,
    Pi.smul_apply, h1 hx, h2 hx]

variable (B : DirichletEigenbasis U) (hU : Bornology.IsBounded (U : Set Point))

/-- The wave cosine of an element of the energy space, as a function on space. -/
abbrev waveValue (v : Energy U) (t : ℝ) : Ambient ℂ :=
  (((dirichletForm B hU).cosWave t (inclusion U v) : Physical U) : Ambient ℂ)

/-- The gradient of the wave cosine. -/
abbrev waveGrad (v : Energy U) (t : ℝ) : Ambient Jet :=
  (((dirichletForm B hU).cosEnergy t v : Energy U) : Ambient Jet)

theorem inForm_wave (v : Energy U) (t : ℝ) :
    InForm U (waveValue B hU v t) (waveGrad B hU v t) := by
  have h := inForm_energy hU ((dirichletForm B hU).cosEnergy t v)
  have h1 : inclusion U ((dirichletForm B hU).cosEnergy t v) =
      (dirichletForm B hU).cosWave t (inclusion U v) := (dirichletForm B hU).incl_cosEnergy t v
  rwa [h1] at h

theorem waveValue_zero (v : Energy U) :
    waveValue B hU v 0 = ((inclusion U v : Physical U) : Ambient ℂ) := by
  have h : (dirichletForm B hU).cosWave 0 (inclusion U v) = inclusion U v := by
    apply (dirichletForm B hU).basis.repr.injective
    ext n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      DiscreteForm.inner_cosWave]
    simp
  exact congrArg _ h

/-- Pairings of the wave cosine with the form domain, twice differentiated. -/
theorem exists_deriv_wave (v : Energy U) {q : Ambient ℂ} {Q : Ambient Jet} (hq : InForm U q Q) :
    ∃ y' : ℝ → ℂ, y' 0 = 0 ∧ (∀ t, HasDerivAt (fun t => ⟪waveValue B hU v t, q⟫_ℂ) (y' t) t) ∧
      ∀ t, HasDerivAt y' (-⟪waveGrad B hU v t, Q⟫_ℂ) t := by
  obtain ⟨z, rfl, rfl⟩ := InForm.exists_energy hU hq
  exact (dirichletForm B hU).exists_deriv_cosWave v z

/-- The pairing of the wave with the generator applied to an eigenfunction. -/
theorem Preserves.inner_gen {x₀ : Point} {r r₀ T : ℝ} (hW : W.Preserves U x₀ r)
    (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r) {v : Energy U}
    (hv : Off ((inclusion U v : Physical U) : Ambient ℂ) (Metric.closedBall x₀ r₀)) (n : ℕ)
    {t : ℝ} (ht : |t| < T) :
    ⟪waveValue B hU v t, W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ =
      (Real.cos (eigenFrequency B n * t) : ℂ) *
        ⟪((inclusion U v : Physical U) : Ambient ℂ),
          W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ -
      ((2 * W.square * (eigenFrequency B n * t) * Real.sin (eigenFrequency B n * t) : ℝ) : ℂ) *
        ⟪((inclusion U v : Physical U) : Ambient ℂ), modeValue B n⟫_ℂ := by
  set w := eigenFrequency B n with hw
  have hwpos : 0 < w := (dirichletForm B hU).freq_pos n
  have hT0 : 0 < T := (abs_nonneg t).trans_lt ht
  obtain ⟨ρ, h0, h0'⟩ := exists_between hT
  obtain ⟨ρ₁, h1, h1'⟩ := exists_between h0'
  obtain ⟨ρ₂, h2, h2'⟩ := exists_between h1'
  obtain ⟨ρ₃, h3, h4⟩ := exists_between h2'
  have hρ : 0 < ρ := by linarith
  have hρ₂ : 0 < ρ₂ := by linarith
  obtain ⟨χ, hχ, hχ'⟩ := exists_ball_weight x₀ hρ₂ h3
  set q := χ.mul ℂ (modeValue B n) with hq
  set Q := χ.mul Jet (modeGrad B hU n) + χ.slopeMul (modeValue B n) with hQ
  have hqQ : InForm U q Q := (inForm_mode B hU n).mul χ inter_subset_right
  have hoff (σ : ℝ) (hσ : |σ| ≤ T) : Off (waveValue B hU v σ) (Metric.closedBall x₀ ρ) :=
    Off.cosWave hU B hv h0 hσ
  have hev := hW.eventually_inner B hU hρ h1 h2 h3 h4 χ hχ hχ' n
  -- the localized and moved eigenfunction evolves with a scaled frequency
  have hcos : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪waveValue B hU v t, (W.flow s).lift ℂ q⟫_ℂ =
      (Real.cos (Real.exp (2 * W.square * s) * (w * t)) : ℂ) *
        ⟪((inclusion U v : Physical U) : Ambient ℂ), (W.flow s).lift ℂ q⟫_ℂ := by
    filter_upwards [hev] with s hs
    obtain ⟨y', e0, e1, e2⟩ := exists_deriv_wave B hU v hs.1
    have h := eq_cos_of_deriv2 (T := T) (mul_pos (W.flow s).rate_pos hwpos)
      (fun σ _ => e1 σ) (fun σ hσ => by
        refine (e2 σ).congr_deriv ?_
        rw [hs.2 _ _ (inForm_wave B hU v σ) (hoff σ (abs_le.mpr ⟨hσ.1.le, hσ.2.le⟩))]
        push_cast
        ring) e0 (abs_lt.mp ht)
    rw [waveValue_zero] at h
    rw [h, mul_assoc]
    rfl
  have d1 := ha.hasDerivAt_flow (inForm_wave B hU v t) hqQ
  have d2 := ha.hasDerivAt_flow (inForm_energy hU v) hqQ
  have d3 : HasDerivAt (fun s : ℝ => (Real.cos (Real.exp (2 * W.square * s) * (w * t)) : ℂ))
      ((-(2 * W.square * (w * t) * Real.sin (w * t)) : ℝ) : ℂ) 0 := by
    have h := ((hasDerivAt_exp_rate (2 * W.square) 0).mul_const (w * t)).cos
    refine (h.congr_deriv ?_).ofReal_comp
    rw [mul_zero, Real.exp_zero, one_mul]
    ring
  have hzero : (W.flow 0).lift ℂ q = q := by
    apply Lp.ext
    filter_upwards [(W.flow 0).coeFn_lift q] with x hx
    rw [hx, W.flow_zero_act, amp_flow]
    simp
  have h5 := d1.unique ((d3.mul d2).congr_of_eventuallyEq hcos)
  simp only [hzero, mul_zero, Real.exp_zero, one_mul] at h5
  -- removal of the cutoff
  have hsub : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ ρ₂ :=
    Metric.closedBall_subset_ball (h1.trans h2)
  have g1 : ∀ᵐ x : Point, x ∈ Metric.closedBall x₀ ρ → q x = modeValue B n x := by
    filter_upwards [χ.coeFn_mul (modeValue B n)] with x e1 hx
    rw [e1, hχ x (Metric.ball_subset_closedBall (hsub hx)), Complex.ofReal_one, one_smul]
  have g2 : ∀ᵐ x : Point, x ∈ Metric.closedBall x₀ ρ → Q x = modeGrad B hU n x := by
    filter_upwards [χ.coeFn_mul (modeGrad B hU n), χ.coeFn_slopeMul (modeValue B n),
      Lp.coeFn_add (χ.mul Jet (modeGrad B hU n)) (χ.slopeMul (modeValue B n))] with x e1 e2 e3 hx
    rw [e3, Pi.add_apply, e1, e2, gradient_eq_zero_of_ball hχ (hsub hx), smul_zero, add_zero,
      hχ x (Metric.ball_subset_closedBall (hsub hx)), Complex.ofReal_one, one_smul]
  have hv' : Off ((inclusion U v : Physical U) : Ambient ℂ) (Metric.closedBall x₀ ρ) :=
    hv.mono (Metric.closedBall_subset_closedBall (by linarith))
  rw [(hoff t ht.le).inner_congr (gen_congr g1 g2), hv'.inner_congr (gen_congr g1 g2),
    hv'.inner_congr g1] at h5
  rw [h5]
  push_cast
  ring

/-- The exchange of the weight with the wave cosine, tested against an eigenfunction. -/
theorem Preserves.exchange {x₀ : Point} {r r₀ T : ℝ} (hW : W.Preserves U x₀ r)
    (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r) {v : Energy U}
    (hv : Off ((inclusion U v : Physical U) : Ambient ℂ) (Metric.closedBall x₀ r₀)) (n : ℕ)
    {t : ℝ} (ht : |t| < T) :
    ⟪waveValue B hU v t, a.mul ℂ (modeValue B n)⟫_ℂ =
      (Real.cos (eigenFrequency B n * t) : ℂ) *
        ⟪((inclusion U v : Physical U) : Ambient ℂ), a.mul ℂ (modeValue B n)⟫_ℂ +
      ((t * (Real.sin (eigenFrequency B n * t) / eigenFrequency B n) : ℝ) : ℂ) *
        ⟪((inclusion U v : Physical U) : Ambient ℂ),
          W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ +
      ((W.square * (t ^ 2 * Real.cos (eigenFrequency B n * t) -
          t * (Real.sin (eigenFrequency B n * t) / eigenFrequency B n)) : ℝ) : ℂ) *
        ⟪((inclusion U v : Physical U) : Ambient ℂ), modeValue B n⟫_ℂ := by
  set w := eigenFrequency B n with hw
  have hwpos : 0 < w := (dirichletForm B hU).freq_pos n
  set A₀ := ⟪((inclusion U v : Physical U) : Ambient ℂ), a.mul ℂ (modeValue B n)⟫_ℂ with hA
  set G₀ := ⟪((inclusion U v : Physical U) : Ambient ℂ),
    W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ with hG
  set F₀ := ⟪((inclusion U v : Physical U) : Ambient ℂ), modeValue B n⟫_ℂ with hF
  have hmode := inForm_mode B hU n
  obtain ⟨y', e0, e1, e2⟩ := exists_deriv_wave B hU v (hmode.mul a (U' := U) inter_subset_right)
  have hsin (t : ℝ) : HasDerivAt (fun t => Real.sin (w * t)) (w * Real.cos (w * t)) t := by
    refine ((hasDerivAt_id' t).const_mul w).sin.congr_deriv ?_
    ring
  have hcos (t : ℝ) : HasDerivAt (fun t => Real.cos (w * t)) (-(w * Real.sin (w * t))) t := by
    refine ((hasDerivAt_id' t).const_mul w).cos.congr_deriv ?_
    ring
  let α : ℝ → ℝ := fun t => Real.cos (w * t)
  let β : ℝ → ℝ := fun t => t * (Real.sin (w * t) / w)
  let γ : ℝ → ℝ := fun t => W.square * (t ^ 2 * Real.cos (w * t) - t * (Real.sin (w * t) / w))
  let α' : ℝ → ℝ := fun t => -(w * Real.sin (w * t))
  let β' : ℝ → ℝ := fun t => Real.sin (w * t) / w + t * Real.cos (w * t)
  let γ' : ℝ → ℝ := fun t => W.square * (t * Real.cos (w * t) - w * t ^ 2 * Real.sin (w * t) -
    Real.sin (w * t) / w)
  have a1 (t : ℝ) : HasDerivAt α (α' t) t := hcos t
  have a2 (t : ℝ) : HasDerivAt α' (-(w ^ 2 * α t)) t := by
    refine ((hsin t).const_mul w).neg.congr_deriv ?_
    simp only [α]
    ring
  have b1 (t : ℝ) : HasDerivAt β (β' t) t := by
    refine ((hasDerivAt_id' t).mul ((hsin t).div_const w)).congr_deriv ?_
    simp only [β']
    field_simp
  have b2 (t : ℝ) : HasDerivAt β' (2 * Real.cos (w * t) - w ^ 2 * β t) t := by
    refine (((hsin t).div_const w).add ((hasDerivAt_id' t).mul (hcos t))).congr_deriv ?_
    simp only [β]
    field_simp
    ring
  have c1 (t : ℝ) : HasDerivAt γ (γ' t) t := by
    refine ((((hasDerivAt_pow 2 t).mul (hcos t)).sub (b1 t)).const_mul W.square).congr_deriv ?_
    simp only [β', γ']
    push_cast
    ring
  have c2 (t : ℝ) : HasDerivAt γ' (-(w ^ 2 * γ t) -
      4 * W.square * (w * t) * Real.sin (w * t)) t := by
    refine (((((hasDerivAt_id' t).mul (hcos t)).sub (((hasDerivAt_pow 2 t).const_mul w).mul
      (hsin t))).sub ((hsin t).div_const w)).const_mul W.square).congr_deriv ?_
    simp only [γ]
    push_cast
    field_simp
    ring
  let z : ℝ → ℂ := fun t => ⟪waveValue B hU v t, a.mul ℂ (modeValue B n)⟫_ℂ -
    ((α t : ℂ) * A₀ + (β t : ℂ) * G₀ + (γ t : ℂ) * F₀)
  let z' : ℝ → ℂ := fun t => y' t - ((α' t : ℂ) * A₀ + (β' t : ℂ) * G₀ + (γ' t : ℂ) * F₀)
  have hz1 (t : ℝ) : HasDerivAt z (z' t) t :=
    (e1 t).sub ((((a1 t).ofReal_comp.mul_const A₀).add ((b1 t).ofReal_comp.mul_const G₀)).add
      ((c1 t).ofReal_comp.mul_const F₀))
  have hz2 (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt z' (-((w : ℂ) ^ 2 * z t)) t := by
    refine ((e2 t).sub ((((a2 t).ofReal_comp.mul_const A₀).add
      ((b2 t).ofReal_comp.mul_const G₀)).add ((c2 t).ofReal_comp.mul_const F₀))).congr_deriv ?_
    have h1 := ha.form_weight (inForm_wave B hU v t) hmode
    have h2 := inner_modeGrad B hU ((inForm_wave B hU v t).mul a (U' := U) inter_subset_right) n
    have h3 := hW.inner_gen B hU ha hr₀ hT hv n (abs_lt.mpr ht)
    rw [a.inner_mul_left] at h2
    rw [h1, h2, h3]
    simp only [z, ← hw, ← hG, ← hF]
    push_cast
    ring
  have h := eq_cos_of_deriv2 hwpos (fun t _ => hz1 t) hz2
    (by simp [z', α', β', γ', e0]) (abs_lt.mp ht)
  have hz0 : z 0 = 0 := by
    simp only [z, waveValue_zero, α, β, γ, ← hA]
    simp
  rw [hz0, mul_zero] at h
  exact sub_eq_zero.mp h

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Quadratic
