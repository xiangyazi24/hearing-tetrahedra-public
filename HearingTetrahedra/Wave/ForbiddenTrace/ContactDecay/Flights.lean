import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Step

/-! # Exchange of a quadratic weight in a word with two flights

The sum of the exchange formulas for the two flights around a localized mark is an exact
identity between words with scalar marks. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

variable {U : Opens Point}

/-- The matrix element of the two flight identity, from the two exchange formulas and the
product rule. -/
theorem flights_matrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A O O' D P₁ P₁' Q₁ P₂ P₂' Q₂ : H →L[ℂ] H} {x y : H} {p₁ p₁' q₁ p₂ p₂' q₂ c G₁ G₂ : ℂ}
    (hA : ∀ u w, ⟪A u, w⟫_ℂ = ⟪u, A w⟫_ℂ) (hO : ∀ u w, ⟪O u, w⟫_ℂ = ⟪u, O w⟫_ℂ)
    (h₁ : P₁ y = p₁ • y) (h₁' : P₁' y = p₁' • y) (h₁'' : Q₁ y = q₁ • y)
    (h₂ : ∀ u, ⟪x, P₂ u⟫_ℂ = p₂ * ⟪x, u⟫_ℂ) (h₂' : ∀ u, ⟪x, P₂' u⟫_ℂ = p₂' * ⟪x, u⟫_ℂ)
    (h₂'' : ∀ u, ⟪x, Q₂ u⟫_ℂ = q₂ * ⟪x, u⟫_ℂ) (hO' : O' y = A (O y)) (hAO : O (A y) = A (O y))
    (e₁ : ⟪O x, P₁' (A y)⟫_ℂ = p₁' * ⟪O x, A y⟫_ℂ - p₁ * G₁ + c * (q₁ + p₁) * ⟪O x, y⟫_ℂ)
    (e₂ : ⟪A x, P₂' (O y)⟫_ℂ = p₂' * ⟪A x, O y⟫_ℂ - p₂ * G₂ + c * (q₂ + p₂) * ⟪x, O y⟫_ℂ)
    (e₃ : G₂ + G₁ = -⟪x, D y⟫_ℂ) :
    ⟪x, (A.comp (P₂'.comp (O.comp P₁)) - P₂'.comp (O'.comp P₁) - P₂.comp (O'.comp P₁') +
        P₂.comp (O.comp (P₁'.comp A)) -
        c • (P₂.comp (O.comp Q₁) + Q₂.comp (O.comp P₁))) y⟫_ℂ =
      ⟪x, (P₂.comp (D.comp P₁) + (2 * c) • P₂.comp (O.comp P₁)) y⟫_ℂ := by
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, h₁, h₁', h₁'',
    map_smul, inner_add_right, inner_sub_right, inner_smul_right, h₂, h₂', h₂'', hO',
    ← hA x (P₂' (O y)), ← hO x (P₁' (A y)), e₁, e₂]
  rw [hO x (A y), hAO, hO x y, hA x (O y)]
  linear_combination -(p₁ * p₂) * e₃

/-- The operator identity tested against two vectors. -/
theorem flights_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A O O' D P₁ P₁' Q₁ P₂ P₂' Q₂ : H →L[ℂ] H} {c : ℂ}
    (hA : ∀ u w, ⟪A u, w⟫_ℂ = ⟪u, A w⟫_ℂ)
    (key : A.comp (P₂'.comp (O.comp P₁)) - P₂'.comp (O'.comp P₁) - P₂.comp (O'.comp P₁') +
        P₂.comp (O.comp (P₁'.comp A)) -
        c • (P₂.comp (O.comp Q₁) + Q₂.comp (O.comp P₁)) =
      P₂.comp (D.comp P₁) + (2 * c) • P₂.comp (O.comp P₁)) (g h : H) :
    ⟪A g, P₂' (O (P₁ h))⟫_ℂ - ⟪g, P₂' (O' (P₁ h))⟫_ℂ - ⟪g, P₂ (O' (P₁' h))⟫_ℂ +
        ⟪g, P₂ (O (P₁' (A h)))⟫_ℂ - c * (⟪g, P₂ (O (Q₁ h))⟫_ℂ + ⟪g, Q₂ (O (P₁ h))⟫_ℂ) =
      ⟪g, P₂ (D (P₁ h))⟫_ℂ + 2 * c * ⟪g, P₂ (O (P₁ h))⟫_ℂ := by
  have h1 := congrArg (fun X : H →L[ℂ] H => ⟪g, X h⟫_ℂ) key
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    inner_add_right, inner_sub_right, inner_smul_right] at h1
  rw [hA]
  exact h1

namespace Quadratic

variable {W : Quadratic} {a : Weight} (B : DirichletEigenbasis U)
  (hU : Bornology.IsBounded (U : Set Point))

/-- The derivative of a mark along the gradient field, in complex coordinates. -/
theorem Agrees.inner_gradient (ha : W.Agrees a U) (m : Weight) {x : Point} (hx : x ∈ U) :
    ⟪a.complexGradient x, m.complexGradient x⟫_ℂ = ((fderiv ℝ m x (W.grad x) : ℝ) : ℂ) := by
  have h7 (i : Fin 3) : a.complexGradient x i = ((⟪W.grad x, frame i⟫_ℝ : ℝ) : ℂ) := by
    change ((fderiv ℝ a x (frame i) : ℝ) : ℂ) = _
    rw [ha.fderiv_eq hx, innerSL_apply_apply]
  have h8 : W.grad x = ∑ i, ⟪frame i, W.grad x⟫_ℝ • frame i := by
    conv_lhs => rw [← frame.sum_repr (W.grad x)]
    simp only [frame.repr_apply_apply]
  conv_rhs => rw [h8, map_sum, Complex.ofReal_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h7, map_smul, RCLike.inner_apply', Complex.conj_ofReal, real_inner_comm, smul_eq_mul,
    Complex.ofReal_mul]
  rfl

/-- The product rule for the generator with a mark in the middle. -/
theorem Agrees.product_rule (ha : W.Agrees a U) {m D : Weight}
    (hD : ∀ x ∈ U, D x = fderiv ℝ m x (W.grad x)) (j n : ℕ) :
    ⟪W.gen a (modeValue B j) (modeGrad B hU j), m.mul ℂ (modeValue B n)⟫_ℂ +
      ⟪m.mul ℂ (modeValue B j), W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ =
      -⟪modeValue B j, D.mul ℂ (modeValue B n)⟫_ℂ := by
  have h1 := ha.gen_skew (inForm_mode B hU j)
    ((inForm_mode B hU n).mul m (U' := U) inter_subset_right)
  have h2 : W.gen a (m.mul ℂ (modeValue B n))
      (m.mul Jet (modeGrad B hU n) + m.slopeMul (modeValue B n)) =
      m.mul ℂ (W.gen a (modeValue B n) (modeGrad B hU n)) + D.mul ℂ (modeValue B n) := by
    set q := modeValue B n
    set Q := modeGrad B hU n
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (a.slopeDot (m.mul Jet Q + m.slopeMul q))
        (((3 * W.square : ℝ) : ℂ) • m.mul ℂ q),
      Lp.coeFn_smul ((3 * W.square : ℝ) : ℂ) (m.mul ℂ q),
      a.coeFn_slopeDot (m.mul Jet Q + m.slopeMul q),
      Lp.coeFn_add (m.mul Jet Q) (m.slopeMul q), m.coeFn_mul Q, m.coeFn_slopeMul q,
      m.coeFn_mul q, D.coeFn_mul q, m.coeFn_mul (W.gen a q Q), physical_ae_zero (B.basis n),
      Lp.coeFn_add (m.mul ℂ (W.gen a q Q)) (D.mul ℂ q),
      Lp.coeFn_add (a.slopeDot Q) (((3 * W.square : ℝ) : ℂ) • q),
      (a.coeFn_slopeDot Q).and (Lp.coeFn_smul ((3 * W.square : ℝ) : ℂ) q)]
      with x e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    rw [e11, Pi.add_apply, e9, e8, gen, e1, Pi.add_apply, e3, e2, Pi.smul_apply, e4, Pi.add_apply,
      e5, e6, e7, gen, e12, Pi.add_apply, e13.1, e13.2, Pi.smul_apply, inner_add_right,
      inner_smul_right, inner_smul_right]
    by_cases hx : x ∈ U
    · rw [ha.inner_gradient m hx, hD x hx]
      simp only [smul_eq_mul]
      ring
    · have h3 : q x = 0 := e10 hx
      rw [h3]
      simp only [smul_eq_mul]
      ring
  rw [h2, inner_add_right, ← m.inner_mul_left] at h1
  linear_combination h1

include hU in
/-- The mark times an eigenvector comes from the energy space. -/
theorem exists_energy_mark (m : Weight) (n : ℕ) :
    ∃ v : Energy U, inclusion U v = weightOp U m (B.basis n) := by
  obtain ⟨v, h1, _⟩ := InForm.exists_energy hU
    ((inForm_mode B hU n).mul m (U' := U) inter_subset_right)
  exact ⟨v, Subtype.ext h1⟩

theorem off_mark (m : Weight) {S : Set Point} (hm : tsupport m ⊆ S) (q : Ambient ℂ) :
    Off (m.mul ℂ q) S := by
  filter_upwards [m.coeFn_mul q] with x h1 hx
  rw [h1, image_eq_zero_of_notMem_tsupport fun h => hx (hm h), Complex.ofReal_zero, zero_smul]

/-- A word with two tested velocity waves and one mark. -/
def flightWord (β₁ β₂ : TimeTest) (m : Weight) (g h : Physical U) : ℂ :=
  ⟪g, (dirichletForm B hU).sinWave β₂
    (weightOp U m ((dirichletForm B hU).sinWave β₁ h))⟫_ℂ

theorem sinWave_mode (β : TimeTest) (n : ℕ) :
    (dirichletForm B hU).sinWave β (B.basis n) =
      β.sinSymbol (eigenFrequency B n) • B.basis n :=
  (dirichletForm B hU).sinWave_basis β n

theorem inner_sinWave_mode (β : TimeTest) (n : ℕ) (x : Physical U) :
    ⟪B.basis n, (dirichletForm B hU).sinWave β x⟫_ℂ =
      β.sinSymbol (eigenFrequency B n) * ⟪B.basis n, x⟫_ℂ :=
  (dirichletForm B hU).inner_sinWave β n x

include hU in
/-- Operators on the physical space are determined by their matrix elements. -/
theorem eq_of_modes {X Y : Physical U →L[ℂ] Physical U}
    (h : ∀ j n, ⟪B.basis j, X (B.basis n)⟫_ℂ = ⟪B.basis j, Y (B.basis n)⟫_ℂ) : X = Y :=
  (dirichletForm B hU).eq_of_matrix h

variable {x₀ : Point} {r r₀ T : ℝ} {m am D : Weight} {β₁ β₂ : TimeTest}

/-- The first exchange formula at a localized mark. -/
theorem Preserves.exchange_first (hW : W.Preserves U x₀ r) (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀)
    (hT : r₀ + T < r) (hm : tsupport m ⊆ Metric.closedBall x₀ r₀)
    (h₁ : ∀ t, β₁ t ≠ 0 → |t| < T) (j n : ℕ) :
    ⟪weightOp U m (B.basis j),
        (dirichletForm B hU).sinWave β₁.der (weightOp U a (B.basis n))⟫_ℂ =
      β₁.der.sinSymbol (eigenFrequency B n) *
          ⟪weightOp U m (B.basis j), weightOp U a (B.basis n)⟫_ℂ -
        β₁.time.sinSymbol (eigenFrequency B n) *
          ⟪((weightOp U m (B.basis j) : Physical U) : Ambient ℂ),
            W.gen a (modeValue B n) (modeGrad B hU n)⟫_ℂ +
        (W.square : ℂ) * (β₁.timeSq.der.sinSymbol (eigenFrequency B n) +
          β₁.time.sinSymbol (eigenFrequency B n)) *
            ⟪weightOp U m (B.basis j), B.basis n⟫_ℂ := by
  obtain ⟨u, hu⟩ := exists_energy_mark B hU m j
  have hu' : Off ((inclusion U u : Physical U) : Ambient ℂ) (Metric.closedBall x₀ r₀) := by
    rw [hu]
    exact off_mark m hm _
  have e1 := hW.tested_exchange B hU ha hr₀ hT hu' n β₁ h₁
  rwa [hu] at e1

/-- The second exchange formula at a localized mark. -/
theorem Preserves.exchange_second (hW : W.Preserves U x₀ r) (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀)
    (hT : r₀ + T < r) (hm : tsupport m ⊆ Metric.closedBall x₀ r₀)
    (h₂ : ∀ t, β₂ t ≠ 0 → |t| < T) (j n : ℕ) :
    ⟪weightOp U a (B.basis j),
        (dirichletForm B hU).sinWave β₂.der (weightOp U m (B.basis n))⟫_ℂ =
      β₂.der.sinSymbol (eigenFrequency B j) *
          ⟪weightOp U a (B.basis j), weightOp U m (B.basis n)⟫_ℂ -
        β₂.time.sinSymbol (eigenFrequency B j) *
          ⟪W.gen a (modeValue B j) (modeGrad B hU j),
            ((weightOp U m (B.basis n) : Physical U) : Ambient ℂ)⟫_ℂ +
        (W.square : ℂ) * (β₂.timeSq.der.sinSymbol (eigenFrequency B j) +
          β₂.time.sinSymbol (eigenFrequency B j)) *
            ⟪B.basis j, weightOp U m (B.basis n)⟫_ℂ := by
  obtain ⟨v, hv⟩ := exists_energy_mark B hU m n
  have hv' : Off ((inclusion U v : Physical U) : Ambient ℂ) (Metric.closedBall x₀ r₀) := by
    rw [hv]
    exact off_mark m hm _
  have e2 := hW.tested_exchange_left B hU ha hr₀ hT hv' j β₂ h₂
  rwa [hv] at e2

/-- The two flight identity between operators. -/
theorem Preserves.two_flights_operator (hW : W.Preserves U x₀ r) (ha : W.Agrees a U)
    (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r)
    (hm : tsupport m ⊆ Metric.closedBall x₀ r₀) (ham : ∀ x ∈ U, am x = a x * m x)
    (hD : ∀ x ∈ U, D x = fderiv ℝ m x (W.grad x))
    (h₁ : ∀ t, β₁ t ≠ 0 → |t| < T) (h₂ : ∀ t, β₂ t ≠ 0 → |t| < T) :
    (weightOp U a).comp (((dirichletForm B hU).sinWave β₂.der).comp ((weightOp U m).comp
          ((dirichletForm B hU).sinWave β₁.time))) -
        ((dirichletForm B hU).sinWave β₂.der).comp ((weightOp U am).comp
          ((dirichletForm B hU).sinWave β₁.time)) -
        ((dirichletForm B hU).sinWave β₂.time).comp ((weightOp U am).comp
          ((dirichletForm B hU).sinWave β₁.der)) +
        ((dirichletForm B hU).sinWave β₂.time).comp ((weightOp U m).comp
          (((dirichletForm B hU).sinWave β₁.der).comp (weightOp U a))) -
        (W.square : ℂ) • (((dirichletForm B hU).sinWave β₂.time).comp ((weightOp U m).comp
            ((dirichletForm B hU).sinWave β₁.timeSq.der)) +
          ((dirichletForm B hU).sinWave β₂.timeSq.der).comp ((weightOp U m).comp
            ((dirichletForm B hU).sinWave β₁.time))) =
      ((dirichletForm B hU).sinWave β₂.time).comp ((weightOp U D).comp
          ((dirichletForm B hU).sinWave β₁.time)) +
        (2 * (W.square : ℂ)) • ((dirichletForm B hU).sinWave β₂.time).comp ((weightOp U m).comp
          ((dirichletForm B hU).sinWave β₁.time)) := by
  refine eq_of_modes B hU fun j n => ?_
  have hc := (weightOp_mul (fun x hx => (ham x hx).trans (mul_comm _ _)) (B.basis n)).symm.trans
    (weightOp_mul ham (B.basis n))
  exact flights_matrix (inner_weightOp_left a) (inner_weightOp_left m)
    (sinWave_mode B hU β₁.time n) (sinWave_mode B hU β₁.der n) (sinWave_mode B hU β₁.timeSq.der n)
    (inner_sinWave_mode B hU β₂.time j) (inner_sinWave_mode B hU β₂.der j)
    (inner_sinWave_mode B hU β₂.timeSq.der j) (weightOp_mul ham (B.basis n)) hc
    (hW.exchange_first B hU ha hr₀ hT hm h₁ j n) (hW.exchange_second B hU ha hr₀ hT hm h₂ j n)
    (ha.product_rule B hU hD j n)

/-- The exact identity for two consecutive flights around a localized mark. -/
theorem Preserves.two_flights (hW : W.Preserves U x₀ r)
    (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r)
    (hm : tsupport m ⊆ Metric.closedBall x₀ r₀) (ham : ∀ x ∈ U, am x = a x * m x)
    (hD : ∀ x ∈ U, D x = fderiv ℝ m x (W.grad x)) (β₁ β₂ : TimeTest)
    (h₁ : ∀ t, β₁ t ≠ 0 → |t| < T) (h₂ : ∀ t, β₂ t ≠ 0 → |t| < T) (g h : Physical U) :
    flightWord B hU β₁.time β₂.der m (weightOp U a g) h -
      flightWord B hU β₁.time β₂.der am g h -
      flightWord B hU β₁.der β₂.time am g h +
      flightWord B hU β₁.der β₂.time m g (weightOp U a h) -
      W.square * (flightWord B hU β₁.timeSq.der β₂.time m g h +
        flightWord B hU β₁.time β₂.timeSq.der m g h) =
    flightWord B hU β₁.time β₂.time D g h +
      2 * W.square * flightWord B hU β₁.time β₂.time m g h :=
  flights_pairing (inner_weightOp_left a)
    (hW.two_flights_operator B hU ha hr₀ hT hm ham hD h₁ h₂) g h

end Quadratic

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
