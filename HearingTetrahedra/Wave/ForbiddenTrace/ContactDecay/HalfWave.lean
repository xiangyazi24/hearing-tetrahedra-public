import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Marks
import HearingTetrahedra.Wave.ForbiddenTrace.SpareSheet

/-! # Half waves and tested velocity waves

A tested half wave is minus twice the velocity wave tested against the derivative of the
oscillating window, up to the half wave on the opposite sheet. That one is small at high
time frequency. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

variable {U : Opens Point} (B : DirichletEigenbasis U)
  (hU : Bornology.IsBounded (U : Set Point))

/-- The two sheets of a tested half wave add up to a tested velocity wave. -/
theorem add_halfWaves (η : 𝓢(ℝ, ℂ)) (c : ℝ) (b : TimeTest)
    (hb : ∀ t, b t = Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) * η t) :
    diagMultiplier B.basis (spareSymbol B η c (-1)) =
      (-2 : ℂ) • (dirichletForm B hU).sinWave b.der -
        diagMultiplier B.basis (spareSymbol B η c 1) := by
  have hdiag (F : BoundedSymbol ℕ) (p : ℕ) (x : Physical U) :
      ⟪B.basis p, diagMultiplier B.basis F x⟫_ℂ = F p * ⟪B.basis p, x⟫_ℂ := by
    simpa only [B.basis.repr_apply_apply] using repr_diagMultiplier B.basis F x p
  refine (dirichletForm B hU).eq_of_matrix fun j n => ?_
  change ⟪B.basis j, diagMultiplier B.basis (spareSymbol B η c (-1)) (B.basis n)⟫_ℂ =
    ⟪B.basis j, (-2 : ℂ) • (dirichletForm B hU).sinWave b.der (B.basis n) -
      diagMultiplier B.basis (spareSymbol B η c 1) (B.basis n)⟫_ℂ
  have h1 : ⟪B.basis j, (dirichletForm B hU).sinWave b.der (B.basis n)⟫_ℂ =
      b.der.sinSymbol (eigenFrequency B j) * ⟪B.basis j, B.basis n⟫_ℂ :=
    (dirichletForm B hU).inner_sinWave b.der j (B.basis n)
  have h6 (s t : Physical U) : ⟪B.basis j, (-2 : ℂ) • s - t⟫_ℂ =
      -2 * ⟪B.basis j, s⟫_ℂ - ⟪B.basis j, t⟫_ℂ := by
    simp only [Submodule.coe_inner, Submodule.coe_smul, inner_sub_right, inner_smul_right]
  refine Eq.trans ?_ (h6 _ _).symm
  rw [hdiag, hdiag, h1, spareSymbol_apply, spareSymbol_apply]
  set w := eigenFrequency B j with hw
  have hwpos : 0 < w := (dirichletForm B hU).freq_pos j
  have h2 : b.der.sinSymbol w = -b.cosSymbol w := by rw [b.cosSymbol_eq hwpos, neg_neg]
  have hc (σ : ℝ) : Continuous fun t : ℝ => Complex.exp (Complex.I * ((σ * t : ℝ) : ℂ)) := by
    fun_prop
  have h3 (σ : ℝ) : angularWindow η (c + σ) =
      ∫ t, b t * Complex.exp (Complex.I * ((σ * t : ℝ) : ℂ)) := by
    rw [angularWindow_eq_integral]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change _ = b t * _
    rw [hb, mul_right_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have h4 : angularWindow η (c + -1 * w) + angularWindow η (c + 1 * w) = 2 * b.cosSymbol w := by
    rw [h3, h3, ← integral_add (b.integrable_mul (hc _)) (b.integrable_mul (hc _)),
      TimeTest.cosSymbol, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change b t * _ + b t * _ = 2 * (b t * _)
    rw [Complex.ofReal_cos, Complex.cos]
    have e1 : Complex.I * ((-1 * w * t : ℝ) : ℂ) = -((w * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have e2 : Complex.I * ((1 * w * t : ℝ) : ℂ) = ((w * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e1, e2]
    ring
  have h5 : angularWindow η (c + -1 * Real.sqrt (B.value j)) =
      2 * b.cosSymbol w - angularWindow η (c + 1 * Real.sqrt (B.value j)) :=
    eq_sub_of_add_eq h4
  rw [h5, h2]
  ring

/-- The half wave on the opposite sheet is small at high time frequency. -/
theorem norm_opposite_le (η : 𝓢(ℝ, ℂ)) {k l : ℝ} (hk : 0 ≤ k) (N : ℕ) :
    ‖diagMultiplier B.basis (spareSymbol B η (k + l) 1)‖ * k ^ N ≤
      (1 + |l|) ^ N * angularBound η 0 N := by
  have h1 (j : ℕ) : k ^ N * ‖spareSymbol B η (k + l) 1 j‖ ≤
      (1 + |l|) ^ N * angularBound η 0 N := by
    rw [spareSymbol_apply]
    set σ := k + l + 1 * Real.sqrt (B.value j) with hσ
    have h2 : k ≤ (1 + |l|) * (1 + |σ|) := by
      have h3 := le_abs_self σ
      have h4 := neg_abs_le l
      have h5 := Real.sqrt_nonneg (B.value j)
      have h6 := mul_nonneg (abs_nonneg l) (abs_nonneg σ)
      nlinarith
    calc k ^ N * ‖angularWindow η σ‖ ≤ ((1 + |l|) * (1 + |σ|)) ^ N * ‖angularWindow η σ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk h2 N) (norm_nonneg _)
      _ = (1 + |l|) ^ N * ((1 + |σ|) ^ N * ‖angularWindow η σ‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (angularWindow_decay η N σ) (by positivity)
  rcases hk.eq_or_lt with h0 | h0
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pow_zero, pow_zero, mul_one, one_mul]
      refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun j => ?_)
      simpa using h1 j
    · rw [← h0, zero_pow hN.ne', mul_zero]
      exact (mul_nonneg (pow_nonneg hk N) (norm_nonneg _)).trans (h1 0)
  · rw [← le_div_iff₀ (pow_pos h0 N)]
    refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun j => ?_)
    rw [le_div_iff₀ (pow_pos h0 N), mul_comm]
    exact h1 j

variable {B hU} in
/-- Both flights tested against the derivatives of the oscillating windows. -/
theorem Frame.norm_derived_word_le {W : Quadratic} {a : Weight} {F : Frame U W a} {N : ℕ} {K : ℝ}
    (hK : ∀ k : ℝ, 0 < k → F.WordBound B hU k N (K / k ^ N)) {A₁ A₂ A₃ A₄ A₅ : ℝ}
    {b₁ b₂ : TimeTest} {m : SpaceTest} {g h : Physical U}
    (d : F.Data N A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (d₁ : TimeClass F.τ₁ F.s N A₁ b₁.der)
    (d₂ : TimeClass F.τ₂ F.s N A₂ b₂.der) {k : ℝ} (hk : 1 ≤ k) :
    ‖Quadratic.flightWord B hU (b₁.mod k).der (b₂.mod k).der m.weight g h‖ ≤
      4 * k ^ 2 * (K / k ^ N) * (A₁ * A₂ * A₃ * A₄ * A₅) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have e1 : Quadratic.flightWord B hU (b₁.mod k).der (b₂.mod k).der m.weight g h =
      (Complex.I * k) * ((Complex.I * k) * word B hU k b₁ b₂ m g h + word B hU k b₁ b₂.der m g h) +
        ((Complex.I * k) * word B hU k b₁.der b₂ m g h + word B hU k b₁.der b₂.der m g h) := by
    rw [flightWord_left B hU (b₁.der_mod k), flightWord_right B hU (b₂.der_mod k),
      flightWord_right B hU (b₂.der_mod k)]
    rfl
  set X := K / k ^ N * (A₁ * A₂ * A₃ * A₄ * A₅) with hX
  have w1 : ‖word B hU k b₁ b₂ m g h‖ ≤ X := hK k hk0 _ _ _ _ _ _ _ _ _ _ d
  have w2 : ‖word B hU k b₁ b₂.der m g h‖ ≤ X :=
    hK k hk0 _ _ _ _ _ _ _ _ _ _ ⟨d.first, d₂, d.mark, d.left, d.right⟩
  have w3 : ‖word B hU k b₁.der b₂ m g h‖ ≤ X :=
    hK k hk0 _ _ _ _ _ _ _ _ _ _ ⟨d₁, d.second, d.mark, d.left, d.right⟩
  have w4 : ‖word B hU k b₁.der b₂.der m g h‖ ≤ X :=
    hK k hk0 _ _ _ _ _ _ _ _ _ _ ⟨d₁, d₂, d.mark, d.left, d.right⟩
  have hX0 : 0 ≤ X := (norm_nonneg _).trans w1
  have hI (u : ℂ) : ‖Complex.I * k * u‖ = k * ‖u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hk0.le]
  have st {u v : ℂ} {Y : ℝ} (hu : ‖u‖ ≤ Y) (hv : ‖v‖ ≤ Y) :
      ‖Complex.I * k * u + v‖ ≤ 2 * k * Y := by
    have hY : 0 ≤ Y := (norm_nonneg _).trans hu
    refine (norm_add_le _ _).trans ?_
    rw [hI]
    nlinarith
  rw [e1]
  exact (st (st w1 w2) (st w3 w4)).trans (le_of_eq (by rw [hX]; ring))

/-- Three marks around two half waves. -/
theorem norm_three_marks_halfWaves_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G₁ G₂ P₁ P₂ S₁ S₂ M₀ M₁ M₂ : H →L[ℂ] H}
    {b ε T : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (e₁ : G₁ = (-2 : ℂ) • S₁ - P₁)
    (e₂ : G₂ = (-2 : ℂ) • S₂ - P₂) (g₁ : ‖G₁‖ ≤ b) (g₂ : ‖G₂‖ ≤ b) (p₁ : ‖P₁‖ ≤ ε)
    (p₂ : ‖P₂‖ ≤ ε) (p₂' : ‖P₂‖ ≤ b) (m₀ : ‖M₀‖ ≤ 1) (m₁ : ‖M₁‖ ≤ 1) (m₂ : ‖M₂‖ ≤ 1)
    (hT : ‖M₂.comp (S₂.comp (M₁.comp (S₁.comp M₀)))‖ ≤ T) :
    ‖M₂.comp (G₂.comp (M₁.comp (G₁.comp M₀)))‖ ≤ 4 * T + 3 * b * ε := by
  have nm {X Y : H →L[ℂ] H} {x y : ℝ} (hx0 : 0 ≤ x) (hX : ‖X‖ ≤ x)
      (hY : ‖Y‖ ≤ y) : ‖X.comp Y‖ ≤ x * y :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) hx0)
  have five {X Y : H →L[ℂ] H} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
      (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) :
      ‖M₂.comp (X.comp (M₁.comp (Y.comp M₀)))‖ ≤ x * y := by
    have h := nm zero_le_one m₂ (nm hx0 hX (nm zero_le_one m₁ (nm hy0 hY m₀)))
    simpa using h
  have key : M₂.comp (G₂.comp (M₁.comp (G₁.comp M₀))) =
      (4 : ℂ) • M₂.comp (S₂.comp (M₁.comp (S₁.comp M₀))) -
        M₂.comp (P₂.comp (M₁.comp (G₁.comp M₀))) -
        M₂.comp ((G₂ + P₂).comp (M₁.comp (P₁.comp M₀))) := by
    rw [e₁, e₂]
    ext1 y
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, map_sub,
      map_add, map_smul]
    module
  have h1 := five hε hb p₂ g₁
  have h2 : ‖M₂.comp ((G₂ + P₂).comp (M₁.comp (P₁.comp M₀)))‖ ≤ (b + b) * ε :=
    five (add_nonneg hb hb) hε ((norm_add_le _ _).trans (add_le_add g₂ p₂')) p₁
  have h3 : ‖(4 : ℂ) • M₂.comp (S₂.comp (M₁.comp (S₁.comp M₀)))‖ ≤ 4 * T := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    linarith
  rw [key]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
