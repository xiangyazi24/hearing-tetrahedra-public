import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Induction
import HearingTetrahedra.Wave.ForbiddenTrace.ConicMark

/-! # Complex marks around two flights

A complex mark is the sum of its real and imaginary parts, each a real multiplier. Bounds
for the words with real marks give the norm of the operator with three complex marks. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff Distributions
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

variable {U : Opens Point}

/-- The real part of a complex mark. -/
def rePart (c : Point → ℂ) (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) : SpaceTest :=
  ⟨fun x => (c x).re, Complex.reCLM.contDiff.comp hc,
    hs.comp_left (g := Complex.re) Complex.zero_re⟩

/-- The imaginary part of a complex mark. -/
def imPart (c : Point → ℂ) (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) : SpaceTest :=
  ⟨fun x => (c x).im, Complex.imCLM.contDiff.comp hc,
    hs.comp_left (g := Complex.im) Complex.zero_im⟩

/-- The values of a test function in the closed range. -/
theorem coeFn_testLp_scalar (f : 𝓓(U, ℂ)) :
    (testLp U f : Point → ℂ) =ᵐ[volume] (f : Point → ℂ) :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

/-- A complex mark is the combination of its two real parts. -/
theorem scalarFactor_split {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hb : ∀ x, ‖c x‖ ≤ 1) (y : Physical U) :
    physicalScalarFactor U c y =
      weightOp U (rePart c hc hs).weight y + Complex.I • weightOp U (imPart c hc hs).weight y := by
  have h1 : (fun y : Physical U => physicalScalarFactor U c y) = fun y : Physical U =>
      weightOp U (rePart c hc hs).weight y + Complex.I • weightOp U (imPart c hc hs).weight y := by
    refine (dense_toClosedRange (testLp (V := ℂ) U)).equalizer
      (physicalScalarFactor U c).continuous
      ((weightOp U (rePart c hc hs).weight).continuous.add
        ((weightOp U (imPart c hc hs).weight).continuous.const_smul Complex.I))
      (funext fun f => Subtype.ext ?_)
    change (physicalScalarFactor U c (testValue U f) : Ambient ℂ) =
      (rePart c hc hs).weight.mul ℂ (testLp U f) +
        Complex.I • (imPart c hc hs).weight.mul ℂ (testLp U f)
    rw [(physicalScalarFactor_spec U c hc 1 zero_le_one hb).1]
    change testLp U (smoothScalarTests U c f) = _
    apply Lp.ext
    filter_upwards [coeFn_testLp_scalar (smoothScalarTests U c f), coeFn_testLp_scalar f,
      (rePart c hc hs).weight.coeFn_mul (testLp U f),
      (imPart c hc hs).weight.coeFn_mul (testLp U f),
      Lp.coeFn_smul Complex.I ((imPart c hc hs).weight.mul ℂ (testLp U f)),
      Lp.coeFn_add ((rePart c hc hs).weight.mul ℂ (testLp U f))
        (Complex.I • (imPart c hc hs).weight.mul ℂ (testLp U f))] with x e1 e2 e3 e4 e5 e6
    rw [e1, e6, Pi.add_apply, e5, Pi.smul_apply, e3, e4, e2, smoothScalarTests_apply U hc]
    change c x * f x = ((c x).re : ℂ) • f x + Complex.I • ((c x).im : ℂ) • f x
    simp only [smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im (c x)]
    ring
  exact congrFun h1 y

/-- A localized mark localizes. -/
theorem vecClass_weightOp {x₀ : Point} {s : ℝ} {m : SpaceTest}
    (hm : tsupport m ⊆ closedBall x₀ s) (hb : ∀ x, ‖m x‖ ≤ 1) (y : Physical U) :
    VecClass x₀ s ‖y‖ (weightOp U m.weight y) := by
  refine ⟨?_, Quadratic.off_mark m.weight hm _⟩
  have h := Frame.norm_weightOp_le (U := U) (a := m.weight) hb y
  rwa [one_mul] at h

theorem norm_rePart_le {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hb : ∀ x, ‖c x‖ ≤ 1) (x : Point) : ‖rePart c hc hs x‖ ≤ 1 :=
  (Complex.abs_re_le_norm (c x)).trans (hb x)

theorem norm_imPart_le {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hb : ∀ x, ‖c x‖ ≤ 1) (x : Point) : ‖imPart c hc hs x‖ ≤ 1 :=
  (Complex.abs_im_le_norm (c x)).trans (hb x)

theorem tsupport_rePart {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) :
    tsupport (rePart c hc hs) ⊆ tsupport c :=
  closure_mono fun x hx h0 => hx (by
    change (c x).re = 0
    rw [h0, Complex.zero_re])

theorem tsupport_imPart {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) :
    tsupport (imPart c hc hs) ⊆ tsupport c :=
  closure_mono fun x hx h0 => hx (by
    change (c x).im = 0
    rw [h0, Complex.zero_im])

theorem norm_inner_self_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (z : H) :
    ‖⟪z, z⟫_ℂ‖ = ‖z‖ * ‖z‖ := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]

/-- Three complex multipliers around two operators, from the matrix elements with real
multipliers. -/
theorem norm_three_split_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S₁ S₂ P₀ P₁ P₂ X₀ Y₀ X₁ Y₁ X₂ Y₂ : H →L[ℂ] H} {K : ℝ} (hK : 0 ≤ K)
    (e₀ : ∀ y, P₀ y = X₀ y + Complex.I • Y₀ y) (e₁ : ∀ y, P₁ y = X₁ y + Complex.I • Y₁ y)
    (e₂ : ∀ y, P₂ y = X₂ y + Complex.I • Y₂ y)
    (hX : ∀ u w, ⟪X₂ u, w⟫_ℂ = ⟪u, X₂ w⟫_ℂ) (hY : ∀ u w, ⟪Y₂ u, w⟫_ℂ = ⟪u, Y₂ w⟫_ℂ)
    (h : ∀ O : H →L[ℂ] H, O = X₁ ∨ O = Y₁ → ∀ G : H →L[ℂ] H, G = X₂ ∨ G = Y₂ →
      ∀ L : H →L[ℂ] H, L = X₀ ∨ L = Y₀ → ∀ z y,
        ‖⟪G z, S₂ (O (S₁ (L y)))⟫_ℂ‖ ≤ K * (‖z‖ * ‖y‖)) :
    ‖P₂.comp (S₂.comp (P₁.comp (S₁.comp P₀)))‖ ≤ 8 * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  set z := P₂ (S₂ (P₁ (S₁ (P₀ y)))) with hz
  change ‖z‖ ≤ 8 * K * ‖y‖
  -- a sum of two terms
  have two {u v : ℂ} {X : ℝ} (hu : ‖u‖ ≤ X) (hv : ‖v‖ ≤ X) : ‖u + Complex.I * v‖ ≤ 2 * X := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  have mid (G : H →L[ℂ] H) (hG : G = X₂ ∨ G = Y₂) (L : H →L[ℂ] H) (hL : L = X₀ ∨ L = Y₀) :
      ‖⟪G z, S₂ (P₁ (S₁ (L y)))⟫_ℂ‖ ≤ 2 * (K * (‖z‖ * ‖y‖)) := by
    rw [e₁, map_add, map_smul, inner_add_right, inner_smul_right]
    exact two (h _ (Or.inl rfl) G hG L hL z y) (h _ (Or.inr rfl) G hG L hL z y)
  have last (G : H →L[ℂ] H) (hG : G = X₂ ∨ G = Y₂) :
      ‖⟪G z, S₂ (P₁ (S₁ (P₀ y)))⟫_ℂ‖ ≤ 2 * (2 * (K * (‖z‖ * ‖y‖))) := by
    rw [e₀, map_add, map_add, map_add, map_smul, map_smul, map_smul, inner_add_right,
      inner_smul_right]
    exact two (mid G hG _ (Or.inl rfl)) (mid G hG _ (Or.inr rfl))
  have h3 : ⟪z, z⟫_ℂ = ⟪X₂ z, S₂ (P₁ (S₁ (P₀ y)))⟫_ℂ +
      Complex.I * ⟪Y₂ z, S₂ (P₁ (S₁ (P₀ y)))⟫_ℂ := by
    rw [hX, hY, ← inner_smul_right, ← inner_add_right, ← e₂]
  have h4 : ‖z‖ * ‖z‖ ≤ 2 * (2 * (2 * (K * (‖z‖ * ‖y‖)))) := by
    have h5 := two (last _ (Or.inl rfl)) (last _ (Or.inr rfl))
    rwa [← h3, norm_inner_self_mul] at h5
  rcases (norm_nonneg z).eq_or_lt with h6 | h6
  · rw [← h6]
    positivity
  · refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) h6
    ring

/-- Three complex marks around two operators, from the matrix elements between localized
vectors with a real middle mark. -/
theorem norm_three_marks_le {S₁ S₂ : Physical U →L[ℂ] Physical U} {x₀ x₂ : Point} {s K : ℝ}
    (hK : 0 ≤ K) {c₀ c₁ c₂ : Point → ℂ}
    (h0 : ContDiff ℝ ∞ c₀) (h1 : ContDiff ℝ ∞ c₁) (h2 : ContDiff ℝ ∞ c₂)
    (k0 : HasCompactSupport c₀) (k1 : HasCompactSupport c₁) (k2 : HasCompactSupport c₂)
    (b0 : ∀ x, ‖c₀ x‖ ≤ 1) (b1 : ∀ x, ‖c₁ x‖ ≤ 1) (b2 : ∀ x, ‖c₂ x‖ ≤ 1)
    (t0 : tsupport c₀ ⊆ closedBall x₀ s) (t2 : tsupport c₂ ⊆ closedBall x₂ s)
    (H : ∀ m : SpaceTest, m = rePart c₁ h1 k1 ∨ m = imPart c₁ h1 k1 →
      ∀ (A₄ A₅ : ℝ) (g h : Physical U), VecClass x₂ s A₄ g → VecClass x₀ s A₅ h →
        ‖⟪g, S₂ (weightOp U m.weight (S₁ h))⟫_ℂ‖ ≤ K * (A₄ * A₅)) :
    ‖(physicalScalarFactor U c₂).comp (S₂.comp ((physicalScalarFactor U c₁).comp
      (S₁.comp (physicalScalarFactor U c₀))))‖ ≤ 8 * K := by
  refine norm_three_split_le hK (scalarFactor_split h0 k0 b0) (scalarFactor_split h1 k1 b1)
    (scalarFactor_split h2 k2 b2) (inner_weightOp_left _) (inner_weightOp_left _)
    fun O hO G hG L hL z y => ?_
  have vG : VecClass x₂ s ‖z‖ (G z) := by
    rcases hG with rfl | rfl
    · exact vecClass_weightOp ((tsupport_rePart h2 k2).trans t2) (norm_rePart_le h2 k2 b2) z
    · exact vecClass_weightOp ((tsupport_imPart h2 k2).trans t2) (norm_imPart_le h2 k2 b2) z
  have vL : VecClass x₀ s ‖y‖ (L y) := by
    rcases hL with rfl | rfl
    · exact vecClass_weightOp ((tsupport_rePart h0 k0).trans t0) (norm_rePart_le h0 k0 b0) y
    · exact vecClass_weightOp ((tsupport_imPart h0 k0).trans t0) (norm_imPart_le h0 k0 b0) y
  rcases hO with rfl | rfl
  · exact H _ (Or.inl rfl) _ _ _ _ vG vL
  · exact H _ (Or.inr rfl) _ _ _ _ vG vL

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
