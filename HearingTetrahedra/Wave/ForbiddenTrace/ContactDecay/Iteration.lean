import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Class

/-! # Decay of a word with two flights and a turn

The exact identity for two flights gains one inverse power of the time frequency for the
word multiplied by the turn. On a small ball the turn is a nonzero number up to small
multipliers, and the words with small multipliers are absorbed. Iteration gives decay of
every order for one size of the balls. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

namespace TimeTest

/-- The product with a unit character of time. -/
def mod (b : TimeTest) (k : ℝ) : TimeTest :=
  b.times (fun t => Complex.exp (Complex.I * (k * t)))
    ((contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)).cexp)

theorem mod_apply (b : TimeTest) (k t : ℝ) :
    b.mod k t = Complex.exp (Complex.I * (k * t)) * b t := rfl

theorem time_mod (b : TimeTest) (k : ℝ) : (b.mod k).time = b.time.mod k :=
  ext_test fun t => by
    rw [time_apply, mod_apply, mod_apply, time_apply]
    ring

theorem timeSq_mod (b : TimeTest) (k : ℝ) : (b.mod k).timeSq = b.timeSq.mod k :=
  ext_test fun t => by
    rw [timeSq_apply, mod_apply, mod_apply, timeSq_apply]
    ring

theorem der_mod (b : TimeTest) (k t : ℝ) :
    (b.mod k).der t = (Complex.I * k) * b.mod k t + b.der.mod k t := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k * t)))
      (Complex.exp (Complex.I * (k * t)) * (Complex.I * k)) t := by
    have h2 : HasDerivAt (fun t : ℝ => Complex.I * ((k : ℂ) * (t : ℂ))) (Complex.I * k) t := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (k : ℂ)).const_mul
        Complex.I).congr_deriv ?_
      simp
    exact h2.cexp
  refine ((b.mod k).hasDerivAt t).unique ((h1.mul (b.hasDerivAt t)).congr_deriv ?_)
  rw [mod_apply, mod_apply]
  ring

theorem norm_mod (b : TimeTest) (k t : ℝ) : ‖b.mod k t‖ = ‖b t‖ := by
  have h : ‖Complex.exp (Complex.I * (k * t))‖ = 1 := by
    rw [← Complex.ofReal_mul]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [mod_apply, norm_mul, h, one_mul]

theorem mod_ne_zero {b : TimeTest} {k t : ℝ} (h : b.mod k t ≠ 0) : b t ≠ 0 := by
  rw [mod_apply] at h
  exact right_ne_zero_of_mul h

theorem moment_mod (b : TimeTest) (k : ℝ) : (b.mod k).moment = b.moment := by
  unfold moment
  simp only [norm_mod]

end TimeTest

section Pairing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S S' S'' R O O' O'' : H →L[ℂ] H}
  {g g' g'' h h' h'' : H} {c : ℂ}

theorem pairing_left (e : S = c • S' + S'') :
    ⟪g, R (O (S h))⟫_ℂ = c * ⟪g, R (O (S' h))⟫_ℂ + ⟪g, R (O (S'' h))⟫_ℂ := by
  rw [e, add_apply, smul_apply, map_add, map_add, map_smul, map_smul, inner_add_right,
    inner_smul_right]

theorem pairing_right (e : S = c • S' + S'') :
    ⟪g, S (O (R h))⟫_ℂ = c * ⟪g, S' (O (R h))⟫_ℂ + ⟪g, S'' (O (R h))⟫_ℂ := by
  rw [e, add_apply, smul_apply, inner_add_right, inner_smul_right]

theorem pairing_mark (e : ∀ y, O y = c • O' y + O'' y) :
    ⟪g, S (O (R h))⟫_ℂ = c * ⟪g, S (O' (R h))⟫_ℂ + ⟪g, S (O'' (R h))⟫_ℂ := by
  rw [e, map_add, map_smul, inner_add_right, inner_smul_right]

theorem pairing_first {c : ℝ} (e : g = (c : ℂ) • g' + g'') (y : H) :
    ⟪g, y⟫_ℂ = c * ⟪g', y⟫_ℂ + ⟪g'', y⟫_ℂ := by
  rw [e, inner_add_left, inner_smul_left, Complex.conj_ofReal]

theorem pairing_last (e : h = c • h' + h'') :
    ⟪g, S (O (R h))⟫_ℂ = c * ⟪g, S (O (R h'))⟫_ℂ + ⟪g, S (O (R h''))⟫_ℂ := by
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, inner_add_right,
    inner_smul_right]

end Pairing

variable {U : Opens Point} (B : DirichletEigenbasis U)
  (hU : Bornology.IsBounded (U : Set Point))

/-- A word with two flights tested at a common time frequency. -/
def word (k : ℝ) (b₁ b₂ : TimeTest) (m : SpaceTest) (g h : Physical U) : ℂ :=
  Quadratic.flightWord B hU (b₁.mod k) (b₂.mod k) m.weight g h

variable {k : ℝ} {b₁ b₂ γ ρ : TimeTest} {m m' m'' : SpaceTest} {g g' g'' h : Physical U}

theorem flightWord_left {β₁ β₂ : TimeTest} {γ ρ : TimeTest} {c : ℂ} {a : Weight}
    (hβ : ∀ t, β₁ t = c * γ t + ρ t) :
    Quadratic.flightWord B hU β₁ β₂ a g h =
      c * Quadratic.flightWord B hU γ β₂ a g h + Quadratic.flightWord B hU ρ β₂ a g h :=
  pairing_left ((dirichletForm B hU).sinWave_linear hβ)

theorem flightWord_right {β₁ β₂ : TimeTest} {γ ρ : TimeTest} {c : ℂ} {a : Weight}
    (hβ : ∀ t, β₂ t = c * γ t + ρ t) :
    Quadratic.flightWord B hU β₁ β₂ a g h =
      c * Quadratic.flightWord B hU β₁ γ a g h + Quadratic.flightWord B hU β₁ ρ a g h :=
  pairing_right ((dirichletForm B hU).sinWave_linear hβ)

theorem word_left {c : ℂ} (hb : ∀ t, b₁ t = c * γ t + ρ t) :
    word B hU k b₁ b₂ m g h = c * word B hU k γ b₂ m g h + word B hU k ρ b₂ m g h :=
  flightWord_left B hU fun t => by
    rw [TimeTest.mod_apply, TimeTest.mod_apply, TimeTest.mod_apply, hb]
    ring

theorem word_right {c : ℂ} (hb : ∀ t, b₂ t = c * γ t + ρ t) :
    word B hU k b₁ b₂ m g h = c * word B hU k b₁ γ m g h + word B hU k b₁ ρ m g h :=
  flightWord_right B hU fun t => by
    rw [TimeTest.mod_apply, TimeTest.mod_apply, TimeTest.mod_apply, hb]
    ring

theorem weightOp_linear {a b d : Weight} {c : ℝ} (hc : ∀ x, a x = c * b x + d x)
    (y : Physical U) : weightOp U a y = (c : ℂ) • weightOp U b y + weightOp U d y := by
  apply Subtype.ext
  change a.mul ℂ (y : Ambient ℂ) = (c : ℂ) • b.mul ℂ (y : Ambient ℂ) + d.mul ℂ (y : Ambient ℂ)
  apply Lp.ext
  filter_upwards [a.coeFn_mul (y : Ambient ℂ), b.coeFn_mul (y : Ambient ℂ),
    d.coeFn_mul (y : Ambient ℂ), Lp.coeFn_smul (c : ℂ) (b.mul ℂ (y : Ambient ℂ)),
    Lp.coeFn_add ((c : ℂ) • b.mul ℂ (y : Ambient ℂ)) (d.mul ℂ (y : Ambient ℂ))]
    with x e1 e2 e3 e4 e5
  rw [e5, Pi.add_apply, e4, Pi.smul_apply, e1, e2, e3, hc, smul_smul, ← Complex.ofReal_mul,
    ← add_smul, ← Complex.ofReal_add]

theorem word_mark {c : ℝ} (hm : ∀ x, m x = c * m' x + m'' x) :
    word B hU k b₁ b₂ m g h = c * word B hU k b₁ b₂ m' g h + word B hU k b₁ b₂ m'' g h :=
  pairing_mark fun y => weightOp_linear (a := m.weight) (b := m'.weight) (d := m''.weight) hm y

theorem word_first {c : ℝ} (hg : g = (c : ℂ) • g' + g'') :
    word B hU k b₁ b₂ m g h = c * word B hU k b₁ b₂ m g' h + word B hU k b₁ b₂ m g'' h :=
  pairing_first hg _

theorem word_last {c : ℝ} {h' h'' : Physical U} (hh : h = (c : ℂ) • h' + h'') :
    word B hU k b₁ b₂ m g h = c * word B hU k b₁ b₂ m g h' + word B hU k b₁ b₂ m g h'' :=
  pairing_last hh

/-- The identity for two flights, integrated by parts in the two times. -/
theorem word_identity {W : Quadratic} {a : Weight} {x₀ : Point} {r r₀ T : ℝ}
    (hW : W.Preserves U x₀ r) (ha : W.Agrees a U) (hr₀ : 0 ≤ r₀) (hT : r₀ + T < r)
    (hm : tsupport m ⊆ closedBall x₀ r₀) (h₁ : ∀ t, b₁ t ≠ 0 → |t| < T)
    (h₂ : ∀ t, b₂ t ≠ 0 → |t| < T) (g h : Physical U) :
    (Complex.I * k) * (word B hU k b₁.time b₂ m (weightOp U a g) h -
        word B hU k b₁.time b₂ (m.times W.value W.contDiff_value) g h -
        word B hU k b₁ b₂.time (m.times W.value W.contDiff_value) g h +
        word B hU k b₁ b₂.time m g (weightOp U a h) -
        W.square * (word B hU k b₁.timeSq b₂.time m g h +
          word B hU k b₁.time b₂.timeSq m g h)) =
      word B hU k b₁.time b₂.time (m.along W) g h +
        2 * W.square * word B hU k b₁.time b₂.time m g h -
        (word B hU k b₁.time b₂.der m (weightOp U a g) h -
          word B hU k b₁.time b₂.der (m.times W.value W.contDiff_value) g h -
          word B hU k b₁.der b₂.time (m.times W.value W.contDiff_value) g h +
          word B hU k b₁.der b₂.time m g (weightOp U a h)) +
        W.square * (word B hU k b₁.timeSq.der b₂.time m g h +
          word B hU k b₁.time b₂.timeSq.der m g h) := by
  have key := hW.two_flights B hU ha hr₀ hT (m := m.weight)
    (am := (m.times W.value W.contDiff_value).weight) (D := (m.along W).weight) hm
    (fun x hx => by
      change W.value x * m x = a x * m x
      rw [ha x hx]) (fun x _ => rfl) (b₁.mod k) (b₂.mod k)
    (fun t ht => h₁ t (TimeTest.mod_ne_zero ht)) (fun t ht => h₂ t (TimeTest.mod_ne_zero ht)) g h
  have l (b β : TimeTest) (c : Weight) (g h : Physical U) :
      Quadratic.flightWord B hU (b.mod k).der β c g h =
        (Complex.I * k) * Quadratic.flightWord B hU (b.mod k) β c g h +
          Quadratic.flightWord B hU (b.der.mod k) β c g h :=
    flightWord_left B hU (b.der_mod k)
  have l' (b β : TimeTest) (c : Weight) (g h : Physical U) :
      Quadratic.flightWord B hU β (b.mod k).der c g h =
        (Complex.I * k) * Quadratic.flightWord B hU β (b.mod k) c g h +
          Quadratic.flightWord B hU β (b.der.mod k) c g h :=
    flightWord_right B hU (b.der_mod k)
  simp only [TimeTest.time_mod, TimeTest.timeSq_mod, l, l'] at key
  unfold word
  linear_combination key

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
