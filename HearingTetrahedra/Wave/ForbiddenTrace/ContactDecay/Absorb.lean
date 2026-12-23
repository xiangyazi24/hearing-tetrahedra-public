import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Iteration

/-! # Absorption of small multipliers

Multipliers are controlled by one constant `R`, and their deviations from the central
values by a small constant `η`. The word multiplied by the turn differs from the central
value of the turn times the word by words with a small multiplier. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

/-- Centers, radius and constants for the multipliers of a word with two flights. -/
structure Frame (U : Opens Point) (W : Quadratic) (a : Weight) where
  /-- The first position. -/
  x₀ : Point
  /-- The middle position. -/
  x₁ : Point
  /-- The last position. -/
  x₂ : Point
  /-- The first delay. -/
  τ₁ : ℝ
  /-- The second delay. -/
  τ₂ : ℝ
  /-- The radius and scale. -/
  s : ℝ
  /-- The bound of the deviations. -/
  η : ℝ
  /-- The bound of the multipliers. -/
  R : ℝ
  s_pos : 0 < s
  η_nonneg : 0 ≤ η
  one_le_R : 1 ≤ R
  time_dev : ∀ p, ∀ τ ∈ ({τ₁, τ₂} : Set ℝ),
    RegOn (closedBall τ s) s p η (fun t : ℝ => (t : ℂ) - τ)
  timeSq_dev : ∀ p, ∀ τ ∈ ({τ₁, τ₂} : Set ℝ),
    RegOn (closedBall τ s) s p η (fun t : ℝ => (t : ℂ) ^ 2 - (τ : ℂ) ^ 2)
  time_reg : ∀ p, ∀ τ ∈ ({τ₁, τ₂} : Set ℝ), RegOn (closedBall τ s) s p R (fun t : ℝ => (t : ℂ))
  timeSq_reg : ∀ p, ∀ τ ∈ ({τ₁, τ₂} : Set ℝ),
    RegOn (closedBall τ s) s p R (fun t : ℝ => (t : ℂ) ^ 2)
  mark_dev : ∀ p, RegOn (closedBall x₁ s) s p η (fun x => W.value x - W.value x₁)
  mark_reg : ∀ p, RegOn (closedBall x₁ s) s p R W.value
  vec_dev : ∀ z ∈ ({x₀, x₂} : Set Point), ∀ x ∈ closedBall z s, x ∈ U → |a x - W.value z| ≤ η
  vec_reg : ∀ z ∈ ({x₀, x₂} : Set Point), ∀ x ∈ closedBall z s, x ∈ U → |a x| ≤ R
  time_le : ∀ τ ∈ ({τ₁, τ₂} : Set ℝ), |τ| ≤ R ∧ τ ^ 2 ≤ R

namespace Frame

variable {U : Opens Point} {W : Quadratic} {a : Weight} (F : Frame U W a)
  (B : DirichletEigenbasis U) (hU : Bornology.IsBounded (U : Set Point))

/-- The turn at the centers. -/
def turn : ℝ :=
  F.τ₁ * (W.value F.x₂ - W.value F.x₁) - F.τ₂ * (W.value F.x₁ - W.value F.x₀) -
    W.square * (F.τ₁ * F.τ₂ * (F.τ₁ + F.τ₂))

/-- Localized data for a word with two flights. -/
structure Data (p : ℕ) (A₁ A₂ A₃ A₄ A₅ : ℝ) (b₁ b₂ : TimeTest) (m : SpaceTest)
    (g h : Physical U) : Prop where
  first : TimeClass F.τ₁ F.s p A₁ b₁
  second : TimeClass F.τ₂ F.s p A₂ b₂
  mark : MarkClass F.x₁ F.s p A₃ m
  left : VecClass F.x₂ F.s A₄ g
  right : VecClass F.x₀ F.s A₅ h

/-- A uniform bound for words with localized data. -/
def WordBound (k : ℝ) (p : ℕ) (M : ℝ) : Prop :=
  ∀ (A₁ A₂ A₃ A₄ A₅ : ℝ) (b₁ b₂ : TimeTest) (m : SpaceTest) (g h : Physical U),
    F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h →
    ‖word B hU k b₁ b₂ m g h‖ ≤ M * (A₁ * A₂ * A₃ * A₄ * A₅)

variable {F} {p : ℕ} {A₁ A₂ A₃ A₄ A₅ : ℝ} {b₁ b₂ : TimeTest} {m : SpaceTest} {g h : Physical U}

theorem Data.prod_nonneg (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) :
    0 ≤ A₁ * A₂ * A₃ * A₄ * A₅ :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg d.first.reg.nonneg d.second.reg.nonneg)
    d.mark.reg.nonneg) d.left.nonneg) d.right.nonneg

theorem Data.mono_order (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) {q : ℕ} (hq : q ≤ p) :
    F.Data q A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h :=
  ⟨d.first.mono_order hq, d.second.mono_order hq, d.mark.mono_order hq, d.left, d.right⟩

theorem mem_first (F : Frame U W a) : F.τ₁ ∈ ({F.τ₁, F.τ₂} : Set ℝ) := Or.inl rfl

theorem mem_second (F : Frame U W a) : F.τ₂ ∈ ({F.τ₁, F.τ₂} : Set ℝ) := Or.inr rfl

theorem contDiff_timeDev (c : ℂ) : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) - c :=
  Complex.ofRealCLM.contDiff.sub contDiff_const

theorem contDiff_timeSqDev (c : ℂ) : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) ^ 2 - c :=
  (Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const

theorem contDiff_markDev (W : Quadratic) (c : ℝ) :
    ContDiff ℝ ∞ fun x : Point => W.value x - c := W.contDiff_value.sub contDiff_const

theorem R_nonneg (F : Frame U W a) : 0 ≤ F.R := zero_le_one.trans F.one_le_R

/-- The data with a time factor at the first flight. -/
theorem Data.time_first (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) :
    F.Data p (F.R * A₁) A₂ A₃ A₄ A₅ b₁.time b₂ m g h :=
  ⟨d.first.times F.s_pos _ (F.time_reg p _ F.mem_first), d.second, d.mark, d.left, d.right⟩

/-- The data with a time factor at the second flight. -/
theorem Data.time_second (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) :
    F.Data p A₁ (F.R * A₂) A₃ A₄ A₅ b₁ b₂.time m g h :=
  ⟨d.first, d.second.times F.s_pos _ (F.time_reg p _ F.mem_second), d.mark, d.left, d.right⟩

/-- The data with the weight at the mark. -/
theorem Data.weight_mark (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) :
    F.Data p A₁ A₂ (F.R * A₃) A₄ A₅ b₁ b₂ (m.times W.value W.contDiff_value) g h :=
  ⟨d.first, d.second, d.mark.times F.s_pos _ (F.mark_reg p), d.left, d.right⟩

/-- The data with the weight at the last vector. -/
theorem Data.weight_left (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) :
    F.Data p A₁ A₂ A₃ (F.R * A₄) A₅ b₁ b₂ m (weightOp U a g) h :=
  ⟨d.first, d.second, d.mark, d.left.mul_full a F.R_nonneg (F.vec_reg _ (Or.inr rfl)), d.right⟩

/-- The data with the weight at the first vector. -/
theorem Data.weight_right (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) :
    F.Data p A₁ A₂ A₃ A₄ (F.R * A₅) b₁ b₂ m g (weightOp U a h) :=
  ⟨d.first, d.second, d.mark, d.left, d.right.mul_full a F.R_nonneg (F.vec_reg _ (Or.inl rfl))⟩

variable {k M : ℝ}

theorem norm_sub_le_of_split {X c Y Z : ℂ} {e e' : ℝ} (hX : X = c * Y + Z) (hZ : ‖Z‖ ≤ e)
    (he : e = e') : ‖X - c * Y‖ ≤ e' := by
  rw [hX, add_sub_cancel_left, ← he]
  exact hZ

/-- Replacing the first time by its center. -/
theorem Data.first_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁.time b₂ m g h - (F.τ₁ : ℂ) * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split (word_left B hU (ρ := b₁.times _ (contDiff_timeDev F.τ₁)) fun t => by
      change (t : ℂ) * b₁ t = F.τ₁ * b₁ t + ((t : ℂ) - F.τ₁) * b₁ t
      ring)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first.times F.s_pos _ (F.time_dev p _ F.mem_first), d.second,
      d.mark, d.left, d.right⟩) (by ring)

/-- Replacing the second time by its center. -/
theorem Data.second_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁ b₂.time m g h - (F.τ₂ : ℂ) * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split (word_right B hU (ρ := b₂.times _ (contDiff_timeDev F.τ₂)) fun t => by
      change (t : ℂ) * b₂ t = F.τ₂ * b₂ t + ((t : ℂ) - F.τ₂) * b₂ t
      ring)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first, d.second.times F.s_pos _ (F.time_dev p _ F.mem_second),
      d.mark, d.left, d.right⟩) (by ring)

/-- Replacing the square of the first time by its center. -/
theorem Data.firstSq_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁.timeSq b₂ m g h - (F.τ₁ : ℂ) ^ 2 * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split
    (word_left B hU (ρ := b₁.times _ (contDiff_timeSqDev ((F.τ₁ : ℂ) ^ 2))) fun t => by
      change (t : ℂ) ^ 2 * b₁ t = (F.τ₁ : ℂ) ^ 2 * b₁ t + ((t : ℂ) ^ 2 - (F.τ₁ : ℂ) ^ 2) * b₁ t
      ring)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first.times F.s_pos _ (F.timeSq_dev p _ F.mem_first), d.second,
      d.mark, d.left, d.right⟩) (by ring)

/-- Replacing the square of the second time by its center. -/
theorem Data.secondSq_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h)
    (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁ b₂.timeSq m g h - (F.τ₂ : ℂ) ^ 2 * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split
    (word_right B hU (ρ := b₂.times _ (contDiff_timeSqDev ((F.τ₂ : ℂ) ^ 2))) fun t => by
      change (t : ℂ) ^ 2 * b₂ t = (F.τ₂ : ℂ) ^ 2 * b₂ t + ((t : ℂ) ^ 2 - (F.τ₂ : ℂ) ^ 2) * b₂ t
      ring)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first, d.second.times F.s_pos _ (F.timeSq_dev p _ F.mem_second),
      d.mark, d.left, d.right⟩) (by ring)

/-- Replacing the weight at the mark by its center. -/
theorem Data.mark_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁ b₂ (m.times W.value W.contDiff_value) g h -
        (W.value F.x₁ : ℂ) * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split
    (word_mark B hU (m'' := m.times _ (contDiff_markDev W (W.value F.x₁))) fun x => by
      change W.value x * m x = W.value F.x₁ * m x + (W.value x - W.value F.x₁) * m x
      ring)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first, d.second, d.mark.times F.s_pos _ (F.mark_dev p),
      d.left, d.right⟩) (by ring)

/-- Replacing the weight at the last vector by its center. -/
theorem Data.left_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁ b₂ m (weightOp U a g) h -
        (W.value F.x₂ : ℂ) * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split
    (word_first B hU (g' := g) (g'' := weightOp U a g - (W.value F.x₂ : ℂ) • g)
      (add_sub_cancel _ _).symm)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first, d.second, d.mark,
      d.left.mul a _ F.η_nonneg (F.vec_dev _ (Or.inr rfl)), d.right⟩) (by ring)

/-- Replacing the weight at the first vector by its center. -/
theorem Data.right_dev (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h) (hM : F.WordBound B hU k p M) :
    ‖word B hU k b₁ b₂ m g (weightOp U a h) -
        (W.value F.x₀ : ℂ) * word B hU k b₁ b₂ m g h‖ ≤
      F.η * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) :=
  norm_sub_le_of_split
    (word_last B hU (h' := h) (h'' := weightOp U a h - (W.value F.x₀ : ℂ) • h)
      (add_sub_cancel _ _).symm)
    (hM _ _ _ _ _ _ _ _ _ _ ⟨d.first, d.second, d.mark, d.left,
      d.right.mul a _ F.η_nonneg (F.vec_dev _ (Or.inl rfl))⟩) (by ring)

/-- Two multipliers in a row. -/
theorem norm_sub_two_le {X Y Z c c' : ℂ} {η R P Q : ℝ} (h₁ : ‖X - c * Y‖ ≤ η * Q)
    (h₂ : ‖Y - c' * Z‖ ≤ η * P) (hc : ‖c‖ ≤ R) (hQ : Q = R * P) :
    ‖X - c * c' * Z‖ ≤ 2 * (η * R * P) := by
  have h3 : X - c * c' * Z = (X - c * Y) + c * (Y - c' * Z) := by ring
  have h4 : ‖c * (Y - c' * Z)‖ ≤ R * (η * P) := by
    rw [norm_mul]
    exact mul_le_mul hc h₂ (norm_nonneg _) ((norm_nonneg _).trans hc)
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h4).trans (le_of_eq ?_))
  rw [hQ]
  ring

/-- The six words of the bracket against the value of the turn. -/
theorem norm_bracket_le {X₁ X₂ X₃ X₄ X₅ X₆ w : ℂ} {τ₁ τ₂ W₀ W₁ W₂ c Y : ℝ}
    (h₁ : ‖X₁ - τ₁ * W₂ * w‖ ≤ 2 * Y) (h₂ : ‖X₂ - τ₁ * W₁ * w‖ ≤ 2 * Y)
    (h₃ : ‖X₃ - τ₂ * W₁ * w‖ ≤ 2 * Y) (h₄ : ‖X₄ - τ₂ * W₀ * w‖ ≤ 2 * Y)
    (h₅ : ‖X₅ - (τ₁ : ℂ) ^ 2 * τ₂ * w‖ ≤ 2 * Y) (h₆ : ‖X₆ - (τ₂ : ℂ) ^ 2 * τ₁ * w‖ ≤ 2 * Y) :
    ‖(X₁ - X₂ - X₃ + X₄ - c * (X₅ + X₆)) -
        ((τ₁ * (W₂ - W₁) - τ₂ * (W₁ - W₀) - c * (τ₁ * τ₂ * (τ₁ + τ₂)) : ℝ) : ℂ) * w‖ ≤
      (8 + 4 * |c|) * Y := by
  have e : (X₁ - X₂ - X₃ + X₄ - c * (X₅ + X₆)) -
      ((τ₁ * (W₂ - W₁) - τ₂ * (W₁ - W₀) - c * (τ₁ * τ₂ * (τ₁ + τ₂)) : ℝ) : ℂ) * w =
      (X₁ - τ₁ * W₂ * w) - (X₂ - τ₁ * W₁ * w) - (X₃ - τ₂ * W₁ * w) + (X₄ - τ₂ * W₀ * w) -
        c * ((X₅ - (τ₁ : ℂ) ^ 2 * τ₂ * w) + (X₆ - (τ₂ : ℂ) ^ 2 * τ₁ * w)) := by
    push_cast
    ring
  rw [e]
  generalize X₁ - τ₁ * W₂ * w = e₁ at *
  generalize X₂ - τ₁ * W₁ * w = e₂ at *
  generalize X₃ - τ₂ * W₁ * w = e₃ at *
  generalize X₄ - τ₂ * W₀ * w = e₄ at *
  generalize X₅ - (τ₁ : ℂ) ^ 2 * τ₂ * w = e₅ at *
  generalize X₆ - (τ₂ : ℂ) ^ 2 * τ₁ * w = e₆ at *
  have n7 : ‖(c : ℂ) * (e₅ + e₆)‖ ≤ |c| * (4 * Y) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have n8 := norm_sub_le (e₁ - e₂ - e₃ + e₄) (c * (e₅ + e₆))
  have n9 := norm_add_le (e₁ - e₂ - e₃) e₄
  have n10 := norm_sub_le (e₁ - e₂) e₃
  have n11 := norm_sub_le e₁ e₂
  linarith

/-- The bracket of the two flight identity is close to a multiple of the word. -/
theorem Data.norm_bracket_sub_le (d : F.Data p A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h)
    (hM : F.WordBound B hU k p M) :
    ‖(word B hU k b₁.time b₂ m (weightOp U a g) h -
        word B hU k b₁.time b₂ (m.times W.value W.contDiff_value) g h -
        word B hU k b₁ b₂.time (m.times W.value W.contDiff_value) g h +
        word B hU k b₁ b₂.time m g (weightOp U a h) -
        W.square * (word B hU k b₁.timeSq b₂.time m g h +
          word B hU k b₁.time b₂.timeSq m g h)) - (F.turn : ℂ) * word B hU k b₁ b₂ m g h‖ ≤
      (8 + 4 * |W.square|) * (F.η * F.R * (M * (A₁ * A₂ * A₃ * A₄ * A₅))) := by
  have c1 : ‖(F.τ₁ : ℂ)‖ ≤ F.R := by
    rw [Complex.norm_real]
    exact (F.time_le _ F.mem_first).1
  have c2 : ‖(F.τ₂ : ℂ)‖ ≤ F.R := by
    rw [Complex.norm_real]
    exact (F.time_le _ F.mem_second).1
  have c3 : ‖(F.τ₁ : ℂ) ^ 2‖ ≤ F.R := by
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (F.time_le _ F.mem_first).2
  have c4 : ‖(F.τ₂ : ℂ) ^ 2‖ ≤ F.R := by
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (F.time_le _ F.mem_second).2
  exact norm_bracket_le
    (norm_sub_two_le (d.weight_left.first_dev B hU hM) (d.left_dev B hU hM) c1 (by ring))
    (norm_sub_two_le (d.weight_mark.first_dev B hU hM) (d.mark_dev B hU hM) c1 (by ring))
    (norm_sub_two_le (d.weight_mark.second_dev B hU hM) (d.mark_dev B hU hM) c2 (by ring))
    (norm_sub_two_le (d.weight_right.second_dev B hU hM) (d.right_dev B hU hM) c2 (by ring))
    (norm_sub_two_le (d.time_second.firstSq_dev B hU hM) (d.second_dev B hU hM) c3 (by ring))
    (norm_sub_two_le (d.time_first.secondSq_dev B hU hM) (d.first_dev B hU hM) c4 (by ring))

end Frame

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
