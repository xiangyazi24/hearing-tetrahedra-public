import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Absorb

/-! # Decay of every order

One step of the two flight identity gains one inverse power of the time frequency at the
cost of one derivative of the localized data. The size of the balls does not change. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

namespace Frame

variable {U : Opens Point} {W : Quadratic} {a : Weight} {F : Frame U W a}
  (B : DirichletEigenbasis U) (hU : Bornology.IsBounded (U : Set Point))
  {A₁ A₂ A₃ A₄ A₅ : ℝ} {b₁ b₂ : TimeTest} {m : SpaceTest} {g h : Physical U}

/-- The first moment of a localized time function. -/
theorem moment_le {τ s R A : ℝ} {b : TimeTest} (hs : 0 < s) (hR : ∀ t ∈ closedBall τ s, |t| ≤ R)
    (hb : TimeClass τ s 0 A b) : b.moment ≤ A * (R * (2 * s)) := by
  have hA : 0 ≤ A := hb.reg.nonneg
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR τ (mem_closedBall_self hs.le))
  have h0 (t : ℝ) (ht : t ∉ closedBall τ s) : ‖b t‖ * |t| = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h1 => ht (hb.supp h1), norm_zero, zero_mul]
  unfold TimeTest.moment
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h1 : ∫ t in closedBall τ s, ‖b t‖ * |t| ≤ ∫ _ in closedBall τ s, A * R := by
    refine setIntegral_mono_on b.integrable_moment.integrableOn
      (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
      fun t ht => mul_le_mul (hb.norm_le t) (hR t ht) (abs_nonneg _) hA
  refine h1.trans (le_of_eq ?_)
  rw [setIntegral_const, Measure.real, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

/-- The norm of a multiplier. -/
theorem norm_weightOp_le {a : Weight} {C : ℝ} (ha : ∀ x, ‖a x‖ ≤ C) (y : Physical U) :
    ‖weightOp U a y‖ ≤ C * ‖y‖ := by
  change ‖a.mul ℂ (y : Ambient ℂ)‖ ≤ C * ‖(y : Ambient ℂ)‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [a.coeFn_mul (y : Ambient ℂ)] with x e1
  rw [e1, norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)

/-- The crude bound of a pairing with two operators and a multiplier. -/
theorem norm_pairing_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S₁ S₂ O : H →L[ℂ] H} {g h : H} {X₁ X₂ X₃ X₄ X₅ : ℝ} (h₁ : ‖S₁‖ ≤ X₁) (h₂ : ‖S₂‖ ≤ X₂)
    (h₃ : ∀ y, ‖O y‖ ≤ X₃ * ‖y‖) (h₄ : ‖g‖ ≤ X₄) (h₅ : ‖h‖ ≤ X₅) (n₁ : 0 ≤ X₁) (n₂ : 0 ≤ X₂)
    (n₃ : 0 ≤ X₃) : ‖⟪g, S₂ (O (S₁ h))⟫_ℂ‖ ≤ X₄ * (X₂ * (X₃ * (X₁ * X₅))) := by
  have s1 := (S₁.le_opNorm h).trans (mul_le_mul h₁ h₅ (norm_nonneg _) n₁)
  have s2 := (h₃ (S₁ h)).trans (mul_le_mul_of_nonneg_left s1 n₃)
  have s3 := (S₂.le_opNorm (O (S₁ h))).trans (mul_le_mul h₂ s2 (norm_nonneg _) n₂)
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul h₄ s3 (norm_nonneg _) ((norm_nonneg _).trans h₄))

/-- A bound without decay. -/
theorem exists_wordBound (F : Frame U W a) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, F.WordBound B hU k p M := by
  have hR0 : 0 ≤ F.R := zero_le_one.trans F.one_le_R
  have hτ : ∀ τ ∈ ({F.τ₁, F.τ₂} : Set ℝ), ∀ t ∈ closedBall τ F.s, |t| ≤ F.R := by
    intro τ hτ t ht
    have h1 := (F.time_reg 0 τ hτ).norm_le ht
    rwa [Complex.norm_real] at h1
  have hs := F.s_pos
  let L := F.R * (2 * F.s)
  have hL : 0 ≤ L := by positivity
  refine ⟨L * L, mul_nonneg hL hL, fun k A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h d => ?_⟩
  have n1 : (b₁.mod k).moment ≤ A₁ * L := by
    rw [TimeTest.moment_mod]
    exact moment_le hs (hτ _ (Or.inl rfl)) (d.first.mono_order (Nat.zero_le _))
  have n2 : (b₂.mod k).moment ≤ A₂ * L := by
    rw [TimeTest.moment_mod]
    exact moment_le hs (hτ _ (Or.inr rfl)) (d.second.mono_order (Nat.zero_le _))
  have p1 : 0 ≤ A₁ := d.first.reg.nonneg
  have p2 : 0 ≤ A₂ := d.second.reg.nonneg
  have p3 : 0 ≤ A₃ := d.mark.reg.nonneg
  exact (norm_pairing_le (((dirichletForm B hU).norm_sinWave_le _).trans n1)
    (((dirichletForm B hU).norm_sinWave_le _).trans n2)
    (norm_weightOp_le (a := m.weight) d.mark.norm_le) d.left.bound d.right.bound
    (mul_nonneg p1 hL) (mul_nonneg p2 hL) p3).trans (le_of_eq (by ring))

/-- The eight words on the right side of the identity. -/
theorem norm_remainder_le {e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ : ℂ} {c Y : ℝ} (n1 : ‖e₁‖ ≤ Y) (n2 : ‖e₂‖ ≤ Y)
    (n3 : ‖e₃‖ ≤ Y) (n4 : ‖e₄‖ ≤ Y) (n5 : ‖e₅‖ ≤ Y) (n6 : ‖e₆‖ ≤ Y) (n7 : ‖e₇‖ ≤ Y)
    (n8 : ‖e₈‖ ≤ Y) :
    ‖e₁ + 2 * c * e₂ - (e₃ - e₄ - e₅ + e₆) + c * (e₇ + e₈)‖ ≤ (5 + 4 * |c|) * Y := by
  have n9 : ‖(2 * c : ℂ) * e₂‖ ≤ 2 * |c| * Y := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left n2 (by positivity)
  have n10 : ‖(c : ℂ) * (e₇ + e₈)‖ ≤ |c| * (2 * Y) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have n11 := norm_add_le (e₁ + 2 * c * e₂ - (e₃ - e₄ - e₅ + e₆)) (c * (e₇ + e₈))
  have n12 := norm_sub_le (e₁ + 2 * c * e₂) (e₃ - e₄ - e₅ + e₆)
  have n13 := norm_add_le e₁ (2 * c * e₂)
  have n14 := norm_add_le (e₃ - e₄ - e₅) e₆
  have n15 := norm_sub_le (e₃ - e₄) e₅
  have n16 := norm_sub_le e₃ e₄
  linarith

/-- The terms of the identity without the time frequency. -/
theorem exists_remainder_bound (F : Frame U W a) (p : ℕ) : ∃ E : ℝ, 0 ≤ E ∧
    ∀ (k M : ℝ), 0 ≤ M → F.WordBound B hU k p M →
    ∀ (A₁ A₂ A₃ A₄ A₅ : ℝ) (b₁ b₂ : TimeTest) (m : SpaceTest) (g h : Physical U),
      F.Data (p + 1) A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h →
      ‖word B hU k b₁.time b₂.time (m.along W) g h +
          2 * W.square * word B hU k b₁.time b₂.time m g h -
          (word B hU k b₁.time b₂.der m (weightOp U a g) h -
            word B hU k b₁.time b₂.der (m.times W.value W.contDiff_value) g h -
            word B hU k b₁.der b₂.time (m.times W.value W.contDiff_value) g h +
            word B hU k b₁.der b₂.time m g (weightOp U a h)) +
          W.square * (word B hU k b₁.timeSq.der b₂.time m g h +
            word B hU k b₁.time b₂.timeSq.der m g h)‖ ≤
        E * (M * (A₁ * A₂ * A₃ * A₄ * A₅)) := by
  obtain ⟨Cw, hCw, along⟩ := MarkClass.along (x₀ := F.x₁) F.s_pos W p
  have hR1 := F.one_le_R
  have hR0 : 0 ≤ F.R := zero_le_one.trans hR1
  have hs := F.s_pos
  let d : ℝ := ((p : ℝ) + 1) / F.s
  have hd : 0 ≤ d := by positivity
  let L : ℝ := F.R + d * F.R + d + Cw
  have hdR : 0 ≤ d * F.R := mul_nonneg hd hR0
  have l1 : 1 ≤ L := by simp only [L]; linarith
  have l2 : F.R ≤ L := by simp only [L]; linarith
  have l3 : d ≤ L := by simp only [L]; linarith
  have l4 : d * F.R ≤ L := by simp only [L]; linarith
  have l5 : Cw ≤ L := by simp only [L]; linarith
  have hL : 0 ≤ L := zero_le_one.trans l1
  refine ⟨(5 + 4 * |W.square|) * L ^ 3, by positivity,
    fun k M hM hw A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h D => ?_⟩
  have p1 : 0 ≤ A₁ := D.first.reg.nonneg
  have p2 : 0 ≤ A₂ := D.second.reg.nonneg
  have p3 : 0 ≤ A₃ := D.mark.reg.nonneg
  have p4 : 0 ≤ A₄ := D.left.nonneg
  have p5 : 0 ≤ A₅ := D.right.nonneg
  have D0 := D.mono_order (Nat.le_succ p)
  have r1 (q : ℕ) (hb : TimeClass F.τ₁ F.s q A₁ b₁) : TimeClass F.τ₁ F.s q (F.R * A₁) b₁.time :=
    hb.times hs _ (F.time_reg q _ (Or.inl rfl))
  have r2 (q : ℕ) (hb : TimeClass F.τ₂ F.s q A₂ b₂) : TimeClass F.τ₂ F.s q (F.R * A₂) b₂.time :=
    hb.times hs _ (F.time_reg q _ (Or.inr rfl))
  have t1 : TimeClass F.τ₁ F.s p (L * A₁) b₁.time :=
    (r1 p D0.first).mono (mul_le_mul_of_nonneg_right l2 p1)
  have t2 : TimeClass F.τ₂ F.s p (L * A₂) b₂.time :=
    (r2 p D0.second).mono (mul_le_mul_of_nonneg_right l2 p2)
  have e1 : TimeClass F.τ₁ F.s p (L * A₁) b₁.der :=
    (D.first.der hs).mono (mul_le_mul_of_nonneg_right l3 p1)
  have e2 : TimeClass F.τ₂ F.s p (L * A₂) b₂.der :=
    (D.second.der hs).mono (mul_le_mul_of_nonneg_right l3 p2)
  have q1 : TimeClass F.τ₁ F.s p (L * A₁) b₁.timeSq.der := by
    have h1 : TimeClass F.τ₁ F.s (p + 1) (F.R * A₁) b₁.timeSq :=
      D.first.times hs _ (F.timeSq_reg (p + 1) _ (Or.inl rfl))
    refine (h1.der hs).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right l4 p1
  have q2 : TimeClass F.τ₂ F.s p (L * A₂) b₂.timeSq.der := by
    have h1 : TimeClass F.τ₂ F.s (p + 1) (F.R * A₂) b₂.timeSq :=
      D.second.times hs _ (F.timeSq_reg (p + 1) _ (Or.inr rfl))
    refine (h1.der hs).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right l4 p2
  have m0 : MarkClass F.x₁ F.s p (L * A₃) m :=
    ⟨D0.mark.reg.mono (le_mul_of_one_le_left p3 l1), D0.mark.supp⟩
  have m1 : MarkClass F.x₁ F.s p (L * A₃) (m.times W.value W.contDiff_value) := by
    have h1 := D0.mark.times hs W.contDiff_value (F.mark_reg p)
    exact ⟨h1.reg.mono (mul_le_mul_of_nonneg_right l2 p3), h1.supp⟩
  have m2 : MarkClass F.x₁ F.s p (L * A₃) (m.along W) := by
    have h1 := along A₃ m D.mark
    exact ⟨h1.reg.mono (mul_le_mul_of_nonneg_right l5 p3), h1.supp⟩
  have g1 : VecClass F.x₂ F.s (L * A₄) (weightOp U a g) := by
    have h1 := D.left.mul_full a hR0 (F.vec_reg _ (Or.inr rfl))
    exact ⟨h1.bound.trans (mul_le_mul_of_nonneg_right l2 p4), h1.off⟩
  have h1 : VecClass F.x₀ F.s (L * A₅) (weightOp U a h) := by
    have h1 := D.right.mul_full a hR0 (F.vec_reg _ (Or.inl rfl))
    exact ⟨h1.bound.trans (mul_le_mul_of_nonneg_right l2 p5), h1.off⟩
  set P := M * (A₁ * A₂ * A₃ * A₄ * A₅) with hP
  have bd {z : ℂ} {X : ℝ} (hz : ‖z‖ ≤ M * X) (hX : X = L ^ 3 * (A₁ * A₂ * A₃ * A₄ * A₅)) :
      ‖z‖ ≤ L ^ 3 * P := by
    refine hz.trans (le_of_eq ?_)
    rw [hX, hP]
    ring
  have hLL : L * L ≤ L ^ 3 := by
    have := mul_le_mul_of_nonneg_left l1 (mul_nonneg hL hL)
    calc L * L = L * L * 1 := (mul_one _).symm
      _ ≤ L * L * L := this
      _ = L ^ 3 := by ring
  have w1 := bd (hw _ _ _ _ _ _ _ _ _ _ ⟨t1, t2, m2, D.left, D.right⟩) (by ring)
  have w2 := bd (hw _ _ _ _ _ _ _ _ _ _ ⟨t1, t2, m0, D.left, D.right⟩) (by ring)
  have w3 : ‖word B hU k b₁.time b₂.der m (weightOp U a g) h‖ ≤ L ^ 3 * P :=
    bd (hw _ _ _ _ _ _ _ _ _ _ ⟨t1, e2, D0.mark, g1, D.right⟩) (by ring)
  have w4 := bd (hw _ _ _ _ _ _ _ _ _ _ ⟨t1, e2, m1, D.left, D.right⟩) (by ring)
  have w5 := bd (hw _ _ _ _ _ _ _ _ _ _ ⟨e1, t2, m1, D.left, D.right⟩) (by ring)
  have w6 : ‖word B hU k b₁.der b₂.time m g (weightOp U a h)‖ ≤ L ^ 3 * P :=
    bd (hw _ _ _ _ _ _ _ _ _ _ ⟨e1, t2, D0.mark, D.left, h1⟩) (by ring)
  have w7 := bd (hw _ _ _ _ _ _ _ _ _ _ ⟨q1, t2, m0, D.left, D.right⟩) (by ring)
  have w8 := bd (hw _ _ _ _ _ _ _ _ _ _ ⟨t1, q2, m0, D.left, D.right⟩) (by ring)
  exact (norm_remainder_le w1 w2 w3 w4 w5 w6 w7 w8).trans (le_of_eq (by ring))

variable {x₀ : Point} {r T : ℝ}

/-- One inverse power of the frequency at the cost of one derivative. -/
theorem exists_gain (hW : W.Preserves U F.x₁ r) (ha : W.Agrees a U)
    (hT : F.s + T < r) (hτ : ∀ τ ∈ ({F.τ₁, F.τ₂} : Set ℝ), |τ| + F.s < T)
    (hturn : F.turn ≠ 0) (hη : (8 + 4 * |W.square|) * (F.η * F.R) ≤ |F.turn| / 2) (p : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ k M : ℝ, 0 < k → 0 ≤ M → F.WordBound B hU k p M →
      F.WordBound B hU k (p + 1) (E * M / k) := by
  obtain ⟨E, hE, rem⟩ := F.exists_remainder_bound B hU p
  obtain ⟨M₀, hM₀, crude⟩ := F.exists_wordBound B hU (p + 1)
  have ht : 0 < |F.turn| := abs_pos.mpr hturn
  refine ⟨2 * E / |F.turn|, by positivity, fun k M hk hM hw => ?_⟩
  set Q := E * M / (k * |F.turn|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- one absorption halves the constant
  have step (X : ℝ) (hX0 : 0 ≤ X) (hX : F.WordBound B hU k (p + 1) X) :
      F.WordBound B hU k (p + 1) (X / 2 + Q) := by
    intro A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h D
    have hZ := D.prod_nonneg
    set Z₀ := A₁ * A₂ * A₃ * A₄ * A₅
    have h1 := D.norm_bracket_sub_le B hU hX
    have h2 := rem k M hM hw _ _ _ _ _ _ _ _ _ _ D
    have ht' (τ : ℝ) (hτ' : τ ∈ ({F.τ₁, F.τ₂} : Set ℝ)) (b : TimeTest)
        (hb : tsupport b ⊆ closedBall τ F.s) (t : ℝ) (ht : b t ≠ 0) : |t| < T := by
      have h3 : t ∈ closedBall τ F.s := hb (subset_tsupport _ ht)
      rw [mem_closedBall, Real.dist_eq] at h3
      have h4 := abs_add_le (t - τ) τ
      rw [sub_add_cancel] at h4
      linarith [hτ τ hτ']
    have h3 := word_identity B hU (k := k) hW ha F.s_pos.le hT D.mark.supp
      (ht' _ (Or.inl rfl) b₁ D.first.supp) (ht' _ (Or.inr rfl) b₂ D.second.supp) g h
    rw [← h3, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hk.le] at h2
    set Z := word B hU k b₁.time b₂ m (weightOp U a g) h -
        word B hU k b₁.time b₂ (m.times W.value W.contDiff_value) g h -
        word B hU k b₁ b₂.time (m.times W.value W.contDiff_value) g h +
        word B hU k b₁ b₂.time m g (weightOp U a h) -
        W.square * (word B hU k b₁.timeSq b₂.time m g h +
          word B hU k b₁.time b₂.timeSq m g h)
    set w := word B hU k b₁ b₂ m g h
    have h4 : ‖Z‖ ≤ E * (M * Z₀) / k := by
      rw [le_div_iff₀ hk]
      linarith
    have h5 : |F.turn| * ‖w‖ ≤ ‖Z‖ + ‖Z - (F.turn : ℂ) * w‖ := by
      have h6 : ‖(F.turn : ℂ) * w‖ = |F.turn| * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [← h6]
      calc ‖(F.turn : ℂ) * w‖ = ‖Z - (Z - (F.turn : ℂ) * w)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h6 : (8 + 4 * |W.square|) * (F.η * F.R * (X * Z₀)) ≤ |F.turn| / 2 * (X * Z₀) := by
      have h7 := mul_le_mul_of_nonneg_right hη (mul_nonneg hX0 hZ)
      linarith
    have h7 : |F.turn| * ‖w‖ ≤ |F.turn| * ((X / 2 + Q) * Z₀) := by
      have h8 : |F.turn| * ((X / 2 + Q) * Z₀) = |F.turn| / 2 * (X * Z₀) + E * (M * Z₀) / k := by
        rw [hQ]
        field_simp
      rw [h8]
      linarith
    exact le_of_mul_le_mul_left h7 ht
  have iter (j : ℕ) : F.WordBound B hU k (p + 1) (M₀ / 2 ^ j + 2 * Q) := by
    induction j with
    | zero =>
      intro A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h D
      refine (crude k _ _ _ _ _ _ _ _ _ _ D).trans
        (mul_le_mul_of_nonneg_right ?_ D.prod_nonneg)
      rw [pow_zero, div_one]
      linarith
    | succ j ih =>
      have h1 := step _ (by positivity) ih
      have h2 : (M₀ / 2 ^ j + 2 * Q) / 2 + Q = M₀ / 2 ^ (j + 1) + 2 * Q := by
        rw [pow_succ]
        field_simp
        ring
      rwa [h2] at h1
  intro A₁ A₂ A₃ A₄ A₅ b₁ b₂ m g h D
  have lim : Tendsto (fun j : ℕ => (M₀ / 2 ^ j + 2 * Q) * (A₁ * A₂ * A₃ * A₄ * A₅)) atTop
      (𝓝 ((M₀ * 0 + 2 * Q) * (A₁ * A₂ * A₃ * A₄ * A₅))) := by
    refine (Tendsto.add_const _ ?_).mul_const _
    have h1 : Tendsto (fun j : ℕ => M₀ * (1 / 2 : ℝ) ^ j) atTop (𝓝 (M₀ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    refine h1.congr fun j => ?_
    rw [div_pow, one_pow, mul_one_div]
  have h1 := ge_of_tendsto' lim fun j => iter j _ _ _ _ _ _ _ _ _ _ D
  refine h1.trans (le_of_eq ?_)
  rw [hQ]
  field_simp
  ring

/-- Words with localized data around a nonzero turn decay to every order. -/
theorem exists_decay (hW : W.Preserves U F.x₁ r) (ha : W.Agrees a U)
    (hT : F.s + T < r) (hτ : ∀ τ ∈ ({F.τ₁, F.τ₂} : Set ℝ), |τ| + F.s < T)
    (hturn : F.turn ≠ 0) (hη : (8 + 4 * |W.square|) * (F.η * F.R) ≤ |F.turn| / 2) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℝ, 0 < k → F.WordBound B hU k N (K / k ^ N) := by
  induction N with
  | zero =>
    obtain ⟨M, hM, h1⟩ := F.exists_wordBound B hU 0
    refine ⟨M, hM, fun k _ => ?_⟩
    rw [pow_zero, div_one]
    exact h1 k
  | succ N ih =>
    obtain ⟨K, hK, h1⟩ := ih
    obtain ⟨E, hE, h2⟩ := exists_gain B hU hW ha hT hτ hturn hη N
    refine ⟨E * K, mul_nonneg hE hK, fun k hk => ?_⟩
    have h3 := h2 k (K / k ^ N) hk (by positivity) (h1 k hk)
    have h4 : E * (K / k ^ N) / k = E * K / k ^ (N + 1) := by
      rw [pow_succ]
      field_simp
    rwa [h4] at h3

end Frame

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
