import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Scaled derivative bounds on a set

The derivatives of a function up to a fixed order are bounded on a set, with the weight
`j! / ε ^ j` at order `j`. The sum of the constants is submultiplicative. An affine
function that vanishes at the center of a small ball has a small constant, uniformly in
the order. -/

noncomputable section

open Set Metric
open scoped ContDiff Nat

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The derivatives of `f` up to order `p` are bounded on `S` with total constant `A`,
where order `j` is measured in units of `j! / ε ^ j`. -/
structure RegOn (S : Set E) (ε : ℝ) (p : ℕ) (A : ℝ) (f : E → 𝔸) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ f
  /-- The derivative bounds. -/
  bound : ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧
    (∀ j ≤ p, ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ a j * (j ! / ε ^ j)) ∧
    ∑ j ∈ Finset.range (p + 1), a j ≤ A

namespace RegOn

variable {S : Set E} {ε A A' : ℝ} {p : ℕ} {f g : E → 𝔸}

theorem nonneg (h : RegOn S ε p A f) : 0 ≤ A := by
  obtain ⟨a, h0, _, h2⟩ := h.bound
  exact (Finset.sum_nonneg fun j _ => h0 j).trans h2

theorem mono (h : RegOn S ε p A f) (hA : A ≤ A') : RegOn S ε p A' f := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  exact ⟨h.smooth, a, h0, h1, h2.trans hA⟩

theorem mono_order (h : RegOn S ε p A f) {q : ℕ} (hq : q ≤ p) : RegOn S ε q A f := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  refine ⟨h.smooth, a, h0, fun j hj => h1 j (hj.trans hq), le_trans ?_ h2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hq)) fun j _ _ => h0 j

/-- The values are bounded by the constant. -/
theorem norm_le (h : RegOn S ε p A f) {x : E} (hx : x ∈ S) : ‖f x‖ ≤ A := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  have h3 := h1 0 (Nat.zero_le p) x hx
  rw [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one] at h3
  exact h3.trans ((Finset.single_le_sum (fun j _ => h0 j)
    (Finset.mem_range.mpr (Nat.succ_pos p))).trans h2)

theorem add (h : RegOn S ε p A f) (h' : RegOn S ε p A' g) :
    RegOn S ε p (A + A') (fun x => f x + g x) := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  obtain ⟨a', h0', h1', h2'⟩ := h'.bound
  refine ⟨h.smooth.add h'.smooth, fun j => a j + a' j, fun j => add_nonneg (h0 j) (h0' j),
    fun j hj x hx => ?_, by rw [Finset.sum_add_distrib]; exact add_le_add h2 h2'⟩
  have h3 : iteratedFDeriv ℝ j (fun x => f x + g x) x =
      iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x :=
    iteratedFDeriv_add_apply (h.smooth.contDiffAt.of_le (mod_cast le_top))
      (h'.smooth.contDiffAt.of_le (mod_cast le_top))
  rw [h3, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 j hj x hx) (h1' j hj x hx))

/-- The constants are submultiplicative. -/
theorem mul (hε : 0 < ε) (h : RegOn S ε p A f) (h' : RegOn S ε p A' g) :
    RegOn S ε p (A * A') (fun x => f x * g x) := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  obtain ⟨a', h0', h1', h2'⟩ := h'.bound
  refine ⟨h.smooth.mul h'.smooth, fun j => ∑ i ∈ Finset.range (j + 1), a i * a' (j - i),
    fun j => Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (h0' _), fun j hj x hx => ?_, ?_⟩
  · refine (norm_iteratedFDeriv_mul_le (N := ∞) h.smooth h'.smooth x (n := j)
      (mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e1 := h1 i (hij.trans hj) x hx
    have e2 := h1' (j - i) ((Nat.sub_le _ _).trans hj) x hx
    have e3 : ((j.choose i : ℕ) : ℝ) * (i ! / ε ^ i) * ((j - i)! / ε ^ (j - i)) = j ! / ε ^ j := by
      have e4 : ((j.choose i : ℕ) : ℝ) * i ! * (j - i)! = j ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
      have e5 : ε ^ j = ε ^ i * ε ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
      rw [← e4, e5]
      field_simp
    calc
      _ ≤ ((j.choose i : ℕ) : ℝ) * (a i * (i ! / ε ^ i)) *
          (a' (j - i) * ((j - i)! / ε ^ (j - i))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h0 i) (by positivity)))
      _ = a i * a' (j - i) * (((j.choose i : ℕ) : ℝ) * (i ! / ε ^ i) *
          ((j - i)! / ε ^ (j - i))) := by ring
      _ = _ := by rw [e3]
  · rw [Finset.sum_range_diag_flip (p + 1) fun i k => a i * a' k]
    calc
      _ ≤ ∑ i ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (p + 1), a i * a' k :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le _ _)) fun k _ _ => mul_nonneg (h0 i) (h0' k)
      _ = (∑ i ∈ Finset.range (p + 1), a i) * ∑ k ∈ Finset.range (p + 1), a' k :=
        (Finset.sum_mul_sum _ _ _ _).symm
      _ ≤ _ := mul_le_mul h2 h2' (Finset.sum_nonneg fun k _ => h0' k)
        ((Finset.sum_nonneg fun k _ => h0 k).trans h2)

/-- A directional derivative costs one order and a constant. -/
theorem fderiv_apply (hε : 0 < ε) (h : RegOn S ε (p + 1) A f) (v : E) :
    RegOn S ε p (‖v‖ * ((p + 1) / ε) * A) (fun x => fderiv ℝ f x v) := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) :=
    h.smooth.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
  refine ⟨hf.clm_apply contDiff_const, fun j => ‖v‖ * ((p + 1) / ε) * a (j + 1),
    fun j => mul_nonneg (by positivity) (h0 _), fun j hj x hx => ?_, ?_⟩
  · refine (norm_iteratedFDeriv_clm_apply_const (N := ∞) hf.contDiffAt (mod_cast le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    have e1 := h1 (j + 1) (Nat.succ_le_succ hj) x hx
    have e2 : ((j : ℝ) + 1) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have e3 : a (j + 1) * (((j + 1)! : ℕ) / ε ^ (j + 1)) =
        (j + 1) / ε * a (j + 1) * (j ! / ε ^ j) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have e4 : ((j : ℝ) + 1) / ε ≤ (p + 1) / ε := div_le_div_of_nonneg_right e2 hε.le
    calc
      _ ≤ ‖v‖ * (a (j + 1) * (((j + 1)! : ℕ) / ε ^ (j + 1))) :=
        mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ = ‖v‖ * ((j + 1) / ε) * a (j + 1) * (j ! / ε ^ j) := by rw [e3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e4 (norm_nonneg _)) (h0 _)) (by positivity)
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (by positivity)
    rw [Finset.sum_range_succ' _ (p + 1)]
    exact le_add_of_nonneg_right (h0 0)

/-- Constants. -/
theorem const (S : Set E) (p : ℕ) (c : 𝔸) : RegOn S ε p ‖c‖ (fun _ => c) := by
  refine ⟨contDiff_const, fun j => if j = 0 then ‖c‖ else 0,
    fun j => by dsimp only; split <;> positivity, fun j _ x _ => ?_, by simp⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [iteratedFDeriv_const_of_ne hj]
    simp [hj]

/-- A function with constant derivative which vanishes at the center of a ball. -/
theorem affine (hε : 0 < ε) (p : ℕ) {L : E →L[ℝ] 𝔸} {z : E} {δ : ℝ}
    (hL : ∀ x, HasFDerivAt f L x) (hz : f z = 0) :
    RegOn (closedBall z δ) ε p (‖L‖ * |δ| + ‖L‖ * ε) f := by
  have hfd : fderiv ℝ f = fun _ => L := funext fun x => (hL x).fderiv
  have hs : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_fderiv.mpr ⟨fun x => (hL x).differentiableAt, by
      rw [hfd]
      exact contDiff_const⟩
  refine ⟨hs, fun j => if j = 0 then ‖L‖ * |δ| else if j = 1 then ‖L‖ * ε else 0,
    fun j => by dsimp only; split_ifs <;> positivity, fun j _ x hx => ?_, ?_⟩
  · rcases j with _ | _ | j
    · have h1 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f)
        (fun y _ => (hL y).hasFDerivWithinAt) (fun y _ => le_rfl) (mem_univ z) (mem_univ x)
      rw [hz, sub_zero, ← dist_eq_norm] at h1
      simp only [if_true, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one,
        norm_iteratedFDeriv_zero]
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((mem_closedBall.mp hx).trans (le_abs_self δ)) (norm_nonneg _))
    · rw [← norm_iteratedFDeriv_fderiv, hfd, norm_iteratedFDeriv_zero]
      simp only [Nat.reduceAdd, one_ne_zero, if_false, if_true, Nat.factorial_one, Nat.cast_one,
        pow_one]
      rw [mul_one_div, mul_div_cancel_right₀ _ hε.ne']
    · rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
      simp
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (p + 1 + 1))
      (Finset.range_mono (Nat.le_succ _)) fun j _ _ => by split_ifs <;> positivity).trans ?_
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [add_comm]

end RegOn

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
