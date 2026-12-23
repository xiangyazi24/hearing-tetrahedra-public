import HearingTetrahedra.LowContactFormula.OrderReduction

/-!
# Orders whose largest ball has a diameter

If all cumulative points of an order lie in the ball with the diameter spanned by two of
them, then the ball has weights one half at these two gaps.  The remaining gap directions
have explicit slacks, and the single free gap runs over a line.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared distance from the center of a segment. -/
theorem norm_sub_midpoint_sq (x y z : V) : ‖x - ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z)‖ ^ 2 =
    (‖z - y‖ / 2) ^ 2 - ⟪x - y, z - x⟫ := by
  have h1 : x - ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) =
      (1 / 2 : ℝ) • ((x - y) - (z - x)) := by module
  have h2 : z - y = (x - y) + (z - x) := by abel
  rw [h1, h2, norm_smul, mul_pow, norm_sub_sq_real, div_pow, norm_add_sq_real]
  norm_num
  ring

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem sum_pair_weight {p : K → V} {k f : K} (hkf : k ≠ f) :
    ∑ l, (if l = k ∨ l = f then (1 / 2 : ℝ) else 0) • p l =
      (1 / 2 : ℝ) • p k + (1 / 2 : ℝ) • p f := by
  have h (l : K) : (if l = k ∨ l = f then (1 / 2 : ℝ) else 0) • p l =
      (if l = k then (1 / 2 : ℝ) • p l else 0) + if l = f then (1 / 2 : ℝ) • p l else 0 := by
    by_cases h1 : l = k
    · subst h1
      simp [hkf]
    · by_cases h2 : l = f
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The enclosing ball with a diameter. -/
def diameterBall (p : K → V) {k f : K} (hkf : k ≠ f) (h : ∀ l, 0 ≤ ⟪p l - p k, p f - p l⟫) :
    EnclosingBall p where
  weight l := if l = k ∨ l = f then 1 / 2 else 0
  weight_nonneg l := by split_ifs <;> norm_num
  weight_sum := by
    have h1 := sum_pair_weight (p := fun _ : K => (1 : ℝ)) hkf
    simp only [smul_eq_mul, mul_one] at h1
    rw [h1]
    norm_num
  radius := ‖p f - p k‖ / 2
  radius_nonneg := by positivity
  encloses l := by
    rw [sum_pair_weight hkf]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sub_midpoint_sq]
    linarith [h l]
  touches l hl := by
    rw [sum_pair_weight hkf]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sub_midpoint_sq]
    have h1 : l = k ∨ l = f := by
      by_contra h2
      rw [if_neg h2] at hl
      exact lt_irrefl _ hl
    rcases h1 with rfl | rfl <;> simp

section Ball

variable {p : K → V} {k f : K} (hkf : k ≠ f) (h : ∀ l, 0 ≤ ⟪p l - p k, p f - p l⟫)

theorem diameterBall_weight_pos {l : K} : 0 < (diameterBall p hkf h).weight l ↔ l = k ∨ l = f := by
  change 0 < (if l = k ∨ l = f then (1 / 2 : ℝ) else 0) ↔ _
  split_ifs with h1 <;> simp [h1]

theorem diameterBall_weight_eq_zero {l : K} :
    (diameterBall p hkf h).weight l = 0 ↔ ¬(l = k ∨ l = f) := by
  change (if l = k ∨ l = f then (1 / 2 : ℝ) else 0) = 0 ↔ _
  split_ifs with h1 <;> simp [h1]

theorem diameterBall_slack (l : K) :
    (diameterBall p hkf h).slack l = ⟪p l - p k, p f - p l⟫ := by
  have h1 : (diameterBall p hkf h).center = (1 / 2 : ℝ) • p k + (1 / 2 : ℝ) • p f :=
    sum_pair_weight hkf
  rw [EnclosingBall.slack, h1, norm_sub_midpoint_sq]
  change (‖p f - p k‖ / 2) ^ 2 - _ = _
  ring

end Ball

variable [FiniteDimensional ℝ V] {n : ℕ} {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}
  {k f : Fin (n + 1)} (hkf : k ≠ f)
  (h : ∀ l : Fin (n + 1), 0 ≤ ⟪orderPoint a σ l - orderPoint a σ k,
    orderPoint a σ f - orderPoint a σ l⟫)

omit [FiniteDimensional ℝ V] in
theorem diameterBall_cutDrift :
    cutDrift (diameterBall (fun l : Fin (n + 1) => orderPoint a σ l) hkf h) k =
      (1 / 2 : ℝ) • cutDirection a σ k f := by
  have h1 := sum_pair_weight (p := fun l => cutDirection a σ k l) hkf
  have h2 : cutDirection a σ k k = 0 := sub_self _
  rw [h2, smul_zero, zero_add] at h1
  exact h1

omit [FiniteDimensional ℝ V] in
/-- A lattice law along a line with one coordinate in a family. -/
theorem LatticeLaw.fin_one {r : ℕ} {D : V} {e : Fin r → V} {d : ℕ} {κ C c b₀ : ℝ}
    (L : LatticeLaw (fun j : ℤ => (j : ℝ) • D) e d κ C c b₀) :
    LatticeLaw (fun x : Fin 1 → ℤ => ∑ i, (x i : ℝ) • D) e d κ C c b₀ where
  density_pos := L.density_pos
  const_nonneg := L.const_nonneg
  rate_pos := L.rate_pos
  range_pos := L.range_pos
  summable b hb v := by
    have h1 := (Equiv.funUnique (Fin 1) ℤ).summable_iff.mpr (L.summable b hb v)
    refine h1.congr fun x => ?_
    simp
  law b hb hb0 v := by
    have h1 := L.law b hb hb0 v
    rw [← (Equiv.funUnique (Fin 1) ℤ).tsum_eq] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 2
    refine tsum_congr fun x => ?_
    simp

/-- The free gap of an order with a diameter runs over a line. -/
def diameterFrame {r : ℕ} (hn : n = 1 + r) (hV : finrank ℝ V = 1 + r) {e : Fin r → V}
    (hsplit : ∀ v : V, ‖v‖ ^ 2 =
      ⟪(‖cutDirection a σ k f‖)⁻¹ • cutDirection a σ k f, v⟫ ^ 2 + ∑ c, ⟪e c, v⟫ ^ 2)
    (he : ∀ c, ⟪e c, cutDirection a σ k f⟫ = 0) (h0 : cutDirection a σ k f ≠ 0) :
    FreeFrame (diameterBall (fun l : Fin (n + 1) => orderPoint a σ l) hkf h) k 1 e
      (√Real.pi / |‖cutDirection a σ k f‖|) 4 (Real.pi ^ 2 / ‖cutDirection a σ k f‖ ^ 2)
        (Real.pi ^ 2 / ‖cutDirection a σ k f‖ ^ 2) where
  gap :=
    { toFun := fun _ => ⟨f, hkf.symm, (diameterBall_weight_pos hkf h).mpr (Or.inr rfl)⟩
      invFun := fun _ => 0
      left_inv := fun i => Subsingleton.elim _ _
      right_inv := fun l => Subtype.ext
        (((diameterBall_weight_pos hkf h).mp l.2.2).resolve_left l.2.1).symm }
  dim := hn
  finrank_eq := hV
  law := by
    refine (latticeLaw_line hsplit (norm_ne_zero_iff.mpr h0) ?_ he).fin_one
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.mpr h0
    field_simp
  perp := fun _ c => he c

end HearingTetrahedra.LowContactFormula
